import Target
import PrimeGapLCMOverlap

namespace PrimeGapLCM

private theorem finset_lcm_eq_listLcm (values : Finset ℕ) :
    values.lcm id = listLcm values.toList := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro a ha
    exact dvd_listLcm_of_mem (Finset.mem_toList.mpr ha)
  · apply listLcm_dvd
    intro a ha
    exact Finset.dvd_lcm (Finset.mem_toList.mp ha)

def intervalRadius (p q a : ℕ) : ℕ :=
  max (a - p - 1) (q - a - 1)

def radiusLcm (radius : ℕ) : ℕ :=
  listLcm (List.range' 1 radius)

private theorem gapFilter_dvd_radiusLcm {p q a radius : ℕ}
    (ha : a ∈ gapFilter (Finset.Ioo p q)) (hr : intervalRadius p q a ≤ radius) :
    a ∣ radiusLcm radius := by
  change a ∈ (Finset.Ioo p q).filter (fun b => b ∣ ((Finset.Ioo p q).erase b).lcm id) at ha
  obtain ⟨ha, survives⟩ := Finset.mem_filter.mp ha
  rw [finset_lcm_eq_listLcm] at survives
  apply survivor_dvd_of_offsets survives
  intro b hb
  obtain ⟨hne, hb⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hb)
  have ha' := Finset.mem_Ioo.mp ha
  have hb' := Finset.mem_Ioo.mp hb
  have hpos := (distance_lt_width ha' hb' (Ne.symm hne)).1
  have hleft : a - p - 1 ≤ intervalRadius p q a := Nat.le_max_left _ _
  have hright : q - a - 1 ≤ intervalRadius p q a := Nat.le_max_right _ _
  apply dvd_listLcm_of_mem
  rw [List.mem_range'_1]
  unfold distance
  omega

/-- Every list of first-round survivors satisfies the distance-LCM product bound. -/
theorem gapFilter_list_dvd {p q radius : ℕ} (values : List ℕ)
    (h : ∀ a ∈ values, a ∈ gapFilter (Finset.Ioo p q) ∧ intervalRadius p q a ≤ radius) :
    values.prod ∣ radiusLcm radius * distanceLcmProduct values :=
  product_dvd_lcm_mul_distanceLcmProduct values fun a ha =>
    gapFilter_dvd_radiusLcm (h a ha).1 (h a ha).2

/-- A bound for three first-round survivors in the frozen target's actual filter. -/
theorem gapFilter_triple_dvd {p q a b c : ℕ}
    (ha : a ∈ gapFilter (Finset.Ioo p q))
    (hb : b ∈ gapFilter (Finset.Ioo p q))
    (hc : c ∈ gapFilter (Finset.Ioo p q))
    (hab : a ≤ b) (hbc : b ≤ c) :
    let radius := max (intervalRadius p q a) (max (intervalRadius p q b) (intervalRadius p q c))
    a * b * c ∣ radiusLcm radius * ((b - a).lcm (c - a) * (c - b)) := by
  dsimp only
  apply three_entries_dvd hab hbc
  · exact gapFilter_dvd_radiusLcm ha (Nat.le_max_left _ _)
  · exact gapFilter_dvd_radiusLcm hb ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  · exact gapFilter_dvd_radiusLcm hc ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

#print axioms gapFilter_list_dvd
#print axioms gapFilter_triple_dvd

end PrimeGapLCM
