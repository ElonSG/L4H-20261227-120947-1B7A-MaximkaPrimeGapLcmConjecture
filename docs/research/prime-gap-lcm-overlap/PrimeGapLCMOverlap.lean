import PrimeGapLCM

namespace PrimeGapLCM

private theorem gcd_listLcm_dvd_distances (a : Nat) (values : List Nat) :
    a.gcd (listLcm values) ∣ listLcm (values.map (distance a ·)) := by
  rw [gcd_listLcm]
  apply listLcm_dvd
  intro d hd
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
  rw [← gcd_distance a b]
  exact Nat.dvd_trans (Nat.gcd_dvd_right _ _)
    (dvd_listLcm_of_mem (List.mem_map_of_mem hb))

/-- For each entry, count its distances to the later entries only as their LCM. -/
def distanceLcmProduct : List Nat → Nat
  | [] => 1
  | a :: values => listLcm (values.map (distance a ·)) * distanceLcmProduct values

private theorem product_dvd_lcm_distances (values : List Nat) :
    values.prod ∣ listLcm values * distanceLcmProduct values := by
  induction values with
  | nil => simp [listLcm, distanceLcmProduct]
  | cons a values ih =>
    have overlap := gcd_listLcm_dvd_distances a values
    change a * values.prod ∣
      a.lcm (listLcm values) *
        (listLcm (values.map (distance a ·)) * distanceLcmProduct values)
    refine Nat.dvd_trans (Nat.mul_dvd_mul_left a ih) ?_
    rw [← Nat.mul_assoc, ← Nat.lcm_mul_gcd a (listLcm values), Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_right overlap _)

/-- An LCM of the entries and the LCMs of the distances absorb their entire product. -/
theorem product_dvd_lcm_mul_distanceLcmProduct (values : List Nat) {common : Nat}
    (hcommon : ∀ a ∈ values, a ∣ common) :
    values.prod ∣ common * distanceLcmProduct values :=
  Nat.dvd_trans (product_dvd_lcm_distances values)
    (Nat.mul_dvd_mul_right (listLcm_dvd hcommon) _)
/-- Three increasing entries contribute two LCM factors instead of three distances. -/
theorem three_entries_dvd {a b c common : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : a ∣ common) (hb : b ∣ common) (hc : c ∣ common) :
    a * b * c ∣ common * ((b - a).lcm (c - a) * (c - b)) := by
  have h := product_dvd_lcm_mul_distanceLcmProduct [a, b, c] (common := common)
    (by
      intro n hn
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
      rcases hn with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc)
  simpa [distanceLcmProduct, listLcm, distance, Nat.sub_eq_zero_of_le hab,
    Nat.sub_eq_zero_of_le hbc, Nat.sub_eq_zero_of_le (Nat.le_trans hab hbc),
    Nat.mul_assoc] using h

/-- With repeated spacing six, the overlap multiplier drops from 432 to 72. -/
theorem equally_spaced_example :
    (6 * 12 * 18 : Nat) ∣ 36 * ((12 - 6).lcm (18 - 6) * (18 - 12)) ∧
    ((12 - 6).lcm (18 - 6) * (18 - 12) : Nat) = 72 := by
  decide

set_option maxRecDepth 4096 in
/-- A gap with four first survivors gives a strict gain from the distance LCMs. -/
theorem four_survivors_example :
    filter (interval 370261 370373) = [370266, 370272, 370359, 370370] ∧
    filter (filter (interval 370261 370373)) = [] ∧
    distanceLcmProduct [370266, 370272, 370359, 370370] = 907098192 ∧
    (6 * 93 * 104 * 87 * 98 * 11 : Nat) = 6 * 907098192 := by
  decide

#print axioms product_dvd_lcm_mul_distanceLcmProduct
#print axioms three_entries_dvd
#print axioms equally_spaced_example
#print axioms four_survivors_example

end PrimeGapLCM
