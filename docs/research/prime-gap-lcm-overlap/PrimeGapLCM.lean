import Init

namespace PrimeGapLCM

private theorem divides_mul_divides {x y : Nat} (h : x ∣ y) :
    x * (y / x) = y := by
  rw [Nat.mul_comm, Nat.div_mul_cancel h]

private theorem lcm_of_coprime {b c : Nat} (h : b.Coprime c) :
    b.lcm c = b * c := by
  have hh := Nat.lcm_mul_gcd b c
  change b.gcd c = 1 at h
  rwa [h, Nat.mul_one] at hh

private theorem coprime_gcds {a b c : Nat} (h : b.Coprime c) :
    (a.gcd b).Coprime (a.gcd c) := by
  change (a.gcd b).gcd (a.gcd c) = 1
  apply Nat.dvd_one.mp
  change (a.gcd b).gcd (a.gcd c) ∣ 1
  change b.gcd c = 1 at h
  rw [← h]
  exact Nat.dvd_gcd
    (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))

private theorem coprime_distrib (a : Nat) {b c : Nat} (h : b.Coprime c) :
    a.gcd (b * c) = (a.gcd b).lcm (a.gcd c) := by
  rw [h.gcd_mul a, lcm_of_coprime (coprime_gcds (a := a) h)]

/-- Taking a gcd with a fixed natural number distributes over lcm. -/
theorem gcd_lcm_distrib (a b c : Nat) :
    a.gcd (b.lcm c) = (a.gcd b).lcm (a.gcd c) := by
  by_cases hb : b = 0
  · simpa [hb] using (Nat.lcm_eq_left_iff_dvd.mpr (Nat.gcd_dvd_left a c)).symm
  by_cases hc : c = 0
  · simpa [hc] using (Nat.lcm_eq_right_iff_dvd.mpr (Nat.gcd_dvd_left a b)).symm
  let t := b.gcd c
  let B := b / t
  let C := c / t
  have ht : 0 < t := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hb)
  have hBC : B.Coprime C := Nat.coprime_div_gcd_div_gcd ht
  have hb' : t * B = b := divides_mul_divides (Nat.gcd_dvd_left b c)
  have hc' : t * C = c := divides_mul_divides (Nat.gcd_dvd_right b c)
  rw [← hb', ← hc', Nat.lcm_mul_left, lcm_of_coprime hBC]
  let w := a.gcd t
  let A := a / w
  let T := t / w
  have hw : 0 < w := Nat.gcd_pos_of_pos_right _ ht
  have hAT : A.gcd T = 1 := Nat.coprime_div_gcd_div_gcd hw
  have ha' : w * A = a := divides_mul_divides (Nat.gcd_dvd_left a t)
  have ht' : w * T = t := divides_mul_divides (Nat.gcd_dvd_right a t)
  have reduce (k : Nat) : a.gcd (t * k) = w * A.gcd k := by
    rw [← ha', ← ht', Nat.mul_assoc, Nat.gcd_mul_left,
      Nat.gcd_mul_right_right_of_gcd_eq_one hAT]
  rw [reduce, reduce, reduce, Nat.lcm_mul_left, coprime_distrib A hBC]

def listLcm : List Nat → Nat
  | [] => 1
  | n :: rest => n.lcm (listLcm rest)

theorem gcd_listLcm (a : Nat) (values : List Nat) :
    a.gcd (listLcm values) = listLcm (values.map (a.gcd ·)) := by
  induction values with
  | nil => simp [listLcm]
  | cons _ _ ih => simp [listLcm, gcd_lcm_distrib, ih]

def distance (a b : Nat) : Nat := (a - b) + (b - a)

theorem gcd_distance (a b : Nat) : a.gcd (distance a b) = a.gcd b := by
  by_cases h : a ≤ b
  · simp [distance, Nat.sub_eq_zero_of_le h, Nat.gcd_sub_self_right h]
  · have h' : b ≤ a := by omega
    rw [distance, Nat.sub_eq_zero_of_le h', Nat.add_zero]
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      have hd := Nat.dvd_sub (Nat.gcd_dvd_left a (a - b)) (Nat.gcd_dvd_right a (a - b))
      simpa [Nat.sub_sub_self h'] using hd
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

theorem listLcm_dvd {values : List Nat} {limit : Nat}
    (h : ∀ b ∈ values, b ∣ limit) : listLcm values ∣ limit := by
  induction values with
  | nil => simp [listLcm]
  | cons head tail ih =>
    exact Nat.lcm_dvd (h head (by simp)) (ih fun n hn => h n (by simp [hn]))

/-- Any common multiple of the offsets is divisible by a surviving value. -/
theorem survivor_dvd_of_offsets {a limit : Nat} {others : List Nat}
    (survives : a ∣ listLcm others)
    (offsets : ∀ b ∈ others, distance a b ∣ limit) : a ∣ limit := by
  have h : listLcm (others.map (a.gcd ·)) ∣ limit := by
    apply listLcm_dvd
    intro d hd
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
    rw [← gcd_distance a b]
    exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (offsets b hb)
  rwa [← gcd_listLcm, Nat.gcd_eq_left_iff_dvd.mpr survives] at h

theorem survivor_iff_gcd_offsets {a : Nat} {others : List Nat} :
    a ∣ listLcm others ↔
      a = listLcm (others.map fun b => a.gcd (distance a b)) := by
  have hh : (others.map fun b => a.gcd (distance a b)) = others.map (a.gcd ·) :=
    List.map_congr_left fun b _ => gcd_distance a b
  rw [hh, ← gcd_listLcm, eq_comm]
  exact Nat.gcd_eq_left_iff_dvd.symm

def widthLcm (width : Nat) : Nat :=
  listLcm (List.range' 1 (width - 2))

theorem dvd_listLcm_of_mem {v : Nat} {values : List Nat} (h : v ∈ values) :
    v ∣ listLcm values := by
  induction values with
  | nil => simp at h
  | cons n tail ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

theorem distance_lt_width {p q a b : Nat}
    (ha : p < a ∧ a < q) (hb : p < b ∧ b < q) (hne : a ≠ b) :
    0 < distance a b ∧ distance a b ≤ q - p - 2 := by
  unfold distance
  omega

/-- Every first survivor in an open interval divides the lcm through its width minus two. -/
theorem survivor_dvd_widthLcm {p q a : Nat} {others : List Nat}
    (ha : p < a ∧ a < q)
    (within : ∀ b ∈ others, (p < b ∧ b < q) ∧ a ≠ b)
    (survives : a ∣ listLcm others) : a ∣ widthLcm (q - p) := by
  apply survivor_dvd_of_offsets survives
  intro b hb
  obtain ⟨hb', hne⟩ := within b hb
  obtain ⟨hpos, hle⟩ := distance_lt_width ha hb' hne
  apply dvd_listLcm_of_mem
  rw [List.mem_range'_1]
  omega

private theorem gcd_le_distance {a b : Nat} (hne : a ≠ b) :
    a.gcd b ≤ distance a b := by
  rw [← gcd_distance a b]
  apply Nat.le_of_dvd _ (Nat.gcd_dvd_right _ _)
  unfold distance
  omega

/-- Three distinct divisors of a positive common multiple in an open interval bound its start. -/
theorem triple_start_bound {p q a b c common : Nat}
    (ha : p < a ∧ a < q) (hb : p < b ∧ b < q) (hc : p < c ∧ c < q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ap : a ∣ common) (bp : b ∣ common) (cp : c ∣ common)
    (hcommon : 0 < common) :
    (p + 1) * (p + 1) * (p + 1) ≤ common * (q - p - 2) * (q - p - 2) * (q - p - 2) := by
  let D := q - p - 2
  have lcm_le : (a.lcm b).lcm c ≤ common :=
    Nat.le_of_dvd hcommon (Nat.lcm_dvd (Nat.lcm_dvd ap bp) cp)
  have ab_le : a.gcd b ≤ D :=
    Nat.le_trans (gcd_le_distance hab) (distance_lt_width ha hb hab).2
  have ca_le : c.gcd a ≤ D :=
    Nat.le_trans (gcd_le_distance (Ne.symm hac)) (distance_lt_width hc ha (Ne.symm hac)).2
  have cb_le : c.gcd b ≤ D :=
    Nat.le_trans (gcd_le_distance (Ne.symm hbc)) (distance_lt_width hc hb (Ne.symm hbc)).2
  have hsplit : (a.lcm b).gcd c = (c.gcd a).lcm (c.gcd b) := by
    rw [Nat.gcd_comm, gcd_lcm_distrib]
  have mid_le : (a.lcm b).gcd c ≤ D * D := by
    rw [hsplit]
    exact Nat.le_trans
      (Nat.lcm_le_mul (Nat.gcd_pos_of_pos_left a (by omega)) (Nat.gcd_pos_of_pos_left b (by omega)))
      (Nat.mul_le_mul ca_le cb_le)
  calc
    (p + 1) * (p + 1) * (p + 1) ≤ a * b * c :=
      Nat.mul_le_mul (Nat.mul_le_mul ha.1 hb.1) hc.1
    _ = ((a.lcm b).lcm c * (a.lcm b).gcd c) * a.gcd b := by
      rw [Nat.lcm_mul_gcd, ← Nat.lcm_mul_gcd a b, Nat.mul_right_comm _ c]
    _ ≤ common * (D * D) * D := Nat.mul_le_mul (Nat.mul_le_mul lcm_le mid_le) ab_le
    _ = common * D * D * D := by rw [Nat.mul_assoc common D D]

def interval (p q : Nat) : List Nat := List.range' (p + 1) (q - p - 1)

def filter (values : List Nat) : List Nat :=
  values.filter fun a => decide (a ∣ listLcm (values.erase a))

set_option maxRecDepth 4096 in
theorem first_three_examples :
    filter (interval 15683 15727) = [15686, 15708, 15725] ∧
    filter (filter (interval 15683 15727)) = [] ∧
    filter (interval 16141 16183) = [16146, 16150, 16182] ∧
    filter (filter (interval 16141 16183)) = [] ∧
    filter (interval 31397 31469) = [31416, 31450, 31464, 31465] ∧
    filter (filter (interval 31397 31469)) = [] := by
  decide

#print axioms survivor_dvd_of_offsets
#print axioms survivor_iff_gcd_offsets
#print axioms survivor_dvd_widthLcm
#print axioms triple_start_bound
#print axioms first_three_examples

end PrimeGapLCM
