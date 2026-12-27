import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.GCDMonoid.Finset

def gapAdjacent (p q : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r

noncomputable def gapFilter (A : Finset ℕ) : Finset ℕ :=
  A.filter fun a => a ∣ (A.erase a).lcm id

def wishpool_target_prop : Prop :=
  ∀ p q : ℕ, gapAdjacent p q → gapFilter (gapFilter (Finset.Ioo p q)) = ∅
