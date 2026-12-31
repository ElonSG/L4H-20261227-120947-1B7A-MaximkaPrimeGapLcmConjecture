import Init

namespace MaximkaWidthArithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def intervalLcm (span : Nat) : Nat :=
  (List.range' 1 span).foldl Nat.lcm 1

def factorial (size : Nat) : Nat :=
  (List.range' 1 size).foldl (· * ·) 1

def consecutiveResidueDivisor (selected : Nat) : Nat :=
  (List.range' 1 (selected - 1)).foldl
    (fun product j => product * (factorial j / intervalLcm j)) 1

def balancedDistanceBound (span selected : Nat) : Nat :=
  (List.range' 1 (selected - 1)).foldl (fun product step =>
    let count := selected - step
    let distanceSum := min step count * span
    let base := distanceSum / count
    let extra := distanceSum % count
    product * base ^ (count - extra) * (base + 1) ^ extra) 1

theorem residue_divisors :
    consecutiveResidueDivisor 7 = 48 ∧
    consecutiveResidueDivisor 8 = 576 ∧
    consecutiveResidueDivisor 9 = 27648 := by decide

theorem triangle_run_114_arithmetic :
    112 ^ 6 + 114 ≤ 3486012020850 ∧
    intervalLcm 112 * (112 * (112 ^ 2 / 4)) ^ 7 ≤ (3486012020850 - 114) ^ 7 := by decide

theorem spacing_run_154_arithmetic :
    152 ^ 6 + 154 ≤ 491306540266234 ∧
    intervalLcm 152 * balancedDistanceBound 152 8 ≤ (491306540266234 - 154) ^ 8 := by decide

theorem residue_run_192_arithmetic :
    190 ^ 7 + 192 ≤ 11771567143725042 ∧
    intervalLcm 190 * balancedDistanceBound 190 9 ≤
      consecutiveResidueDivisor 9 * (11771567143725042 - 192) ^ 9 := by decide

theorem residue_run_212_arithmetic :
    210 ^ 7 + 212 ≤ 186993229401746287 ∧
    intervalLcm 210 * balancedDistanceBound 210 9 ≤
      consecutiveResidueDivisor 9 * (186993229401746287 - 212) ^ 9 := by decide

#print axioms residue_divisors
#print axioms triangle_run_114_arithmetic
#print axioms spacing_run_154_arithmetic
#print axioms residue_run_192_arithmetic
#print axioms residue_run_212_arithmetic

end MaximkaWidthArithmetic
