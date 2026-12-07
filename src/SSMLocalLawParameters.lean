import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Independent local-law branch data. The three gauge coordinates index gauge
factors, not a family count. These parameters contain no admission, compatibility,
standing, metric, classifier or positive-source certificate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.LocalLaw

inductive CentralDivisor where
  | one | two | three | six
  deriving DecidableEq, Fintype

def CentralDivisor.value : CentralDivisor → ℤ
  | .one => 1 | .two => 2 | .three => 3 | .six => 6

theorem CentralDivisor.value_pos (n : CentralDivisor) : 0 < n.value := by
  cases n <;> norm_num [CentralDivisor.value]

theorem CentralDivisor.value_dvd_six (n : CentralDivisor) : n.value ∣ 6 := by
  cases n <;> norm_num [CentralDivisor.value]

structure LocalLawParameters where
  centralDivisor : CentralDivisor
  gaugeCoefficient : Fin 3 → ℝ
  gaugeCoefficient_pos : ∀ i, 0 < gaugeCoefficient i
  higgsLambda : ℝ
  higgsLambda_pos : 0 < higgsLambda
  higgsV : ℝ
  higgsV_pos : 0 < higgsV

def exampleParameters : LocalLawParameters where
  centralDivisor := .six
  gaugeCoefficient := fun _ => 1
  gaugeCoefficient_pos := by intro i; norm_num
  higgsLambda := 1
  higgsLambda_pos := by norm_num
  higgsV := 1
  higgsV_pos := by norm_num

end AASCKleinGordon.StructuralSM.LocalLaw
