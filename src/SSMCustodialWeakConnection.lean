import SSMCustodialCurrentDensityReception

/-! Tcust1: the actual weak connection on the SAME Higgs carrier.
Skew-Hermitian trace-zero matrix equations are raw Lie-algebra data.
The bidoublet receiving and global right covariance are derived, not inputs.
Hypercharge and matter are separate targets. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialScalar
open Matrix

theorem weak_matrix_is_bidoublet (W : TwoMatrix)
    (hskew : star W = -W) (htrace : Matrix.trace W = 0) :
    phi (fromMatrix W) = W := by
  have h00 := congrArg (fun M : TwoMatrix => M 0 0) hskew
  have h01 := congrArg (fun M : TwoMatrix => M 0 1) hskew
  have ht : W 0 0 + W 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htrace
  have hs00 : star (W 0 0) = -W 0 0 := by
    simpa [Matrix.star_eq_conjTranspose] using h00
  have hs10 : star (W 1 0) = -W 0 1 := by
    simpa [Matrix.star_eq_conjTranspose] using h01
  have h11 : W 1 1 = star (W 0 0) := by linear_combination ht - hs00
  have h10 : W 1 0 = -star (W 0 1) := by
    have h := congrArg star hs10
    simpa using h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phi, fromMatrix, h11, h10]

def weakMul (W : TwoMatrix) (H : Higgs) : Higgs :=
  ((W.mulVec (ActualGauge.higgsCoordinates H)) 0,
    (W.mulVec (ActualGauge.higgsCoordinates H)) 1)

theorem weakMul_is_product (W : TwoMatrix) (H : Higgs) :
    weakMul W H = fromMatrix (W * phi H) := by
  simp [weakMul, fromMatrix, phi, ActualGauge.higgsCoordinates,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem weakMul_matrix (W : TwoMatrix) (H : Higgs)
    (hskew : star W = -W) (htrace : Matrix.trace W = 0) :
    phi (weakMul W H) = W * phi H := by
  rw [weakMul_is_product, ← weak_matrix_is_bidoublet W hskew htrace,
    ← phi_mul, from_phi]

theorem weakMul_right_covariance (W : TwoMatrix) (R : SU2) (H : Higgs)
    (hskew : star W = -W) (htrace : Matrix.trace W = 0) :
    weakMul W (action 1 R H) = action 1 R (weakMul W H) := by
  apply phi_injective
  rw [weakMul_matrix W _ hskew htrace, action_matrix,
    action_matrix, weakMul_matrix W _ hskew htrace]
  simp only [OneMemClass.coe_one, Matrix.one_mul, Matrix.mul_assoc]

def weakCovariant (W : TwoMatrix) (H dH : Higgs) : Higgs := dH + weakMul W H

theorem weak_covariant_matrix (W : TwoMatrix) (H dH : Higgs)
    (hskew : star W = -W) (htrace : Matrix.trace W = 0) :
    phi (weakCovariant W H dH) = phi dH + W * phi H := by
  rw [weakCovariant, phi_add, weakMul_matrix W H hskew htrace]

theorem actual_weak_right_covariance (W : TwoMatrix) (R : SU2) (H dH : Higgs)
    (hskew : star W = -W) (htrace : Matrix.trace W = 0) :
    weakCovariant W (action 1 R H) (action 1 R dH) =
      action 1 R (weakCovariant W H dH) := by
  rw [weakCovariant, weakMul_right_covariance W R H hskew htrace,
    weakCovariant, action_add]

theorem actual_weak_covariant_current_square (W : TwoMatrix) (H dH : Higgs) :
    ActualGauge.higgsCoordinates (weakCovariant W H dH) =
      ActualGauge.higgsCoordinates dH + W.mulVec (ActualGauge.higgsCoordinates H) := by
  ext i
  fin_cases i <;> rfl

end AASCKleinGordon.StructuralSM.CustodialScalar
