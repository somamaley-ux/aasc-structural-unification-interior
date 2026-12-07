import SSMCustodialMatterQuarkColumns

/-! Actual unitary mixing of the two existing right-CONJUGATE quark slots.
The RH convention and its conjugate are related by an explicit vector square.
No hypercharge commutant or physical symmetry certificate is assumed. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open Matrix CustodialScalar

theorem conjugateRightMatrix_one : conjugateRightMatrix 1=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjugateRightMatrix]

theorem conjugateRightMatrix_mul (R S : SU2) :
    conjugateRightMatrix (R*S)=conjugateRightMatrix R*conjugateRightMatrix S := by
  ext i j
  change star ((R.val*S.val) i j)=_
  simp [conjugateRightMatrix,Matrix.mul_apply,Fin.sum_univ_two]

def rightPairLinear (R : SU2) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun := (conjugateRightMatrix R).mulVec
  map_add' x y := Matrix.mulVec_add _ _ _
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring

def rightPairEquiv (R : SU2) : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toLinearMap := rightPairLinear R
  invFun := R.val.transpose.mulVec
  left_inv x := by
    change R.val.transpose.mulVec ((conjugateRightMatrix R).mulVec x)=x
    rw [Matrix.mulVec_mulVec,actual_transpose_conjugate_inverse,Matrix.one_mulVec]
  right_inv x := by
    change (conjugateRightMatrix R).mulVec (R.val.transpose.mulVec x)=x
    rw [Matrix.mulVec_mulVec,actual_conjugate_transpose_inverse,Matrix.one_mulVec]

def rightPairHom : SU2 →* ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) where
  toFun := rightPairEquiv
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change (conjugateRightMatrix 1).mulVec x=x
    rw [conjugateRightMatrix_one,Matrix.one_mulVec]
  map_mul' R S := by
    apply LinearEquiv.ext
    intro x
    change (conjugateRightMatrix (R*S)).mulVec x=
      (conjugateRightMatrix R).mulVec ((conjugateRightMatrix S).mulVec x)
    rw [conjugateRightMatrix_mul,Matrix.mulVec_mulVec]

theorem actual_RH_conjugate_pair_square (R : SU2) (x : Fin 2 → ℂ) :
    (fun i => star (rightPairEquiv R x i))=R.val.mulVec (fun i => star (x i)) := by
  funext i
  simp [rightPairEquiv,rightPairLinear,conjugateRightMatrix,
    Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem actual_right_pair_hermitian (R : SU2) (x y : Fin 2 → ℂ) :
    star (rightPairEquiv R x) ⬝ᵥ rightPairEquiv R y=star x ⬝ᵥ y := by
  have hs : star (rightPairEquiv R x)=Matrix.vecMul (star x) R.val.transpose := by
    ext i
    simp [rightPairEquiv,rightPairLinear,conjugateRightMatrix,
      Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring
  rw [hs,← Matrix.dotProduct_mulVec]
  change star x ⬝ᵥ R.val.transpose.mulVec ((conjugateRightMatrix R).mulVec y)=_
  rw [Matrix.mulVec_mulVec,actual_transpose_conjugate_inverse,Matrix.one_mulVec]

end AASCKleinGordon.StructuralSM.CustodialMatter
