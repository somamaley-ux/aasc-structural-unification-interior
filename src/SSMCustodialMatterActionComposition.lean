import SSMCustodialMatterCommonAction

/-! Actual group composition on the complete constant-jet algebras.
Zero triangular correction is proved to equal the functorial free-jet lift;
this derives the whole-algebra group laws from the constructed profile
representations, without any law-invariance or source-license premise. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open GradedGauge CustodialScalar CommonBosonicJet BosonicJet
open scoped TensorProduct
universe u

theorem actual_zero_first_equiv_is_free {K : Type u}
    (f : (K →₀ ℂ) ≃ₗ[ℂ] (K →₀ ℂ)) :
    fermionJetFirstEquiv ℂ K f (fun _ => 0)=fermionJetFreeEquiv ℂ K f := by
  apply LinearEquiv.ext
  intro x
  change fermionJetFirstMap ℂ K f.toLinearMap (fun _ => 0) x=
    fermionJetFreeMap ℂ K f.toLinearMap x
  simp [fermionJetFirstMap,fermionJetFirstCorrection]

variable (I : Type u) [Fintype I]

def rightFirstTensorHom : SU2 →* (FermionJetTensorLaw I ≃ₐ[ℂ] FermionJetTensorLaw I) :=
  wholeAlgebraAction (freeCoordinateDualRepresentation ChargedSM.EvenIndex evenRightProfileHom)
    (fermionJetFreeRepresentation ℂ (OddIndex I) (oddRightFree I))

theorem actual_right_first_tensor_hom (R : SU2) :
    rightFirstTensor I R=rightFirstTensorHom I R := by
  unfold rightFirstTensor rightFirstTensorHom
  rw [actual_zero_first_equiv_is_free]
  rfl

theorem actual_right_first_tensor_identity (x : FermionJetTensorLaw I) :
    rightFirstTensor I 1 x=x := by
  rw [actual_right_first_tensor_hom,map_one]
  rfl

theorem actual_right_first_tensor_composition (R S : SU2) (x : FermionJetTensorLaw I) :
    rightFirstTensor I R (rightFirstTensor I S x)=rightFirstTensor I (R*S) x := by
  simp only [actual_right_first_tensor_hom]
  exact congrArg (fun e : FermionJetTensorLaw I ≃ₐ[ℂ] FermionJetTensorLaw I => e x)
    (map_mul (rightFirstTensorHom I) R S).symm

def commonFlatBridge :
    (FlatHiggsJetPolynomial ⊗[ℂ] ExteriorAlgebra ℂ (FermionJetIndex (OddIndex I) →₀ ℂ)) ≃ₐ[ℂ]
      CommonJetLaw I :=
  Algebra.TensorProduct.congr flatToSameHiggsJet (AlgEquiv.refl : _ ≃ₐ[ℂ] _)

def flatRightCommonHom : SU2 →*
    (FlatHiggsJetPolynomial ⊗[ℂ] ExteriorAlgebra ℂ (FermionJetIndex (OddIndex I) →₀ ℂ) ≃ₐ[ℂ]
      FlatHiggsJetPolynomial ⊗[ℂ] ExteriorAlgebra ℂ (FermionJetIndex (OddIndex I) →₀ ℂ)) :=
  wholeAlgebraAction
    (fermionJetFreeRepresentation ℂ ChargedSM.EvenIndex
      (freeCoordinateDualRepresentation ChargedSM.EvenIndex evenRightProfileHom))
    (fermionJetFreeRepresentation ℂ (OddIndex I) (oddRightFree I))

def rightCommonHom : SU2 →* (CommonJetLaw I ≃ₐ[ℂ] CommonJetLaw I) where
  toFun R := (commonFlatBridge I).symm.trans
    ((flatRightCommonHom I R).trans (commonFlatBridge I))
  map_one' := by
    apply AlgEquiv.ext
    intro x
    simp
  map_mul' R S := by
    apply AlgEquiv.ext
    intro x
    simp only [AlgEquiv.trans_apply,map_mul,AlgEquiv.mul_apply,
      AlgEquiv.symm_apply_apply]

theorem actual_right_common_hom (R : SU2) : rightCommonAction I R=rightCommonHom I R := by
  apply AlgEquiv.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul p z =>
    simp only [rightCommonAction,rightCommonHom,commonFlatBridge,flatRightCommonHom,
      wholeAlgebraAction,Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul,
      evenFirstAction,
      actual_zero_first_equiv_is_free]
    rfl

theorem actual_right_common_identity (x : CommonJetLaw I) : rightCommonAction I 1 x=x := by
  rw [actual_right_common_hom,map_one]
  rfl

theorem actual_right_common_composition (R S : SU2) (x : CommonJetLaw I) :
    rightCommonAction I R (rightCommonAction I S x)=rightCommonAction I (R*S) x := by
  simp only [actual_right_common_hom]
  exact congrArg (fun e : CommonJetLaw I ≃ₐ[ℂ] CommonJetLaw I => e x)
    (map_mul (rightCommonHom I) R S).symm

end AASCKleinGordon.StructuralSM.CustodialMatter
