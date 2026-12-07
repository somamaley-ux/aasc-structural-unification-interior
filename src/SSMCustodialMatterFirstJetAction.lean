import SSMCustodialMatterWholeAction
import SSMFermionJetFirstHc

/-! Constant custodial substitution on the entire ORIGINAL first-jet
algebra. The extension and h.c. square are derived from the actual old
field action, not supplied as compatibility data. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open Matrix CustodialScalar GradedGauge
open scoped TensorProduct
universe u
variable (I : Type u) [Fintype I]

def rightFirstTensor (R : SU2) : FermionJetTensorLaw I ≃ₐ[ℂ] FermionJetTensorLaw I :=
  Algebra.TensorProduct.congr (evenPolynomialRight R)
    (exteriorAut (fermionJetFirstEquiv ℂ (OddIndex I) (oddRightFree I R) (fun _ => 0)))

def rightFirstLaw (R : SU2) : FermionJetLaw I ≃ₐ[ℂ] FermionJetLaw I :=
  (fermionJetTensorEquiv I).trans ((rightFirstTensor I R).trans (fermionJetTensorEquiv I).symm)

theorem actual_right_first_tensor_original_square (R : SU2) (x : ChargedTensorAlgebra I) :
    rightFirstTensor I R (fermionJetTensorInclude ChargedSM.EvenPolynomial (OddIndex I) x)=
      fermionJetTensorInclude ChargedSM.EvenPolynomial (OddIndex I) (wholeTensorRight I R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p y =>
    change evenPolynomialRight R p ⊗ₜ[ℂ]
      exteriorAut _ (fermionJetExteriorInclude ℂ (OddIndex I) y)=
      evenPolynomialRight R p ⊗ₜ[ℂ] fermionJetExteriorInclude ℂ (OddIndex I) (exteriorAut _ y)
    rw [fermion_jet_first_exterior_original_square]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem actual_right_first_original_square (R : SU2) (x : ChargedSM.LawAlgebra I) :
    rightFirstLaw I R (fermionJetLawInclude I x)=
      fermionJetLawInclude I (wholeRetainedRight I R x) := by
  apply (fermionJetTensorEquiv I).injective
  simp only [rightFirstLaw,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply]
  change rightFirstTensor I R
    (exteriorTensorEquiv _ _ (fermionJetExteriorInclude _ _ x))=
      exteriorTensorEquiv _ _ (fermionJetExteriorInclude _ _ (wholeRetainedRight I R x))
  rw [fermion_jet_tensor_original_square,fermion_jet_tensor_original_square,
    actual_right_first_tensor_original_square]
  exact congrArg (fermionJetTensorInclude ChargedSM.EvenPolynomial (OddIndex I))
    (actual_whole_retained_right_square I R x).symm

theorem actual_right_first_tensor_hc (R : SU2) (x : FermionJetTensorLaw I) :
    actualFermionJetTensorHc I (rightFirstTensor I R x)=
      rightFirstTensor I R (actualFermionJetTensorHc I x) := by
  classical
  apply tensor_hc_aut_commutes
  · intro y
    exact actual_even_free_hc_square R y
  · intro y
    apply fermion_jet_first_conjugate_map
    · intro z
      exact actual_odd_free_hc_square I R z
    · intro mu z
      simp [conjugate_free_swap_zero]

attribute [local irreducible] fermionJetTensorEquiv rightFirstTensor

theorem actual_right_first_tensor_square (R : SU2) (x : FermionJetLaw I) :
    fermionJetTensorEquiv I (rightFirstLaw I R x)=rightFirstTensor I R (fermionJetTensorEquiv I x) := by
  simp only [rightFirstLaw,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply]

theorem actual_right_first_law_hc (R : SU2) (x : FermionJetLaw I) :
    actualFermionJetHc I (rightFirstLaw I R x)=rightFirstLaw I R (actualFermionJetHc I x) := by
  apply (fermionJetTensorEquiv I).injective
  simp only [actualFermionJetHc,AlgEquiv.apply_symm_apply,actual_right_first_tensor_square]
  exact actual_right_first_tensor_hc I R _

end AASCKleinGordon.StructuralSM.CustodialMatter
