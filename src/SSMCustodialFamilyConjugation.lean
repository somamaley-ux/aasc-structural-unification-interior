import SSMCustodialFamilyFirstJet
import SSMFermionJetFirstHc

/-! Actual independent-conjugate compatibility of the same family rows,
then product-reversing h.c. covariance on the WHOLE first-jet law. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialFamilyReception
open GradedGauge
open scoped TensorProduct
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

def familyConjugateFree : (OddIndex I →₀ ℂ) →ₛₗ[starRingEnd ℂ] (OddIndex I →₀ ℂ) where
  toFun := conjugateFreeSwap (oddConjugateIndex I)
  map_add' := conjugate_free_swap_add _
  map_smul' := conjugate_free_swap_smul _

theorem actual_family_free_conjugate_generator (F : GenerationPacket.OriginalFamilyBasis I)
    (k : OddIndex I) :
    conjugateFreeSwap (oddConjugateIndex I) (familyFreeLinear I F (Finsupp.single k 1))=
      familyFreeLinear I F (conjugateFreeSwap (oddConjugateIndex I) (Finsupp.single k 1)) := by
  rw [actual_family_free_single,one_smul]
  change familyConjugateFree I (familyFreeImage I F k)=_
  simp only [familyFreeImage,map_sum,map_smulₛₗ]
  simp only [familyConjugateFree,conjugate_free_swap_single,star_one]
  rw [actual_family_free_single,one_smul]
  simp only [familyFreeImage,odd_family_unitary_conjugate,dual_basis_unitary_entry,
    odd_family_conjugate_member,odd_family_conjugate_replace]
  apply Finset.sum_congr rfl
  intro j _
  change star ((oddFamilyUnitary I F k : Matrix I I ℂ) (oddFamilyMember k) j) •
      conjugateFreeSwap (oddConjugateIndex I) (Finsupp.single (oddFamilyReplace k j) 1)=_
  rw [conjugate_free_swap_single,star_one]

theorem actual_family_free_conjugate (F : GenerationPacket.OriginalFamilyBasis I)
    (x : OddIndex I →₀ ℂ) :
    conjugateFreeSwap (oddConjugateIndex I) (familyFreeEquiv I F x)=
      familyFreeEquiv I F (conjugateFreeSwap (oddConjugateIndex I) x) := by
  change conjugateFreeSwap (oddConjugateIndex I) (familyFreeLinear I F x)=_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,conjugate_free_swap_add,hx,hy]
  | single k c =>
    have h : Finsupp.single k c=c • (Finsupp.single k 1 : OddIndex I →₀ ℂ) := by simp
    rw [h,map_smul,conjugate_free_swap_smul,conjugate_free_swap_smul,map_smul,
      actual_family_free_conjugate_generator]
    rfl

theorem actual_family_first_free_conjugate (F : GenerationPacket.OriginalFamilyBasis I)
    (x : FermionJetIndex (OddIndex I) →₀ ℂ) :
    conjugateFreeSwap (fermionJetConjugateIndex (oddConjugateIndex I)) (familyFirstFree I F x)=
      familyFirstFree I F (conjugateFreeSwap (fermionJetConjugateIndex (oddConjugateIndex I)) x) := by
  apply fermion_jet_first_conjugate_map
  · intro y
    exact actual_family_free_conjugate I F y
  · intro mu y
    simp

theorem actual_family_first_tensor_hc (F : GenerationPacket.OriginalFamilyBasis I)
    (x : FermionJetTensorLaw I) :
    actualFermionJetTensorHc I (familyFirstTensorEquiv I F x)=
      familyFirstTensorEquiv I F (actualFermionJetTensorHc I x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul p y =>
    change polynomialHc evenConjugateIndex p ⊗ₜ[ℂ]
        exteriorHc (fermionJetConjugateIndex (oddConjugateIndex I))
          (exteriorAut (familyFirstFree I F) y)=
      polynomialHc evenConjugateIndex p ⊗ₜ[ℂ]
        exteriorAut (familyFirstFree I F)
          (exteriorHc (fermionJetConjugateIndex (oddConjugateIndex I)) y)
    rw [exterior_hc_aut_commutes _ _ (actual_family_first_free_conjugate I F)]

theorem actual_family_first_law_hc (F : GenerationPacket.OriginalFamilyBasis I)
    (x : FermionJetLaw I) :
    actualFermionJetHc I (familyFirstLawEquiv I F x)=
      familyFirstLawEquiv I F (actualFermionJetHc I x) := by
  apply (fermionJetTensorEquiv I).injective
  simp only [actualFermionJetHc,AlgEquiv.apply_symm_apply,actual_family_first_tensor_square]
  exact actual_family_first_tensor_hc I F _

end AASCKleinGordon.StructuralSM.CustodialFamilyReception
