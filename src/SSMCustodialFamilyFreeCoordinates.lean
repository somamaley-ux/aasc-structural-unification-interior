import SSMGradedGaugeFamilyEquiv
import SSMFermionJetFirstAlgebra

/-! Actual complex-free five-family substitution. Its inverse is constructed
from the same five unitary inverses; no field or kinetic covariance is assumed.
Every gauge, spin and independent conjugate coordinate is retained. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialFamilyReception
open GradedGauge
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

def familyFreeImage (F : GenerationPacket.OriginalFamilyBasis I) (k : OddIndex I) :
    OddIndex I →₀ ℂ :=
  ∑ j : I,((oddFamilyUnitary I F k : Matrix I I ℂ) (oddFamilyMember k) j) •
    Finsupp.single (oddFamilyReplace k j) 1

def familyFreeLinear (F : GenerationPacket.OriginalFamilyBasis I) :
    (OddIndex I →₀ ℂ) →ₗ[ℂ] (OddIndex I →₀ ℂ) :=
  Finsupp.linearCombination ℂ (familyFreeImage I F)

theorem actual_family_free_single (F : GenerationPacket.OriginalFamilyBasis I)
    (k : OddIndex I) (c : ℂ) :
    familyFreeLinear I F (Finsupp.single k c)=c • familyFreeImage I F k := by
  simp [familyFreeLinear]

theorem actual_family_free_generator_composition (F G : GenerationPacket.OriginalFamilyBasis I)
    (k : OddIndex I) :
    familyFreeLinear I G (familyFreeLinear I F (Finsupp.single k 1))=
      familyFreeLinear I (familyBasisProduct I F G) (Finsupp.single k 1) := by
  rw [actual_family_free_single,one_smul]
  unfold familyFreeImage
  rw [map_sum,actual_family_free_single,one_smul]
  simp only [map_smul,actual_family_free_single,one_smul,familyFreeImage,
    odd_family_replace_unitary,odd_family_replace_member,odd_family_replace_replace,
    odd_family_unitary_product]
  exact family_row_composition I _ _ _ _

theorem actual_family_free_composition (F G : GenerationPacket.OriginalFamilyBasis I) :
    (familyFreeLinear I G).comp (familyFreeLinear I F)=
      familyFreeLinear I (familyBasisProduct I F G) := by
  apply LinearMap.ext
  intro m
  change familyFreeLinear I G (familyFreeLinear I F m)=_
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single k c =>
    have h : Finsupp.single k c=c • (Finsupp.single k 1 : OddIndex I →₀ ℂ) := by simp
    rw [h,map_smul,map_smul,map_smul,actual_family_free_generator_composition]

theorem actual_family_free_generator_identity (k : OddIndex I) :
    familyFreeLinear I (familyBasisOne I) (Finsupp.single k 1)=Finsupp.single k 1 := by
  rw [actual_family_free_single,one_smul]
  simp [familyFreeImage,odd_family_unitary_one,Matrix.one_apply,odd_family_replace_self]

theorem actual_family_free_identity :
    familyFreeLinear I (familyBasisOne I)=LinearMap.id := by
  apply LinearMap.ext
  intro m
  change familyFreeLinear I (familyBasisOne I) m=m
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single k c =>
    have h : Finsupp.single k c=c • (Finsupp.single k 1 : OddIndex I →₀ ℂ) := by simp
    rw [h,map_smul,actual_family_free_generator_identity]

def familyFreeEquiv (F : GenerationPacket.OriginalFamilyBasis I) :
    (OddIndex I →₀ ℂ) ≃ₗ[ℂ] (OddIndex I →₀ ℂ) where
  toLinearMap := familyFreeLinear I F
  invFun := familyFreeLinear I (familyBasisInverse I F)
  left_inv := by
    intro x
    have h := actual_family_free_composition I F (familyBasisInverse I F)
    rw [family_basis_inverse_right,actual_family_free_identity] at h
    exact DFunLike.congr_fun h x
  right_inv := by
    intro x
    have h := actual_family_free_composition I (familyBasisInverse I F) F
    rw [family_basis_inverse_left,actual_family_free_identity] at h
    exact DFunLike.congr_fun h x

theorem actual_family_free_equiv_single (F : GenerationPacket.OriginalFamilyBasis I)
    (k : OddIndex I) : familyFreeEquiv I F (Finsupp.single k 1)=familyFreeImage I F k := by
  exact (actual_family_free_single I F k 1).trans (one_smul _ _)

end AASCKleinGordon.StructuralSM.CustodialFamilyReception
