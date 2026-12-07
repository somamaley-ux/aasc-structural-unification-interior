import SSMCustodialFamilyFreeCoordinates
import SSMCustodialFamilyZerothReception

/-! The complex-free family map is compared with the ORIGINAL
EvenPolynomial-linear exterior substitution on every element, through the
actual scalar-extension tensor equivalence. No equality of the two differently
typed exterior algebras is assumed. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialFamilyReception
open GradedGauge
open scoped TensorProduct
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

def familyTensorEquiv (F : GenerationPacket.OriginalFamilyBasis I) :
    ChargedTensorAlgebra I ≃ₐ[ℂ] ChargedTensorAlgebra I :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : ChargedSM.EvenPolynomial ≃ₐ[ℂ] ChargedSM.EvenPolynomial)
    (exteriorAut (familyFreeEquiv I F))

theorem actual_family_tensor_generator_square (F : GenerationPacket.OriginalFamilyBasis I)
    (k : OddIndex I) :
    chargedTensorEquiv I
      (fullFamilyLawMap I F (ChargedPolynomial.odd ChargedSM.EvenPolynomial k))=
      familyTensorEquiv I F
        (chargedTensorEquiv I (ChargedPolynomial.odd ChargedSM.EvenPolynomial k)) := by
  rw [full_family_generator,map_sum,charged_tensor_odd_square]
  simp only [map_smul,charged_tensor_odd_square]
  change (∑ j : I,((oddFamilyUnitary I F k : Matrix I I ℂ) (oddFamilyMember k) j) •
      ((1 : ChargedSM.EvenPolynomial) ⊗ₜ[ℂ] ChargedPolynomial.odd ℂ (oddFamilyReplace k j)))=
    (1 : ChargedSM.EvenPolynomial) ⊗ₜ[ℂ]
      exteriorAut (familyFreeEquiv I F) (ChargedPolynomial.odd ℂ k)
  rw [ChargedPolynomial.odd,exterior_aut_generator,actual_family_free_equiv_single]
  simp only [familyFreeImage,map_sum,map_smul,TensorProduct.tmul_sum,TensorProduct.tmul_smul]
  rfl

theorem actual_family_scalar_extension_square (F : GenerationPacket.OriginalFamilyBasis I)
    (x : ChargedSM.LawAlgebra I) :
    chargedTensorEquiv I (fullFamilyLawMap I F x)=
      familyTensorEquiv I F (chargedTensorEquiv I x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap p =>
    rw [AlgHom.commutes,charged_tensor_coefficient_square]
    change p ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIndex I →₀ ℂ))=
      p ⊗ₜ[ℂ] exteriorAut (familyFreeEquiv I F) 1
    rw [map_one]
  | ι m =>
    induction m using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add m n hm hn => simp only [map_add,hm,hn]
    | single k p =>
      have h : ExteriorAlgebra.ι ChargedSM.EvenPolynomial (Finsupp.single k p)=
          algebraMap ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra I) p*
            ChargedPolynomial.odd ChargedSM.EvenPolynomial k := by
        rw [← Algebra.smul_def,ChargedPolynomial.odd,← map_smul]
        congr 1
        simp
      rw [h,map_mul,map_mul,map_mul,map_mul,
        actual_family_tensor_generator_square,AlgHom.commutes,
        charged_tensor_coefficient_square]
      congr 1
      change p ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIndex I →₀ ℂ))=
        p ⊗ₜ[ℂ] exteriorAut (familyFreeEquiv I F) 1
      rw [map_one]
  | mul x y hx hy => simp only [map_mul,hx,hy]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem actual_family_equiv_scalar_extension_square
    (F : GenerationPacket.OriginalFamilyBasis I) (x : ChargedSM.LawAlgebra I) :
    chargedTensorEquiv I (familyLawEquiv I F x)=
      familyTensorEquiv I F (chargedTensorEquiv I x) :=
  actual_family_scalar_extension_square I F x

end AASCKleinGordon.StructuralSM.CustodialFamilyReception
