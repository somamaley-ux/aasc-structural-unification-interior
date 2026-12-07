import SSMBosonicHiggsJetAlgebra
import SSMGradedGaugePhysicalAction

/-! Explicit conservative scalar extension of the SAME whole old law.
Odd generators remain exterior factors and are never evaluated as scalars. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.BosonicJet
open GradedGauge
open scoped TensorProduct
universe u

def oldEvenIncludeAlg : ChargedSM.EvenPolynomial →ₐ[ℂ] HiggsJetPolynomial where
  toRingHom := oldEvenInclude
  commutes' _ := rfl

def oldEvenRetractAlg : HiggsJetPolynomial →ₐ[ℂ] ChargedSM.EvenPolynomial where
  toRingHom := oldEvenRetract
  commutes' r := by simp [oldEvenRetract]

abbrev HiggsJetWholeLaw (I : Type u) :=
  HiggsJetPolynomial ⊗[ℂ] ExteriorAlgebra ℂ (OddIndex I →₀ ℂ)

def oldWholeLawInclude (I : Type u) : ChargedSM.LawAlgebra I →ₐ[ℂ] HiggsJetWholeLaw I :=
  (Algebra.TensorProduct.map oldEvenIncludeAlg (AlgHom.id ℂ _)).comp
    (chargedTensorEquiv I).toAlgHom

def oldWholeLawRetract (I : Type u) : HiggsJetWholeLaw I →ₐ[ℂ] ChargedSM.LawAlgebra I :=
  (chargedTensorEquiv I).symm.toAlgHom.comp
    (Algebra.TensorProduct.map oldEvenRetractAlg (AlgHom.id ℂ _))

theorem old_whole_law_retraction (I : Type u) (x : ChargedSM.LawAlgebra I) :
    oldWholeLawRetract I (oldWholeLawInclude I x) = x := by
  have h (y : ChargedTensorAlgebra I) :
      Algebra.TensorProduct.map oldEvenRetractAlg (AlgHom.id ℂ _)
        (Algebra.TensorProduct.map oldEvenIncludeAlg (AlgHom.id ℂ _) y) = y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul p z =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      change oldEvenRetract (oldEvenInclude p) ⊗ₜ[ℂ] z = p ⊗ₜ[ℂ] z
      rw [old_even_retraction]
    | add x y hx hy => simp only [map_add, hx, hy]
  unfold oldWholeLawRetract oldWholeLawInclude
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe]
  rw [h]
  exact (chargedTensorEquiv I).symm_apply_apply x

theorem old_whole_law_injective (I : Type u) : Function.Injective (oldWholeLawInclude I) :=
  Function.LeftInverse.injective (old_whole_law_retraction I)

theorem same_old_coefficient_and_odd_factor (I : Type u) (p : ChargedSM.EvenPolynomial)
    (z : ExteriorAlgebra ℂ (OddIndex I →₀ ℂ)) :
    oldWholeLawInclude I ((chargedTensorEquiv I).symm (p ⊗ₜ[ℂ] z)) =
      oldEvenInclude p ⊗ₜ[ℂ] z := by
  change Algebra.TensorProduct.map oldEvenIncludeAlg (AlgHom.id ℂ _)
    ((chargedTensorEquiv I) ((chargedTensorEquiv I).symm (p ⊗ₜ[ℂ] z))) = _
  rw [AlgEquiv.apply_symm_apply, Algebra.TensorProduct.map_tmul]
  rfl

end AASCKleinGordon.StructuralSM.BosonicJet
