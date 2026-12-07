import SSMCommonBosonicJetEvenAction
import SSMBosonicHiggsConnection
import SSMFermionJetFirstHc

/-! The actual Higgs state matrix and the old coordinate-pullback action
are compared explicitly. In particular a FORWARD state g uses algebra
parameter g inverse; the two conventions are not identified by notation. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CommonBosonicJet
open BosonicJet GradedGauge PhysicalConnection

def evenRowLinear (M : WeakMatrix) :
    (ChargedSM.EvenIndex →₀ ℂ) →ₗ[ℂ] (ChargedSM.EvenIndex →₀ ℂ) :=
  Finsupp.linearCombination ℂ (fun
    | .inl a => ∑ b, M a b • Finsupp.single (.inl b) (1 : ℂ)
    | .inr a => ∑ b, star (M a b) • Finsupp.single (.inr b) (1 : ℂ))

@[simp] theorem even_row_field (M : WeakMatrix) (a : Fin 2) :
    evenRowLinear M (Finsupp.single (.inl a) 1) =
      ∑ b, M a b • Finsupp.single (.inl b) (1 : ℂ) := by
  simp [evenRowLinear]

@[simp] theorem even_row_conjugate (M : WeakMatrix) (a : Fin 2) :
    evenRowLinear M (Finsupp.single (.inr a) 1) =
      ∑ b, star (M a b) • Finsupp.single (.inr b) (1 : ℂ) := by
  simp [evenRowLinear]

theorem actual_even_higgs_field_profile (g : ActualGauge.SMGroup)
    (x : ChargedSM.EvenIndex → ℂ) (a : Fin 2) :
    physicalEvenRepresentation g x (.inl a) = ∑ b, higgsMatrix g a b * x (.inl b) := by
  change ActualGauge.smHiggs g (fun b => x (.inl b)) a = _
  rw [← actual_higgs_matrix_representation]
  rfl

theorem actual_even_higgs_conjugate_profile (g : ActualGauge.SMGroup)
    (x : ChargedSM.EvenIndex → ℂ) (a : Fin 2) :
    physicalEvenRepresentation g x (.inr a) = ∑ b, star (higgsMatrix g a b) * x (.inr b) := by
  have h := congrArg (fun y : ChargedSM.EvenIndex → ℂ => y (.inl a))
    (actual_even_conjugate_profile_commutes g x)
  change physicalEvenRepresentation g (conjugateProfile evenConjugateIndex x) (.inl a) =
    conjugateProfile evenConjugateIndex (physicalEvenRepresentation g x) (.inl a) at h
  rw [actual_even_higgs_field_profile] at h
  change (∑ b, higgsMatrix g a b * star (x (.inr b))) =
    star (physicalEvenRepresentation g x (.inr a)) at h
  have hs := congrArg star h
  simpa only [star_sum, star_mul, star_star, mul_comm] using hs.symm

theorem actual_even_dual_field_basis (g : ActualGauge.SMGroup) (a : Fin 2) :
    freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation g
        (Finsupp.single (.inl a) 1) =
      ∑ b, higgsMatrix g⁻¹ a b • Finsupp.single (.inl b) (1 : ℂ) := by
  classical
  ext k
  rw [coordinate_dual_basis, actual_even_higgs_field_profile]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem actual_even_dual_conjugate_basis (g : ActualGauge.SMGroup) (a : Fin 2) :
    freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation g
        (Finsupp.single (.inr a) 1) =
      ∑ b, star (higgsMatrix g⁻¹ a b) • Finsupp.single (.inr b) (1 : ℂ) := by
  classical
  ext k
  rw [coordinate_dual_basis, actual_even_higgs_conjugate_profile]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem actual_even_row_linear (g : ActualGauge.SMGroup) :
    evenRowLinear (higgsMatrix g⁻¹) =
      (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation g).toLinearMap := by
  apply Finsupp.lhom_ext
  intro k r
  have hs : Finsupp.single k r = r • Finsupp.single k (1 : ℂ) := by simp
  rw [hs, map_smul, map_smul]
  apply congrArg (fun x => r • x)
  cases k with
  | inl a => exact (even_row_field _ a).trans (actual_even_dual_field_basis g a).symm
  | inr a => exact (even_row_conjugate _ a).trans (actual_even_dual_conjugate_basis g a).symm

theorem actual_even_forward_row_linear (g : ActualGauge.SMGroup) :
    evenRowLinear (higgsMatrix g) =
      (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation g⁻¹).toLinearMap := by
  simpa using actual_even_row_linear g⁻¹

end AASCKleinGordon.StructuralSM.CommonBosonicJet
