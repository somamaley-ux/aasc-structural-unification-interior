import SSMCommonBosonicJetPhysicalEvaluation
import SSMCommonBosonicJetSmoothAction

/-! The complete common coefficient action is interpreted on the actual
formed Higgs and the SAME independently generated fermion jets. The
bosonic evaluation square is valid for every polynomial. It does not
evaluate any exterior generator. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CommonBosonicJet
open BosonicJet GradedGauge PhysicalConnection PhysicalOperative AASCSemanticExhaustion
open scoped TensorProduct
universe u

def formedHiggsEvaluation (p : CoordinatePoint) (H : FormedHiggsAt p) :
    HiggsJetPolynomial →ₐ[ℂ] ℂ :=
  sameJetEvaluation (physicalEvenValues (H.value p))
    (fun mu => physicalEvenValues (formedHiggsFirstJet p H mu))

theorem actual_entire_formed_higgs_evaluation_square (p : CoordinatePoint)
    (H : FormedHiggsAt p) (g : GlobalPhysicalGaugeFunction) (P : HiggsJetPolynomial) :
    formedHiggsEvaluation p H (evenFirstAction
      (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation (g.value p)⁻¹)
      (smoothEvenCorrection p g) P) =
        formedHiggsEvaluation p (transformedFormedHiggs p H g) P := by
  unfold formedHiggsEvaluation smoothEvenCorrection
  rw [actual_entire_conjugate_higgs_evaluation_square]
  rw [actual_transformed_formed_higgs_first_jet]
  rfl

def commonHiggsCoefficient (I : Type u) (P : HiggsJetPolynomial) : CommonJetLaw I :=
  P ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (FermionJetIndex (OddIndex I) →₀ ℂ))

theorem actual_common_smooth_higgs_coefficient_square (I : Type u) [Fintype I]
    (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction) (P : HiggsJetPolynomial) :
    commonSmoothAction I p g (commonHiggsCoefficient I P) =
      commonHiggsCoefficient I (evenFirstAction
        (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation (g.value p)⁻¹)
        (smoothEvenCorrection p g) P) := by
  change evenFirstAction _ _ P ⊗ₜ[ℂ] exteriorAut _ 1 = _
  rw [map_one]
  rfl

theorem actual_same_higgs_common_action_and_evaluation (I : Type u) [Fintype I]
    (p : CoordinatePoint) (H : FormedHiggsAt p) (g : GlobalPhysicalGaugeFunction)
    (P : HiggsJetPolynomial) :
    commonSmoothAction I p g (commonHiggsCoefficient I P) =
      commonHiggsCoefficient I (evenFirstAction
        (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation (g.value p)⁻¹)
        (smoothEvenCorrection p g) P) ∧
    formedHiggsEvaluation p H (evenFirstAction
      (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation (g.value p)⁻¹)
      (smoothEvenCorrection p g) P) =
        formedHiggsEvaluation p (transformedFormedHiggs p H g) P :=
  ⟨actual_common_smooth_higgs_coefficient_square I p g P,
    actual_entire_formed_higgs_evaluation_square p H g P⟩

theorem actual_common_smooth_inverse_receipt (I : Type u) [Fintype I]
    (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction) (x : CommonJetLaw I) :
    (commonSmoothAction I p g).symm (commonSmoothAction I p g x) = x ∧
      commonSmoothAction I p g ((commonSmoothAction I p g).symm x) = x :=
  ⟨(commonSmoothAction I p g).symm_apply_apply x,
    (commonSmoothAction I p g).apply_symm_apply x⟩

theorem actual_common_smooth_old_law_recovery (I : Type u) [Fintype I]
    (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction) (x : FermionJetLaw I) :
    commonFermionLawRetract I (commonSmoothAction I p g (commonFermionLawInclude I x)) =
      actualFermionRowFirstLawEquiv I (g.value p)⁻¹
        (fermionSmoothForwardCorrection I p (g.at p) originalCoordinateDirection) x := by
  rw [actual_common_smooth_fermion_law_square, actual_common_fermion_law_retraction]

end AASCKleinGordon.StructuralSM.CommonBosonicJet
