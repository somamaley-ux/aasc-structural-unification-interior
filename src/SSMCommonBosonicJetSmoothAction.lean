import SSMCommonBosonicJetWholeAction
import SSMCommonBosonicJetPhysicalRows
import SSMBosonicFormedHiggs
import SSMFermionJetSmoothLaw

/-! The constructed common algebra receives the actual smooth physical
field matrices and their proved line derivatives. Forward state transport
uses the inverse coordinate-algebra parameter. No derivative or action
agreement is supplied as a field. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CommonBosonicJet
open BosonicJet GradedGauge PhysicalConnection PhysicalOperative AASCSemanticExhaustion
universe u

def smoothEvenCorrection (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction) :
    EvenFrameDerivative := fun mu => evenRowLinear (formedHiggsVelocity p g mu)

def smoothOddCorrection (I : Type u) [Fintype I]
    (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction) : OddFrameDerivative I :=
  fun mu => fermionOddRowLinear I
    (fermionSmoothForwardCorrection I p (g.at p) originalCoordinateDirection mu)

def commonSmoothAction (I : Type u) [Fintype I]
    (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction) :
    CommonJetLaw I ≃ₐ[ℂ] CommonJetLaw I :=
  commonFirstAction I (g.value p)⁻¹ (smoothEvenCorrection p g) (smoothOddCorrection I p g)

theorem actual_smooth_even_value_rows (p : CoordinatePoint)
    (g : GlobalPhysicalGaugeFunction) :
    evenRowLinear (higgsMatrix (g.value p)) =
      (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation
        (g.value p)⁻¹).toLinearMap := actual_even_forward_row_linear _

theorem actual_smooth_even_correction_rows (p : CoordinatePoint)
    (g : GlobalPhysicalGaugeFunction) (mu : Fin 4) :
    smoothEvenCorrection p g mu = evenRowLinear (formedHiggsVelocity p g mu) := rfl

theorem actual_common_smooth_fermion_law_square (I : Type u) [Fintype I]
    (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction) (x : FermionJetLaw I) :
    commonSmoothAction I p g (commonFermionLawInclude I x) =
      commonFermionLawInclude I
        (actualFermionRowFirstLawEquiv I (g.value p)⁻¹
          (fermionSmoothForwardCorrection I p (g.at p) originalCoordinateDirection) x) :=
  actual_common_first_fermion_law_square I _ _ _ x

theorem actual_common_smooth_original_law_square (I : Type u) [Fintype I]
    (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction) (x : ChargedSM.LawAlgebra I) :
    commonSmoothAction I p g (commonFermionLawInclude I (fermionJetLawInclude I x)) =
      commonFermionLawInclude I
        (fermionJetLawInclude I (actualRetainedLawAction I (g.value p)⁻¹ x)) :=
  actual_common_first_original_law_square I _ _ _ x

theorem actual_common_smooth_kinetic_square (I : Type u) [Fintype I]
    (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction)
    (A : FermionConnectionOperand I) (sigma : FermionSpinConvention) :
    commonSmoothAction I p g (commonFermionLawInclude I
      (fermionRealKinetic I sigma (fermionActualConnectionTransform I (g.value p)⁻¹
        (fermionSmoothForwardCorrection I p (g.at p) originalCoordinateDirection) A))) =
      commonFermionLawInclude I (fermionRealKinetic I sigma A) := by
  rw [actual_common_smooth_fermion_law_square]
  exact congrArg (commonFermionLawInclude I)
    (actual_smooth_physical_fermion_kinetic_receipt I p (g.at p)
      originalCoordinateDirection A sigma).2

theorem actual_common_smooth_charged_sector_square (I : Type u) [Fintype I]
    (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction)
    (A : FermionConnectionOperand I) (sigma : FermionSpinConvention)
    (Y : ChargedSM.YukawaParameters I) :
    commonSmoothAction I p g (commonFermionLawInclude I
      (fermionPhysicalChargedSector I sigma (fermionActualConnectionTransform I
        (g.value p)⁻¹ (fermionSmoothForwardCorrection I p (g.at p)
          originalCoordinateDirection) A) Y)) =
      commonFermionLawInclude I (fermionPhysicalChargedSector I sigma A Y) := by
  rw [actual_common_smooth_fermion_law_square]
  rw [actual_fermion_charged_sector_covariance]

theorem actual_common_smooth_kinetic_recovery (I : Type u) [Fintype I]
    (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction)
    (A : FermionConnectionOperand I) (sigma : FermionSpinConvention) :
    commonFermionLawRetract I (commonSmoothAction I p g (commonFermionLawInclude I
      (fermionRealKinetic I sigma (fermionActualConnectionTransform I (g.value p)⁻¹
        (fermionSmoothForwardCorrection I p (g.at p) originalCoordinateDirection) A)))) =
      fermionRealKinetic I sigma A := by
  rw [actual_common_smooth_kinetic_square, actual_common_fermion_law_retraction]

theorem actual_common_smooth_derivative_receipt (I : Type u) [Fintype I]
    (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction) :
    (∀ mu i k, HasDerivAt (fun t : ℝ => higgsMatrix
      (g.value (actualGaugeCoordinateLine p (originalCoordinateDirection mu) t)) i k)
      (formedHiggsVelocity p g mu i k) 0) ∧
    (∀ mu i k, HasDerivAt (fun t : ℝ => fermionActualGaugeMatrix I
      (g.value (actualGaugeCoordinateLine p (originalCoordinateDirection mu) t)) i k)
      (fermionSmoothForwardCorrection I p (g.at p) originalCoordinateDirection mu i k) 0) := by
  constructor
  · exact actual_smooth_higgs_entry_derivative p g
  · intro mu i k
    exact actual_fermion_smooth_forward_entry I p (originalCoordinateDirection mu) (g.at p) i k

end AASCKleinGordon.StructuralSM.CommonBosonicJet
