import SSMFermionJetLocalGauge
import SSMFermionJetSmoothFrame
import SSMFermionJetDensityCurrent
import SSMGradedGaugeFamilyWholeLaw

/-! Actual smooth gauge functions supply the universal first-jet
correction. The resulting complete polynomial/h.c. covariance uses the
SAME admitted EH point frame and density. A raw su3/su2/u1 connection-image
comparison and global spin/PDE realization are not inferred. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.GradedGauge
open AASCSemanticExhaustion AASCMetricConstruction PhysicalConnection RetainedSource.FlatWeyl
universe u
variable (I : Type u) [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Both the actual derivative interpretation and whole real polynomial
square are proved; neither is a field received in the input. -/
theorem actual_smooth_fermion_first_kinetic_receipt (p : E) (g : SMGaugeFunctionAt p)
    (directions : Fin 4 → E) (A : FermionConnectionOperand I) (sigma : FermionSpinConvention) :
    (∀ mu a b,HasDerivAt (fun t : ℝ => fermionActualGaugeMatrix I
      (g.value (actualGaugeCoordinateLine p (directions mu) t))⁻¹ a b)
      (fermionSmoothFirstCorrection I p g directions mu a b) 0) ∧
    actualFermionRowFirstLawEquiv I (g.value p) (fermionSmoothFirstCorrection I p g directions)
      (fermionRealKinetic I sigma (fermionActualConnectionTransform I (g.value p)
        (fermionSmoothFirstCorrection I p g directions) A))=fermionRealKinetic I sigma A := by
  constructor
  · intro mu a b
    exact actual_fermion_smooth_correction_is_derivative I p g directions mu a b
  · exact actual_fermion_first_real_kinetic_covariance I (g.value p) _ A sigma

/-- Forward physical field row has the inverse algebra parameter.
This interface directly matches the parent raw-connection update at g. -/
def fermionSmoothForwardCorrection (p : E) (g : SMGaugeFunctionAt p) (directions : Fin 4 → E) :
    FermionConnectionOperand I := fun mu => fermionSmoothGaugeVelocity I p (directions mu) g

omit [Fintype I] in
theorem actual_fermion_smooth_forward_entry (p v : E) (g : SMGaugeFunctionAt p)
    (a b : FermionInternalIndex I) :
    HasDerivAt (fun t : ℝ => fermionActualGaugeMatrix I
      (g.value (actualGaugeCoordinateLine p v t)) a b)
      (fermionSmoothGaugeVelocity I p v g a b) 0 := by
  have h := actual_fermion_full_curve_entry I
    (fun t => g.value (actualGaugeCoordinateLine p v t)) 0
    (fderiv ℝ (colorFunction g.value) p v) (fderiv ℝ (weakFunction g.value) p v)
    (fderiv ℝ (abelianFunction g.value) p v)
    (actual_smooth_color_entry_line p v g) (actual_smooth_weak_entry_line p v g)
    (actual_smooth_phase_entry_line p v g) a b
  simpa only [fermionActualGaugeVelocity,fermionSmoothGaugeVelocity,actualSmoothGaugeVelocity,
    actualGaugeCoordinateLine,zero_smul,add_zero] using h

theorem actual_smooth_physical_fermion_kinetic_receipt (p : E) (g : SMGaugeFunctionAt p)
    (directions : Fin 4 → E) (A : FermionConnectionOperand I) (sigma : FermionSpinConvention) :
    (∀ mu a b,HasDerivAt (fun t : ℝ => fermionActualGaugeMatrix I
      (g.value (actualGaugeCoordinateLine p (directions mu) t)) a b)
      (fermionSmoothForwardCorrection I p g directions mu a b) 0) ∧
    actualFermionRowFirstLawEquiv I (g.value p)⁻¹ (fermionSmoothForwardCorrection I p g directions)
      (fermionRealKinetic I sigma (fermionActualConnectionTransform I (g.value p)⁻¹
        (fermionSmoothForwardCorrection I p g directions) A))=fermionRealKinetic I sigma A := by
  constructor
  · intro mu a b
    exact actual_fermion_smooth_forward_entry I p (directions mu) g a b
  · exact actual_fermion_first_real_kinetic_covariance I (g.value p)⁻¹ _ A sigma

variable {Ω : TopologicalSpace.Opens CoordinatePoint}

def fermionSmoothCoordinateCorrection (p : CoordinatePoint) (g : SMGaugeFunctionAt p) :
    FermionConnectionOperand I :=
  fermionSmoothFirstCorrection I p g (fun mu => Pi.single mu 1)

theorem actual_smooth_fermion_eh_density_covariance (p : CoordinatePoint)
    (g : SMGaugeFunctionAt p) (H : MetricSourceProbe Ω)
    (inside : H∈wickOriginalMetricNeighborhood Ω) (A : FermionConnectionOperand I) :
    actualFermionRowFirstLawEquiv I (g.value p) (fermionSmoothCoordinateCorrection I p g)
      (fermionEHKineticDensity I H inside p (fermionActualConnectionTransform I (g.value p)
        (fermionSmoothCoordinateCorrection I p g) A))=fermionEHKineticDensity I H inside p A := by
  unfold fermionEHKineticDensity
  rw [map_smul,actual_fermion_first_real_kinetic_covariance]

/-- The minimal charged fermion sector and optional D5 extension remain
separate. Both reuse the SAME retained H,L and actual Dirac-conjugation
adapter through the injective original-law inclusion. -/
def fermionPhysicalChargedSector (sigma : FermionSpinConvention) (A : FermionConnectionOperand I)
    (Y : ChargedSM.YukawaParameters I) : FermionJetLaw I :=
  fermionRealKinetic I sigma A+fermionJetLawInclude I (physicalChargedLaw I Y)

def fermionPhysicalChargedD5Sector (sigma : FermionSpinConvention) (A : FermionConnectionOperand I)
    (Y : ChargedSM.YukawaParameters I) (kappa : Matrix I I ℂ) : FermionJetLaw I :=
  fermionRealKinetic I sigma A+fermionJetLawInclude I (physicalChargedD5Law I Y kappa)

theorem actual_fermion_row_first_original_square (g : ActualGauge.SMGroup)
    (C : FermionConnectionOperand I) (x : ChargedSM.LawAlgebra I) :
    actualFermionRowFirstLawEquiv I g C (fermionJetLawInclude I x)=
      fermionJetLawInclude I (actualRetainedLawAction I g x) :=
  actual_fermion_first_law_original_square I g (fun mu => fermionOddRowLinear I (C mu)) x

theorem actual_fermion_charged_sector_covariance (g : ActualGauge.SMGroup)
    (C A : FermionConnectionOperand I) (sigma : FermionSpinConvention) (Y : ChargedSM.YukawaParameters I) :
    actualFermionRowFirstLawEquiv I g C
      (fermionPhysicalChargedSector I sigma (fermionActualConnectionTransform I g C A) Y)=
        fermionPhysicalChargedSector I sigma A Y := by
  unfold fermionPhysicalChargedSector
  rw [map_add,actual_fermion_first_real_kinetic_covariance,actual_fermion_row_first_original_square,
    physical_charged_law_gauge_invariant]

theorem actual_fermion_charged_D5_sector_covariance (g : ActualGauge.SMGroup)
    (C A : FermionConnectionOperand I) (sigma : FermionSpinConvention)
    (Y : ChargedSM.YukawaParameters I) (kappa : Matrix I I ℂ) :
    actualFermionRowFirstLawEquiv I g C
      (fermionPhysicalChargedD5Sector I sigma (fermionActualConnectionTransform I g C A) Y kappa)=
        fermionPhysicalChargedD5Sector I sigma A Y kappa := by
  unfold fermionPhysicalChargedD5Sector
  rw [map_add,actual_fermion_first_real_kinetic_covariance,actual_fermion_row_first_original_square,
    physical_charged_D5_gauge_invariant]

end AASCKleinGordon.StructuralSM.GradedGauge
