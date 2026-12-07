import SSMCommonBosonicDensityFormedLaw
import SSMFermionFormedConnection

/-! A declared local law in one common algebra. Its bosonic and fermion
terms read the SAME formed connection and admitted original EH operand.
No scalar valuation is applied to any odd generator. This is a local
gauge-law statement, not a receiving theorem for complete original admission. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CommonBosonicDensity
open BosonicJet GradedGauge AASCSemanticExhaustion PhysicalConnection PhysicalOperative
open CommonBosonicJet RetainedSource

variable (a : Parameters) (s : ℝ) (Ω : TopologicalSpace.Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def sameEHFermionPolynomial (x : SameEHSource a s Ω n I) : FermionJetLaw I :=
  fermionEHKineticDensity I x.original.old.data.metric.val
    x.original.old.data.metric.property x.point
    (fermionFormedConnection I x.point x.connection) +
  (nativeRealClockVolume (sameEHMetric a s Ω n I x) : ℂ) •
    fermionJetLawInclude I
      (physicalChargedLaw I (representedChargedParameters a s Ω n I x.original))

def commonSameEHLocalLaw (law : LocalLaw.LocalLawParameters)
    (x : SameEHSource a s Ω n I) : CommonJetLaw I :=
  commonSameEHBosonicLaw a s Ω n I law x +
    commonFermionLawInclude I (sameEHFermionPolynomial a s Ω n I x)

theorem actual_same_eh_formed_fermion_polynomial_covariance
    (g : GlobalPhysicalGaugeFunction) (x : SameEHSource a s Ω n I) :
    actualFermionRowFirstLawEquiv I (g.value x.point)⁻¹
      (fermionFormedCorrection I x.point g)
      (sameEHFermionPolynomial a s Ω n I (changeBosonicSource a s Ω n I g x)) =
        sameEHFermionPolynomial a s Ω n I x := by
  unfold sameEHFermionPolynomial
  change actualFermionRowFirstLawEquiv I (g.value x.point)⁻¹
    (fermionFormedCorrection I x.point g)
    (fermionEHKineticDensity I x.original.old.data.metric.val
      x.original.old.data.metric.property x.point
      (fermionFormedConnection I x.point (transformedFormedConnection x.point x.connection g)) +
    (nativeRealClockVolume (sameEHMetric a s Ω n I x) : ℂ) •
      fermionJetLawInclude I
        (physicalChargedLaw I (representedChargedParameters a s Ω n I x.original))) = _
  rw [map_add, actual_formed_fermion_eh_density, map_smul,
    actual_fermion_row_first_original_square, physical_charged_law_gauge_invariant]

theorem actual_common_same_eh_local_law_covariance (law : LocalLaw.LocalLawParameters)
    (g : GlobalPhysicalGaugeFunction) (x : SameEHSource a s Ω n I) :
    commonSmoothAction I x.point g
      (commonSameEHLocalLaw a s Ω n I law (changeBosonicSource a s Ω n I g x)) =
        commonSameEHLocalLaw a s Ω n I law x := by
  unfold commonSameEHLocalLaw
  rw [map_add, actual_same_eh_common_bosonic_law_covariance,
    actual_common_smooth_fermion_law_square]
  rw [← fermion_formed_correction_is_smooth, actual_same_eh_formed_fermion_polynomial_covariance]

theorem actual_common_same_eh_fermion_recovery (x : SameEHSource a s Ω n I) :
    commonFermionLawRetract I (commonFermionLawInclude I
      (sameEHFermionPolynomial a s Ω n I x)) = sameEHFermionPolynomial a s Ω n I x :=
  actual_common_fermion_law_retraction I _

end AASCKleinGordon.StructuralSM.CommonBosonicDensity
