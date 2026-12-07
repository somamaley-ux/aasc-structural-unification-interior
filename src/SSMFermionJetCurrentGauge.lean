import SSMFermionJetLocalGauge
import SSMFermionJetDensityCurrent

/-! Actual whole current covariance follows by taking the already proved
ordinary potential variation of the whole kinetic law. Component entries
are not asserted invariant; the potential direction transforms by Ad. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open AASCSemanticExhaustion AASCMetricConstruction RetainedSource.FlatWeyl
universe u
variable (I : Type u) [Fintype I]

def fermionActualConnectionDirection (g : ActualGauge.SMGroup)
    (B : FermionConnectionOperand I) : FermionConnectionOperand I :=
  fun mu => fermionActualGaugeMatrix I g⁻¹*B mu*fermionActualGaugeMatrix I g

theorem fermion_actual_connection_transform_add (g : ActualGauge.SMGroup)
    (C A B : FermionConnectionOperand I) :
    fermionActualConnectionTransform I g C (A+B)=
      fermionActualConnectionTransform I g C A+fermionActualConnectionDirection I g B := by
  funext mu
  simp only [fermionActualConnectionTransform,fermionActualConnectionDirection,
    fermionTransformedPotential,Pi.add_apply,mul_add,add_mul]
  abel

theorem fermion_real_kinetic_add_direction (sigma : FermionSpinConvention)
    (A B : FermionConnectionOperand I) :
    fermionRealKinetic I sigma (A+B)=fermionRealKinetic I sigma A+fermionRealCurrent I sigma B := by
  simpa only [Complex.ofReal_one,one_smul] using
    fermion_real_kinetic_connection_variation I sigma A B 1

theorem actual_fermion_first_real_current_covariance (g : ActualGauge.SMGroup)
    (C : FermionConnectionOperand I) (sigma : FermionSpinConvention) (B : FermionConnectionOperand I) :
    actualFermionRowFirstLawEquiv I g C
      (fermionRealCurrent I sigma (fermionActualConnectionDirection I g B))=fermionRealCurrent I sigma B := by
  have h := actual_fermion_first_real_kinetic_covariance I g C ((0 : FermionConnectionOperand I)+B) sigma
  rw [fermion_actual_connection_transform_add,fermion_real_kinetic_add_direction,map_add,
    actual_fermion_first_real_kinetic_covariance,fermion_real_kinetic_add_direction] at h
  exact add_left_cancel h

theorem actual_fermion_frame_direction_square (g : ActualGauge.SMGroup)
    (frame : CoordinatePoint ≃L[ℝ] CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) :
    fermionActualConnectionDirection I g (fermionFramePotential I frame T)=
      fermionFramePotential I frame (fermionActualGaugeMatrix I g⁻¹*T*fermionActualGaugeMatrix I g) := by
  funext mu
  simp only [fermionActualConnectionDirection,fermionFramePotential,mul_smul_comm,smul_mul_assoc]

variable {Ω : TopologicalSpace.Opens CoordinatePoint}

theorem actual_fermion_first_eh_current_density_covariance (g : ActualGauge.SMGroup)
    (C : FermionConnectionOperand I) (H : MetricSourceProbe Ω)
    (inside : H∈wickOriginalMetricNeighborhood Ω) (p : CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) :
    actualFermionRowFirstLawEquiv I g C (fermionEHCurrentDensity I H inside p
      (fermionActualGaugeMatrix I g⁻¹*T*fermionActualGaugeMatrix I g))=
      fermionEHCurrentDensity I H inside p T := by
  unfold fermionEHCurrentDensity fermionEHCurrent fermionFrameRealCurrent
  rw [map_smul,← actual_fermion_frame_direction_square,
    actual_fermion_first_real_current_covariance]

end AASCKleinGordon.StructuralSM.GradedGauge
