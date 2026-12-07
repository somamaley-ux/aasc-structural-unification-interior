import SSMFermionFormedLine
import SSMFermionJetSourceCurrent

/-! A concrete derived fermion kinetic question on the existing operative
source. It reads the actual response connection and UPDATED old metric;
no new admission rule or full original reader is postulated. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.GradedGauge
open AASCSemanticExhaustion AASCMetricConstruction KGQuantum W9 TopologicalSpace
open RetainedSource RetainedSource.FlatWeyl RetainedSource.GaugeConnectionImage
open RetainedSource.GaugeFactorCommutant LocalLaw PhysicalConnection PhysicalOperative
open SSMOriginalReceivingRawResponseGrammar
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (I : Type) [Fintype I] [DecidableEq I]

def fermionResponseConnection (A : SMConnectionJet) : FermionConnectionOperand I :=
  fun mu => fermionSpeciesMatrix I (fun f =>
    physicalLieImage (A.color.value mu) (A.weak.value mu) (A.abelian.value mu) f)

omit [Fintype I] [DecidableEq I] in
theorem actual_fermion_formed_connection_response (p : CoordinatePoint) (A : FormedConnectionAt p) :
    fermionResponseConnection I (formedConnectionJet p A)=fermionFormedConnection I p A := rfl

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)

def physicalFermionKineticReadout (x : PhysicalSource a s Ω n I) (p : CoordinatePoint) :
    FermionJetLaw I :=
  fermionEHKineticDensity I x.base.old.data.metric.val x.base.old.data.metric.property p
    (fermionResponseConnection I (responseConnection x.response))

theorem actual_physical_fermion_formed_readback (x : NeutralSource a s Ω n I)
    (p : CoordinatePoint) (originalPoint : p∈Ω) (A : FormedConnectionAt p) :
    physicalFermionKineticReadout I a s Ω n (formedSource a s Ω n I x p originalPoint A) p=
      fermionEHKineticDensity I x.old.data.metric.val x.old.data.metric.property p
        (fermionFormedConnection I p A) := by
  change fermionEHKineticDensity I x.old.data.metric.val x.old.data.metric.property p
    (fermionResponseConnection I (responseConnection (physicalResponse (formedConnectionJet p A))))=_
  rw [actual_connection_response_readback,actual_fermion_formed_connection_response]

/-- This is the real operative source arrow, derived from actual formed
function jets, not an abstract matrix update relabelled as the source. -/
theorem actual_formed_fermion_source_frame (x : NeutralSource a s Ω n I)
    (p : CoordinatePoint) (originalPoint : p∈Ω) (A : FormedConnectionAt p)
    (g : GlobalPhysicalGaugeFunction) :
    changeFrame a s Ω n (Fin 4) PhysicalConnectionRing (NeutralSource a s Ω n I)
      (physicalFrame (realizedSMFrameJet originalCoordinateDirection p (g.at p)))
      (formedSource a s Ω n I x p originalPoint A)=
      formedSource a s Ω n I x p originalPoint (transformedFormedConnection p A g) := by
  have h := actual_physical_connection_affine_square
    (realizedSMFrameJet originalCoordinateDirection p (g.at p)) (formedConnectionJet p A)
  rw [← actual_formed_transformation_jet p A g] at h
  exact congrArg (fun r : PhysicalFieldResponse =>
    {(formedSource a s Ω n I x p originalPoint A) with response := r}) h

theorem actual_formed_fermion_source_forward_word (x : NeutralSource a s Ω n I)
    (p : CoordinatePoint) (originalPoint : p∈Ω) (A : FormedConnectionAt p)
    (g : GlobalPhysicalGaugeFunction) :
    run a s Ω n PhysicalFieldResponse (NeutralSource a s Ω n I)
      (forwardWord Ω n (Fin 4) PhysicalConnectionRing
        (physicalFrame (realizedSMFrameJet originalCoordinateDirection p (g.at p))))
      (formedSource a s Ω n I x p originalPoint A)=
      some (formedSource a s Ω n I x p originalPoint (transformedFormedConnection p A g)) := by
  rw [actual_forward_word,actual_formed_fermion_source_frame]

/-- Raw coordinate execution does not license a failed original gate. -/
theorem actual_formed_fermion_original_gate (x : NeutralSource a s Ω n I)
    (p : CoordinatePoint) (originalPoint : p∈Ω) (A : FormedConnectionAt p)
    (g : GlobalPhysicalGaugeFunction) :
    gate a s Ω n PhysicalFieldResponse (NeutralSource a s Ω n I)
        (formedSource a s Ω n I x p originalPoint (transformedFormedConnection p A g)) ↔
      gate a s Ω n PhysicalFieldResponse (NeutralSource a s Ω n I)
        (formedSource a s Ω n I x p originalPoint A) := by
  rw [actual_formed_source_old_gate,actual_formed_source_old_gate]

theorem actual_physical_source_fermion_kinetic (x : NeutralSource a s Ω n I)
    (p : CoordinatePoint) (originalPoint : p∈Ω) (A : FormedConnectionAt p)
    (g : GlobalPhysicalGaugeFunction) :
    actualFermionRowFirstLawEquiv I (g.value p)⁻¹ (fermionFormedCorrection I p g)
      (physicalFermionKineticReadout I a s Ω n
        (formedSource a s Ω n I x p originalPoint (transformedFormedConnection p A g)) p)=
      physicalFermionKineticReadout I a s Ω n
        (formedSource a s Ω n I x p originalPoint A) p := by
  rw [actual_physical_fermion_formed_readback,actual_physical_fermion_formed_readback]
  exact actual_formed_fermion_eh_density I p A g _ _

theorem actual_physical_source_fermion_frame_readout (x : NeutralSource a s Ω n I)
    (p : CoordinatePoint) (originalPoint : p∈Ω) (A : FormedConnectionAt p)
    (g : GlobalPhysicalGaugeFunction) :
    actualFermionRowFirstLawEquiv I (g.value p)⁻¹ (fermionFormedCorrection I p g)
      (physicalFermionKineticReadout I a s Ω n
        (changeFrame a s Ω n (Fin 4) PhysicalConnectionRing (NeutralSource a s Ω n I)
          (physicalFrame (realizedSMFrameJet originalCoordinateDirection p (g.at p)))
          (formedSource a s Ω n I x p originalPoint A)) p)=
      physicalFermionKineticReadout I a s Ω n
        (formedSource a s Ω n I x p originalPoint A) p := by
  rw [actual_formed_fermion_source_frame]
  exact actual_physical_source_fermion_kinetic I a s Ω n x p originalPoint A g

/-- Ordinary derivative along an ACTUAL formed-connection source family.
The original incident point and independently computed gate are retained. -/
theorem actual_physical_source_fermion_current_derivative (x : NeutralSource a s Ω n I)
    (p : CoordinatePoint) (originalPoint : p∈Ω) (A B : FormedConnectionAt p)
    (left right : FermionSpinIndex I) (t : ℝ) :
    HasDerivAt (fun r : ℝ => fermionCurrentCoefficient I left right
      (physicalFermionKineticReadout I a s Ω n
        (formedSource a s Ω n I x p originalPoint (formedConnectionLine p A B r)) p))
      ((nativeRealClockVolume (originalEHActMetric x.old.data.metric.val p) : ℂ)*
        ∑ mu,fermionFrameSpin (admittedEHPointFrame x.old.data.metric.val
          x.old.data.metric.property p) mu left.2 right.2*
          fermionFormedConnection I p B mu left.1 right.1) t := by
  simpa only [actual_physical_fermion_formed_readback] using
    actual_formed_fermion_eh_reader_derivative I p A B x.old.data.metric.val
      x.old.data.metric.property left right t

theorem actual_physical_source_fermion_line_gate (x : NeutralSource a s Ω n I)
    (p : CoordinatePoint) (originalPoint : p∈Ω) (A B : FormedConnectionAt p) (t : ℝ) :
    gate a s Ω n PhysicalFieldResponse (NeutralSource a s Ω n I)
      (formedSource a s Ω n I x p originalPoint (formedConnectionLine p A B t)) ↔
      neutralSourceGate a s Ω n I x :=
  actual_formed_source_old_gate a s Ω n I x p originalPoint _

end AASCKleinGordon.StructuralSM.GradedGauge
