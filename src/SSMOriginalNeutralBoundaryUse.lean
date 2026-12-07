import SSMOriginalNeutralSourceRoot
import SSMGenerationFixedPacketUses

/-! Original P0 Definition2.1/section2.1 B input and source-call receiving,
preferred primitive-standing edition PDF5-8/14-15; FCGS-I Def3.5/Th3.6 PDF8-9.
The original weak inventory and call-indexed recording/admission relations are
RECEIVED inputs. This constructs their lossless receiving map and connects the
existing fixed-packet expression interpreter to the actual neutral protocol.
It does not construct physical licensing, CN/OccN or full original coverage.
No scalar answer or desired receiving equality is a source input.
-/
noncomputable section
namespace AASC.SMOriginalNeutralBoundaryUse

open Matrix
open AASCKleinGordon.StructuralSM.GenerationPacket
set_option autoImplicit false

universe u v w x
variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Original operative B operands. Only the preparation witness at the source
endpoint and detection witness at the readout endpoint are used by this call. -/
structure BoundaryInput (s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I) where
  preparationEndpoint : LeptonEndpoint I
  preparation : s.NeutralPreparation preparationEndpoint
  detectionEndpoint : LeptonEndpoint I
  detection : s.NeutralDetection detectionEndpoint
  length : ℝ
  energy : ℝ

/-- The opposite, unused witness slots are filled only by the original source
constructors. They are not new roots or independent physical facts. -/
def receiveInput (p : OriginalFamilyParameters) {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    (q : BoundaryInput s) : AASC.SMOriginalNeutralSourceRoot.Protocol s :=
  ⟨⟨q.preparationEndpoint, q.preparation, s.detect q.preparationEndpoint⟩,
   ⟨q.detectionEndpoint, s.prepare q.detectionEndpoint, q.detection⟩,
   p.massScale, q.length, q.energy⟩

def recoverInput {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I} (p : AASC.SMOriginalNeutralSourceRoot.Protocol s) : BoundaryInput s :=
  ⟨p.preparationRoot.endpoint, p.preparationRoot.preparation,
   p.detectionRoot.endpoint, p.detectionRoot.detection, p.length, p.energy⟩

theorem receiveInput_retraction (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I} (q : BoundaryInput s) :
    recoverInput (receiveInput p q) = q := by
  cases q
  rfl

theorem receiveInput_injective (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I} : Function.Injective (receiveInput p (s := s)) := by
  intro q r h
  have h' := congrArg (recoverInput (s := s)) h
  simpa only [receiveInput_retraction] using h'

/-- The source's B expression in the already accepted original fixed-packet
grammar. Neither propagation leaf can choose a different mass/vacuum packet. -/
def boundaryExpression {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    (q : BoundaryInput s) : OriginalFamilyUse I :=
  .trace (.compose
    (.compose (.compose
      (.generator (.leptonProjection q.detectionEndpoint))
      (.generator (.propagation q.length q.energy)))
      (.generator (.leptonProjection q.preparationEndpoint)))
    (.adjoint (.generator (.propagation q.length q.energy))))

theorem boundary_expression_fixed_packet (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I} (q : BoundaryInput s) :
    ∀ g ∈ familyUseGenerators (originalUseFamily p (boundaryExpression q)),
      familyGeneratorParameters p g :=
  originalUse_all_leaves_same_parameters p (boundaryExpression q)

theorem received_mathematical_domain (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I} (q : BoundaryInput s) :
    AASC.SMOriginalNeutralSourceRoot.MathematicalDomain (receiveInput p q) ↔ 0 < q.energy := by
  simp [AASC.SMOriginalNeutralSourceRoot.MathematicalDomain, receiveInput, p.massScale_pos]

/-- Actual interpreter computation, not an independently supplied reader law. -/
theorem original_boundary_expression_readout (z : EdgePhases I)
    (p : OriginalFamilyParameters) {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    (q : BoundaryInput s) (hE : 0 < q.energy) :
    evalOriginalFamilyUse z p (boundaryExpression q) =
      .ok (.scalar (AASC.SMOriginalNeutralSourceRoot.computedTrace (receiveInput p q))) := by
  simp [boundaryExpression, evalOriginalFamilyUse, originalUseFamily,
    originalGeneratorFamily, evalFamilyUse, evalFamilyGenerator, p.massScale_pos,
    hE, composeFamilyValues, adjointFamilyValue, traceFamilyValue,
    AASC.SMOriginalNeutralSourceRoot.computedTrace, AASC.SMOriginalNeutralSourceRoot.nativeAction, AASC.SMOriginalNeutralSourceRoot.propagation, receiveInput]

/-- This is the existing matrix interpreter's domain error, not an original
source failure classification or a statement about standing. -/
theorem original_boundary_expression_energy_error (z : EdgePhases I)
    (p : OriginalFamilyParameters) {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    (q : BoundaryInput s) (hE : q.energy ≤ 0) :
    evalOriginalFamilyUse z p (boundaryExpression q) = .error .parameterDomain := by
  simp [boundaryExpression, evalOriginalFamilyUse, originalUseFamily,
    originalGeneratorFamily, evalFamilyUse, evalFamilyGenerator, p.massScale_pos,
    not_lt_of_ge hE]

/-- Original source-owned recording/admission at the actual B input. These
relations include the original status, diagnostics, history and authority.
An arbitrary mathematical instance is not thereby physically authorized. -/
structure SourceRecords (s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I) where
  Status : Type v
  Diagnostic : Type w
  History : Type x
  Authority : Type x
  Recorded : BoundaryInput s → Status → List Diagnostic → History → Authority → Type x
  Admitted : BoundaryInput s → Status → List Diagnostic → History → Authority → Prop

structure SourceRecord {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I} (k : SourceRecords s)
    (q : BoundaryInput s) where
  status : k.Status
  diagnostics : List k.Diagnostic
  history : k.History
  authority : k.Authority
  actualRecord : k.Recorded q status diagnostics history authority

def SourceAdmitted {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I} {k : SourceRecords s}
    {q : BoundaryInput s} (r : SourceRecord k q) : Prop :=
  k.Admitted q r.status r.diagnostics r.history r.authority

/-- Source input identity is retained in both lifted history and authority.
Recorded is the actual original-record fibre over that SAME input/protocol,
not a choice of some record sharing a numerical answer. -/
def receivingSchema (p : OriginalFamilyParameters) {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    (k : SourceRecords s) : AASC.SMOriginalNeutralSourceRoot.OriginalUseSchema s where
  Status := k.Status
  Diagnostic := k.Diagnostic
  History := BoundaryInput s × k.History
  Authority := BoundaryInput s × k.Authority
  Recorded := fun protocol status diagnostics history authority =>
    (Sigma fun q : BoundaryInput s =>
      (PLift (q = history.1 ∧ q = authority.1 ∧ receiveInput p q = protocol) ×
        k.Recorded q status diagnostics history.2 authority.2))
  Admitted := fun protocol status diagnostics history authority =>
    history.1 = authority.1 ∧ receiveInput p history.1 = protocol ∧
      k.Admitted history.1 status diagnostics history.2 authority.2

def receiveRecord (p : OriginalFamilyParameters) {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    {k : SourceRecords s} {q : BoundaryInput s} (r : SourceRecord k q) :
    AASC.SMOriginalNeutralSourceRoot.RecordedUse (receivingSchema p k) (receiveInput p q) where
  status := r.status
  diagnostics := r.diagnostics
  history := (q, r.history)
  authority := (q, r.authority)
  actualRecord := ⟨q, ⟨⟨⟨rfl, rfl, rfl⟩⟩, r.actualRecord⟩⟩

/-- No selector: the original input and actual original record are recovered
from the witnessed fibre already stored in this particular received record. -/
def recoverRecord (p : OriginalFamilyParameters) {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    {k : SourceRecords s} {protocol : AASC.SMOriginalNeutralSourceRoot.Protocol s}
    (r : AASC.SMOriginalNeutralSourceRoot.RecordedUse (receivingSchema p k) protocol) :
    (Σ q : BoundaryInput s, SourceRecord k q) :=
  ⟨r.actualRecord.1, ⟨r.status, r.diagnostics, r.history.2, r.authority.2,
    r.actualRecord.2.2⟩⟩

theorem original_record_recovery (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I} {k : SourceRecords s} {q : BoundaryInput s}
    (r : SourceRecord k q) : recoverRecord p (receiveRecord p r) = ⟨q, r⟩ := by
  cases r
  rfl

theorem source_admission_receiving_iff (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I} {k : SourceRecords s} {q : BoundaryInput s}
    (r : SourceRecord k q) :
    AASC.SMOriginalNeutralSourceRoot.SourceAdmitted (receiveRecord p r) ↔ SourceAdmitted r := by
  simp [AASC.SMOriginalNeutralSourceRoot.SourceAdmitted, receiveRecord, receivingSchema, SourceAdmitted]

theorem received_record_retains_original_call (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I} {k : SourceRecords s} {q : BoundaryInput s}
    (r : SourceRecord k q) :
    (receiveRecord p r).history = (q, r.history) ∧
      (receiveRecord p r).authority = (q, r.authority) ∧
      (receiveRecord p r).status = r.status ∧
      (receiveRecord p r).diagnostics = r.diagnostics := ⟨rfl, rfl, rfl, rfl⟩

theorem observed_record_recovers_original (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I} {k : SourceRecords s} {q : BoundaryInput s}
    (r : SourceRecord k q) :
    recoverRecord p (AASC.SMOriginalNeutralSourceRoot.observe (receiveRecord p r)).original = ⟨q, r⟩ :=
  original_record_recovery p r

/-- Original admission plus the actual source record is retained; the answer
is computed by the existing fixed-packet interpreter. No reader-equality or
complete neutral-receipt conclusion is an input. -/
theorem admitted_source_use_receiving_square (z : EdgePhases I)
    (p : OriginalFamilyParameters) {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    {k : SourceRecords s} {q : BoundaryInput s} (r : SourceRecord k q)
    (admitted : SourceAdmitted r) (hE : 0 < q.energy) :
    ∃ value : ℂ,
      evalOriginalFamilyUse z p (boundaryExpression q) = .ok (.scalar value) ∧
      AASC.SMOriginalNeutralSourceRoot.NativeReadoutGraph (receiveRecord p r) value ∧
      recoverRecord p (AASC.SMOriginalNeutralSourceRoot.observe (receiveRecord p r)).original = ⟨q, r⟩ := by
  refine ⟨AASC.SMOriginalNeutralSourceRoot.computedTrace (receiveInput p q),
    original_boundary_expression_readout z p q hE, ?_,
    observed_record_recovers_original p r⟩
  exact ⟨(source_admission_receiving_iff p r).mpr admitted,
    (received_mathematical_domain p q).mpr hE, rfl⟩

end AASC.SMOriginalNeutralBoundaryUse
