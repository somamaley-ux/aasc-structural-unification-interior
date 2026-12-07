import SSMOriginalNeutralQueryInventory

/-!
Original CSP-R section2.3 diagnostic operation on the canonical711 family.
The value sort, partial recorded graph and readout below are CONSTRUCTED from
the EXISTING original observer/composite status operations. They are not fresh
Value/Receipt/readout fields. Their targets remain dependent on the actual
source context; no common chart for unrelated diagnostic sorts is imposed.

Original source authority/interpretation and complete inventory remain their
original explicit premises. This binds the already received native original
operation, not an independent raw authority graph that the old reader forgot.
Whole original comparison transport, standing and N2 are not asserted here.
-/
namespace AASC.SMOriginalNativeDiagnostic
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMWholeSourceReader AASC.SMOriginalNativeSourceBinding
  AASC.SMOriginalProbeFactory AASC.SMOriginalContextAttachment AASC.SMA4Retention
  AASC.SMOriginalNeutralRequest AASC.SMOriginalNeutralQueryInventory
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D} {k : OriginalParticleInputs y}
  {o : OriginalOwner (k := k)} {c : OriginalComposition o} {L : PSM1Operand y}
  {ports : OriginalPorts o} {decls : OriginalDeclarations ports c}
  {src : OriginalSource L o ports}

/-- The literal original operation's recorded fibre, retaining its raw value
and source receipt. It requires no Domain, Execution or successful History.
-/
def NativeRecord (statuses : OriginalCompositeStatuses o c)
    {code : Code o} (formed : Formed o c code) (input : SourceFrame o.native) : Type :=
  Σ raw : Status o c statuses formed, recordedStatus o c statuses formed input raw

def NativeValue (statuses : OriginalCompositeStatuses o c)
    {code : Code o} (formed : Formed o c code) : Type :=
  Quotient (statusEq o c statuses formed)

def nativeReadout (statuses : OriginalCompositeStatuses o c)
    {code : Code o} (formed : Formed o c code) {input : SourceFrame o.native}
    (record : NativeRecord statuses formed input) : NativeValue statuses formed :=
  Quotient.mk (statusEq o c statuses formed) record.1

/-- The full canonical question remains the index of each dependent fibre.
No union over source points with equal native operands is taken.
-/
def SourceRecord (statuses : OriginalCompositeStatuses o c)
    (q : Question decls src) : Type :=
  NativeRecord statuses q.point.image
    (decls.input q.point.parameter.declaration q.point.parameter.input)

def SourceValue (statuses : OriginalCompositeStatuses o c)
    (q : Question decls src) : Type := NativeValue statuses q.point.image

def sourceReadout (statuses : OriginalCompositeStatuses o c)
    (q : Question decls src) (record : SourceRecord statuses q) : SourceValue statuses q :=
  nativeReadout statuses q.point.image record

def reported (statuses : OriginalCompositeStatuses o c)
    (q : Question decls src) (value : SourceValue statuses q) : Prop :=
  Nonempty (Σ record : SourceRecord statuses q, PLift (sourceReadout statuses q record = value))

/-- Atomic fibres are precisely the already received original observer's
StatusReceipt graph, not a new callback or a cause-of-failure classifier.
-/
def atomicToOriginal (statuses : OriginalCompositeStatuses o c)
    (a : Atom o) (input : SourceFrame o.native)
    (record : NativeRecord statuses (Formed.atom (c := c) a) input) :
    StatusReceipt (protocol o.observers) input a.1 a.2 := ⟨record.1, record.2⟩

def atomicFromOriginal (statuses : OriginalCompositeStatuses o c)
    (a : Atom o) (input : SourceFrame o.native)
    (record : StatusReceipt (protocol o.observers) input a.1 a.2) :
    NativeRecord statuses (Formed.atom (c := c) a) input := ⟨record.status, record.witness⟩

theorem atomic_receipt_roundtrip (statuses : OriginalCompositeStatuses o c)
    (a : Atom o) (input : SourceFrame o.native)
    (record : StatusReceipt (protocol o.observers) input a.1 a.2) :
    atomicToOriginal statuses a input (atomicFromOriginal statuses a input record) = record := rfl

theorem source_receipt_is_reported (statuses : OriginalCompositeStatuses o c)
    (q : Question decls src) (record : SourceRecord statuses q) :
    reported statuses q (sourceReadout statuses q record) := ⟨record, ⟨rfl⟩⟩

/-- Actual native710 receiving identity is DERIVED using its original status
quotient, in both directions and without a representative selector. graphs and
tests are the SAME already constructed711 inventory, not a parallel source.
-/
theorem original_native_status_readback (statuses : OriginalCompositeStatuses o c)
    (graphs : OriginalPrimitiveGraphs decls src) (tests : OriginalDomainTests decls src)
    (q : Question decls src) (raw : Status o c statuses q.point.image) :
    reported statuses q (Quotient.mk (statusEq o c statuses q.point.image) raw) ↔
      recordedStatusSupport (inventory decls src graphs tests) statuses q raw := by
  constructor
  · rintro ⟨record, same⟩
    exact ⟨record.1, record.2, ⟨Quotient.exact same.down⟩⟩
  · rintro ⟨value, record, same⟩
    exact ⟨⟨value, record⟩, ⟨Quotient.sound same.down⟩⟩

theorem empty_original_records_report_nothing (statuses : OriginalCompositeStatuses o c)
    (q : Question decls src) (empty : ¬ Nonempty (SourceRecord statuses q))
    (value : SourceValue statuses q) : ¬ reported statuses q value := by
  rintro ⟨record, _⟩
  exact empty ⟨record⟩

end AASC.SMOriginalNativeDiagnostic
