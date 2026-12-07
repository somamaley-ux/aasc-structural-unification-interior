import SSMOriginalNativeDiagnostic

/-!
Original CSP-R section2.4 Eq8/Proposition2.4, with its actual PSM3 realization
premises. The programme and source output below are the COMPUTED617 protocol
restriction of the SAME original689 observer. Every source query retains its
literal711 declaration, input, sector, substitution and interface receipt.

The original relational alpha and its primitive witness-preserving input reader
remain original conditional data. This unit constructs the missing literal
programme/query/status-entry binding; it receives no matching equation between
an arbitrary programme and the native query. Atomic queries include original
whole-process sourceTest payloads. No successful History, represented target,
universal formation coverage or diagnostic classifier is required. Composite
queries and full lawful source-comparison coverage remain outside this unit.
-/
namespace AASC.SMOriginalAtomicRealization
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMWholeSourceReader AASC.SMOriginalNativeSourceBinding
  AASC.SMOriginalProbeFactory AASC.SMOriginalContextAttachment AASC.SMA4Retention
  AASC.SMOriginalNeutralRequest AASC.SMOriginalNeutralQueryInventory
  AASC.SMOriginalNativeDiagnostic AASC.SMOriginalAlgebraImage
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D} {k : OriginalParticleInputs y}
  {o : OriginalOwner (k := k)} {c : OriginalComposition o} {L : PSM1Operand y}
  {ports : OriginalPorts o} {decls : OriginalDeclarations ports c}
  {src : OriginalSource L o ports}

/-- The actual canonical711 atomic subfamily, with every original source field
retained. This constructor grants no domain, execution, standing or comparison.
-/
def atomicQuestion (sector : src.Sector) (parameter : Parameter decls)
    (a : Atom o)
    (plug : Plug src sector (decls.marked parameter.declaration) (Formed.atom (c := c) a))
    (interface : Interface)
    (receipt : InterfaceReceipt (parameterRequest decls parameter) interface) :
    Question decls src where
  point := ⟨sector,parameter,.atom a,.atom a,plug⟩
  interface := interface
  classReceipt := receipt

/-- SAME original protocol restricted to an actual supplied formation. -/
abbrev nativeProgramme (f : Formation y) :=
  programme (protocol o.observers) f

/-- The source reader is constructed from all original partial graphs. -/
abbrev nativeOutput (f : Formation y) :=
  output (protocol o.observers) f

variable (statuses : OriginalCompositeStatuses o c)
  (sector : src.Sector) (parameter : Parameter decls) (a : Atom o)
  (plug : Plug src sector (decls.marked parameter.declaration) (Formed.atom (c := c) a))
  (interface : Interface)
  (receipt : InterfaceReceipt (parameterRequest decls parameter) interface)
  {f : Formation y} (i : ParticleIndex k f) (e : NativeE o.native i)
  (atInput : decls.input parameter.declaration parameter.input = inputFrame o.native i e)

/-- Convert the literal714 source diagnostic receipt through its actual original
observer graph and617 receiving constructor. No parallel StatusEntry is supplied.
-/
def originalStatusEntry
    (record : SourceRecord statuses (atomicQuestion sector parameter a plug interface receipt)) :
    StatusEntry (nativeProgramme (o := o) f) i e a.1 a.2 :=
  fromStatus (protocol o.observers)
    (atInput ▸ atomicToOriginal statuses a _ record)

variable (A : LocalAlgRef (nativeProgramme (o := o) f) (nativeOutput (o := o) f))
  (algebra : A.Algebra) (v : A.V algebra (inputSite (nativeProgramme (o := o) f) i))
  (realization : A.alpha algebra (inputSite (nativeProgramme (o := o) f) i) e v)

/-- The actual PSM3 alpha-image of that SAME source status, retaining the original
input realization receipt and all native status data. It does not select alpha.
-/
def representedStatus
    (record : SourceRecord statuses (atomicQuestion sector parameter a plug interface receipt)) :
    StatusImage A algebra i e a.1 a.2 v :=
  realizeStatus A (originalStatusEntry statuses sector parameter a plug interface receipt i e atInput record)
    realization

theorem entry_keeps_original_status
    (record : SourceRecord statuses (atomicQuestion sector parameter a plug interface receipt)) :
    (originalStatusEntry statuses sector parameter a plug interface receipt i e atInput record).status =
      record.1 := by
  have unchanged : ∀ {left right : SourceFrame o.native}
      (same : left = right) (entry : StatusReceipt (protocol o.observers) left a.1 a.2),
      (same ▸ entry : StatusReceipt (protocol o.observers) right a.1 a.2).status = entry.status := by
    intro left right same entry
    cases same
    rfl
  exact unchanged atInput (atomicToOriginal statuses a _ record)

/-- Every original raw-status quotient is covered, including recorded diagnostics
without an active target history. No unavailable operation is declared failed.
-/
theorem atomic_reported_iff_literal_protocol_support
    (raw : Status o c statuses (Formed.atom (c := c) a)) :
    reported statuses (atomicQuestion sector parameter a plug interface receipt)
        (Quotient.mk (statusEq o c statuses (Formed.atom (c := c) a)) raw) ↔
      (AASC.SMWholeSourceReader.read (protocol o.observers)
        (decls.input parameter.declaration parameter.input) a.1 a.2).status raw := by
  constructor
  · rintro ⟨record,same⟩
    exact ⟨atomicToOriginal statuses a _ record,⟨Quotient.exact same.down⟩⟩
  · rintro ⟨record,same⟩
    exact ⟨atomicFromOriginal statuses a _ record,⟨Quotient.sound same.down⟩⟩

include e atInput realization

/-- Full diagnostic support of the independent PSM3 reader is derived from its
ORIGINAL primitive witness law on this computed programme/output. Programme,
query, raw value and input binding are not finished matching hypotheses.
-/
theorem independent_reader_status_iff_original_source
    (raw : Status o c statuses (Formed.atom (c := c) a)) :
    (nativeProgramme (o := o) f).supportsStatus a.1 a.2
        (A.inputRead algebra i v a.1 a.2) raw ↔
      reported statuses (atomicQuestion sector parameter a plug interface receipt)
        (Quotient.mk (statusEq o c statuses (Formed.atom (c := c) a)) raw) := by
  have native := atomic_reported_iff_literal_protocol_support
    statuses sector parameter a plug interface receipt raw
  rw [atInput] at native
  have faithful := A.inputPreserves algebra i e v realization a.1 a.2
  have stable := (nativeProgramme (o := o) f).statusSupportStable a.1 a.2 _ _ faithful raw
  exact stable.symm.trans native.symm

theorem actual_source_record_is_preserved_by_independent_reader
    (record : SourceRecord statuses (atomicQuestion sector parameter a plug interface receipt)) :
    (nativeProgramme (o := o) f).supportsStatus a.1 a.2
      (A.inputRead algebra i v a.1 a.2) record.1 := by
  apply (independent_reader_status_iff_original_source statuses sector parameter a plug interface receipt
    i e atInput A algebra v realization record.1).mpr
  exact source_receipt_is_reported statuses _ record

end AASC.SMOriginalAtomicRealization
