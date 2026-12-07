import SSMOriginalAtomicRealization

/-!
Original CSP-R section2.3 and Lemma3.3 family(v): receive the original
pre-result diagnostic APPLICATION and its extraction, not a finished native
comparison. The composite recorded graph below is constructed as that actual
application's witnessed image. Atomic records remain the literal689 records.

Original source authority, declarations and primitive comparison laws are
conditional source inputs. They do not assert physical realization, successful
History, full boundary transport or whole N2. No value is selected from a
relation and no chart or cause-of-failure classifier is supplied on unrecorded
values. The original arrow acts on actual applications; its attained quotient
action and the710 native diagnostic correspondence are derived below.
-/
namespace AASC.SMOriginalDiagnosticReception
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMWholeSourceReader AASC.SMOriginalNativeSourceBinding
  AASC.SMOriginalProbeFactory AASC.SMOriginalContextAttachment AASC.SMA4Retention
  AASC.SMOriginalNeutralRequest AASC.SMOriginalNeutralQueryInventory
  AASC.SMOriginalNativeDiagnostic
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D} {k : OriginalParticleInputs y}
  {o : OriginalOwner (k := k)} {c : OriginalComposition o} {L : PSM1Operand y}
  {ports : OriginalPorts o} {decls : OriginalDeclarations ports c}
  {src : OriginalSource L o ports}

/-- ORIGINAL source diagnostic primitive on a declared whole output context.
Application retains its actual authority/activity/failure data, independently
of a successful execution. Readout is its original extraction operation.
Its source meaning/authority is an explicit original input, not proved by this
record type. No native recorded graph or final matching equation is a field. -/
structure CompositeDiagnosticPrimitive where
  Value : (op : Operation o) → (next : Code o) → Formed o c next →
    c.Declaration op next → Type
  valueEq : (op : Operation o) → (next : Code o) → (tail : Formed o c next) →
    (declaration : c.Declaration op next) → Setoid (Value op next tail declaration)
  Application : (op : Operation o) → (next : Code o) → (tail : Formed o c next) →
    c.Declaration op next → SourceFrame o.native → Type
  readout : ∀ op next tail declaration input,
    Application op next tail declaration input → Value op next tail declaration

variable (M : CompositeDiagnosticPrimitive (o := o) (c := c))

/-- Construct the original690 receiving family from the source's actual
application graph. The image retains the application witness and readout
incidence; it is not an arbitrary recorded predicate with a matching axiom. -/
def compositeStatuses : OriginalCompositeStatuses o c where
  Status := M.Value
  statusEq := M.valueEq
  recorded := fun op next tail declaration input value =>
    Σ app : M.Application op next tail declaration input,
      PLift (M.readout op next tail declaration input app = value)

/-- The source application, before the native recorded-image construction. -/
def OriginalApplication {code : Code o} (formed : Formed o c code)
    (input : SourceFrame o.native) : Type :=
  match formed with
  | .atom a => StatusReceipt (protocol o.observers) input a.1 a.2
  | .output op next tail declaration => M.Application op next tail declaration input

def originalReadout {code : Code o} (formed : Formed o c code)
    {input : SourceFrame o.native} :
    OriginalApplication M formed input → Status o c (compositeStatuses M) formed :=
  match formed with
  | .atom _a => fun app => app.status
  | .output op next tail declaration => M.readout op next tail declaration input

def originalClass {code : Code o} (formed : Formed o c code)
    {input : SourceFrame o.native} (app : OriginalApplication M formed input) :
    NativeValue (compositeStatuses M) formed :=
  Quotient.mk (statusEq o c (compositeStatuses M) formed) (originalReadout M formed app)

/-- Exact graph-image reception, preserving every original application. This
inverts neither a physical action nor a realization relation. -/
def nativeRecordEquiv {code : Code o} (formed : Formed o c code)
    (input : SourceFrame o.native) :
    NativeRecord (compositeStatuses M) formed input ≃ OriginalApplication M formed input :=
  match formed with
  | .atom _a =>
      { toFun := fun record => ⟨record.1,record.2⟩
        invFun := fun app => ⟨app.status,app.witness⟩
        left_inv := by rintro ⟨value,record⟩; rfl
        right_inv := by rintro ⟨value,record⟩; rfl }
  | .output _op _next _tail _declaration =>
      { toFun := fun record => record.2.1
        invFun := fun app => ⟨M.readout _ _ _ _ input app,app,⟨rfl⟩⟩
        left_inv := by
          rintro ⟨value,app,⟨same⟩⟩
          cases same
          rfl
        right_inv := fun _app => rfl }

theorem received_readout_is_original {code : Code o} (formed : Formed o c code)
    (input : SourceFrame o.native) (app : OriginalApplication M formed input) :
    nativeReadout (compositeStatuses M) formed ((nativeRecordEquiv M formed input).symm app) =
      originalClass M formed app := by
  cases formed <;> rfl

theorem native_readout_is_original {code : Code o} (formed : Formed o c code)
    (input : SourceFrame o.native) (record : NativeRecord (compositeStatuses M) formed input) :
    nativeReadout (compositeStatuses M) formed record =
      originalClass M formed (nativeRecordEquiv M formed input record) := by
  simpa only [Equiv.symm_apply_apply] using received_readout_is_original M formed input
    (nativeRecordEquiv M formed input record)

/-- All original711 declaration, parameter, sector, Plug and interface data
remain the source index. No second candidate substitution or qualification
transfer is performed. -/
abbrev SourceApplication (q : Question decls src) :=
  OriginalApplication M q.point.image
    (decls.input q.point.parameter.declaration q.point.parameter.input)

def sourceClass (q : Question decls src) (app : SourceApplication M q) :
    SourceValue (compositeStatuses M) q := originalClass M q.point.image app

/-- Original source arrows and their primitive diagnostic action. These are
received BEFORE quotienting or native comparison, with their ORIGINAL source
authority. The laws concern original primitive readout classes. They assert
neither complete context-answer equality nor a native SourceRecord span.
Push/pull act only on actual recorded applications; unrecorded value sorts
need not carry a total comparison map. Raw receipts need not be bijective. -/
structure OriginalDiagnosticAction where
  Arrow : Question decls src → Question decls src → Type
  parameter : ∀ {left right}, Arrow left right →
    decls.Comparison left.point.parameter.declaration right.point.parameter.declaration
      left.point.parameter.input right.point.parameter.input
  sector : ∀ {left right}, Arrow left right →
    src.SectorComparison left.point.sector right.point.sector
  push : ∀ {left right}, Arrow left right → SourceApplication M left → SourceApplication M right
  pull : ∀ {left right}, Arrow left right → SourceApplication M right → SourceApplication M left
  pushRespect : ∀ {left right} (u : Arrow left right) {a b : SourceApplication M left},
    sourceClass M left a = sourceClass M left b →
      sourceClass M right (push u a) = sourceClass M right (push u b)
  pullRespect : ∀ {left right} (u : Arrow left right) {a b : SourceApplication M right},
    sourceClass M right a = sourceClass M right b →
      sourceClass M left (pull u a) = sourceClass M left (pull u b)
  leftInverse : ∀ {left right} (u : Arrow left right) (a : SourceApplication M left),
    sourceClass M left (pull u (push u a)) = sourceClass M left a
  rightInverse : ∀ {left right} (u : Arrow left right) (b : SourceApplication M right),
    sourceClass M right (push u (pull u b)) = sourceClass M right b

variable (F : OriginalDiagnosticAction M (decls := decls) (src := src))
  {left right : Question decls src} (u : F.Arrow left right)

/-- Compute the native record action from the original source application,
including the literal source readout incidence. No native action is an input. -/
def receiveSourceArrow (record : SourceRecord (compositeStatuses M) left) :
    SourceRecord (compositeStatuses M) right :=
  (nativeRecordEquiv M right.point.image _).symm
    (F.push u (nativeRecordEquiv M left.point.image _ record))

/-- The intrinsic span is derived on the attained image and saturated by the
ORIGINAL readout quotient. A representative selector is unnecessary. -/
def originalValueSpan
    (a : Status o c (compositeStatuses M) left.point.image)
    (b : Status o c (compositeStatuses M) right.point.image) : Type :=
  Σ app : SourceApplication M left,
    PLift (sourceClass M left app = Quotient.mk _ a) ×
      PLift (sourceClass M right (F.push u app) = Quotient.mk _ b)

/-- Derive the existing710 receiver from original primitive action maps and
readout laws. The laws below are proofs, not fields on the source module. -/
def diagnosticCorrespondence (graphs : OriginalPrimitiveGraphs decls src)
    (tests : OriginalDomainTests decls src) :
    RecordedStatusCorrespondence (inventory decls src graphs tests) (compositeStatuses M) left right where
  ValueSpan := originalValueSpan M F u
  leftRespect := by
    intro a a' b same span
    rcases span with ⟨app,⟨ha⟩,hb⟩
    exact ⟨app,⟨ha.trans (Quotient.sound same)⟩,hb⟩
  rightRespect := by
    intro a b b' same span
    rcases span with ⟨app,ha,⟨hb⟩⟩
    exact ⟨app,ha,⟨hb.trans (Quotient.sound same)⟩⟩
  leftUnique := by
    intro a b b' first second
    rcases first with ⟨app,⟨ha⟩,⟨hb⟩⟩
    rcases second with ⟨other,⟨ha'⟩,⟨hb'⟩⟩
    exact Quotient.exact (hb.symm.trans ((F.pushRespect u (ha.trans ha'.symm)).trans hb'))
  rightUnique := by
    intro a a' b first second
    rcases first with ⟨app,⟨ha⟩,⟨hb⟩⟩
    rcases second with ⟨other,⟨ha'⟩,⟨hb'⟩⟩
    have original := (F.leftInverse u app).symm.trans
      ((F.pullRespect u (hb.trans hb'.symm)).trans (F.leftInverse u other))
    exact Quotient.exact (ha.symm.trans (original.trans ha'))
  forth := by
    intro a record
    let native : SourceRecord (compositeStatuses M) left := ⟨a,record⟩
    let app := nativeRecordEquiv M left.point.image _ native
    let target := (nativeRecordEquiv M right.point.image _).symm (F.push u app)
    refine ⟨⟨target.1,target.2,app,?_,?_⟩⟩
    · exact ⟨(native_readout_is_original M left.point.image _ native).symm⟩
    · exact ⟨(received_readout_is_original M right.point.image _ (F.push u app)).symm⟩
  back := by
    intro b record
    let native : SourceRecord (compositeStatuses M) right := ⟨b,record⟩
    let app := nativeRecordEquiv M right.point.image _ native
    let origin := (nativeRecordEquiv M left.point.image _).symm (F.pull u app)
    refine ⟨⟨origin.1,origin.2,F.pull u app,?_,?_⟩⟩
    · exact ⟨(received_readout_is_original M left.point.image _ (F.pull u app)).symm⟩
    · exact ⟨(F.rightInverse u app).trans
        (native_readout_is_original M right.point.image _ native).symm⟩

theorem source_primitive_diagnostic_covariance
    (graphs : OriginalPrimitiveGraphs decls src) (tests : OriginalDomainTests decls src)
    {a : Status o c (compositeStatuses M) left.point.image}
    {b : Status o c (compositeStatuses M) right.point.image}
    (span : originalValueSpan M F u a b) :
    reported (compositeStatuses M) left (Quotient.mk _ a) ↔
      reported (compositeStatuses M) right (Quotient.mk _ b) := by
  rw [original_native_status_readback (compositeStatuses M) graphs tests left a,
    original_native_status_readback (compositeStatuses M) graphs tests right b]
  exact original_recorded_status_covariance _ _ (diagnosticCorrespondence M F u graphs tests) span

theorem received_original_application_is_reported
    (app : SourceApplication M left) :
    reported (compositeStatuses M) left (sourceClass M left app) := by
  let record := (nativeRecordEquiv M left.point.image _).symm app
  exact ⟨record,⟨received_readout_is_original M left.point.image _ app⟩⟩


/-- Reverse the original presentation arrow on recorded applications. This
does not reverse physical time or select an execution of a relation. -/
def receiveReverseSourceArrow (record : SourceRecord (compositeStatuses M) right) :
    SourceRecord (compositeStatuses M) left :=
  (nativeRecordEquiv M left.point.image _).symm
    (F.pull u (nativeRecordEquiv M right.point.image _ record))

/-- Exact primitive recorded-domain reflection, including empty fibres. An
unrecorded question is not assigned a cause of failure or a successful History. -/
theorem source_arrow_reflects_record_availability
    (actions : OriginalDiagnosticAction M (decls := decls) (src := src))
    (arrow : actions.Arrow left right) :
    Nonempty (SourceRecord (compositeStatuses M) left) ↔
      Nonempty (SourceRecord (compositeStatuses M) right) := by
  constructor
  · rintro ⟨record⟩
    exact ⟨receiveSourceArrow M actions arrow record⟩
  · rintro ⟨record⟩
    exact ⟨receiveReverseSourceArrow M actions arrow record⟩

/-- Native attained records are identified by the original intrinsic readout
class. The next theorem proves this is exactly the existing native readout
relation; no additional observational equality is imposed. -/
def nativeAttainedSetoid (q : Question decls src) :
    Setoid (SourceRecord (compositeStatuses M) q) where
  r := fun a b =>
    sourceClass M q (nativeRecordEquiv M q.point.image _ a) =
      sourceClass M q (nativeRecordEquiv M q.point.image _ b)
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩

theorem native_attained_relation_is_original_readout (q : Question decls src)
    (a b : SourceRecord (compositeStatuses M) q) :
    (nativeAttainedSetoid M q).r a b ↔
      sourceReadout (compositeStatuses M) q a = sourceReadout (compositeStatuses M) q b := by
  have leftRead := native_readout_is_original M q.point.image _ a
  have rightRead := native_readout_is_original M q.point.image _ b
  constructor
  · intro same
    exact leftRead.trans (same.trans rightRead.symm)
  · intro same
    exact leftRead.symm.trans (same.trans rightRead)

/-- Construct the original arrow's invertible action on attained NATIVE
diagnostic classes. Primitive readout laws prove well-definedness and both
inverse laws. No total chart on unrecorded raw values is introduced. -/
def nativeAttainedAction :
    Quotient (nativeAttainedSetoid M left) ≃ Quotient (nativeAttainedSetoid M right) where
  toFun := Quotient.map (receiveSourceArrow M F u) (by
    intro a b same
    change sourceClass M right
        (nativeRecordEquiv M right.point.image _ (receiveSourceArrow M F u a)) =
      sourceClass M right
        (nativeRecordEquiv M right.point.image _ (receiveSourceArrow M F u b))
    simp only [receiveSourceArrow,Equiv.apply_symm_apply]
    exact F.pushRespect u same)
  invFun := Quotient.map (receiveReverseSourceArrow M F u) (by
    intro a b same
    change sourceClass M left
        (nativeRecordEquiv M left.point.image _ (receiveReverseSourceArrow M F u a)) =
      sourceClass M left
        (nativeRecordEquiv M left.point.image _ (receiveReverseSourceArrow M F u b))
    simp only [receiveReverseSourceArrow,Equiv.apply_symm_apply]
    exact F.pullRespect u same)
  left_inv := by
    intro value
    refine Quotient.inductionOn value ?_
    intro record
    apply Quotient.sound
    change sourceClass M left (nativeRecordEquiv M left.point.image _
        (receiveReverseSourceArrow M F u (receiveSourceArrow M F u record))) =
      sourceClass M left (nativeRecordEquiv M left.point.image _ record)
    simp only [receiveSourceArrow,receiveReverseSourceArrow,Equiv.apply_symm_apply]
    exact F.leftInverse u _
  right_inv := by
    intro value
    refine Quotient.inductionOn value ?_
    intro record
    apply Quotient.sound
    change sourceClass M right (nativeRecordEquiv M right.point.image _
        (receiveSourceArrow M F u (receiveReverseSourceArrow M F u record))) =
      sourceClass M right (nativeRecordEquiv M right.point.image _ record)
    simp only [receiveSourceArrow,receiveReverseSourceArrow,Equiv.apply_symm_apply]
    exact F.rightInverse u _

end AASC.SMOriginalDiagnosticReception
