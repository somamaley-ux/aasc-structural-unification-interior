import SSMOriginalPreDispatch136Validation
import SSMOriginalWholeDiagramProducer
import SSMPhysicalOperativeRawFieldPrograms

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalSequencing137

open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMA4Origin AASC.SMA4Retention
open AASC.SMOriginalNativeSourceBinding AASC.SMWholeSourceReader AASC.SMOriginalProbeFactory
open AASC.SMOriginalContextAttachment AASC.SMOriginalNeutralRequest
open AASC.SMOriginalNeutralQueryInventory

variable {I : Type} {D : I} {y : OriginalYD I D} {k : OriginalParticleInputs y}
  {o : OriginalOwner (k := k)} {c : OriginalComposition o}

/-- Recover the actual tail formation and the original sequencing declaration at an
    operation position. An observation has no sequencing parent at its own position. -/
def Parent (c : OriginalComposition o) : RequestedOccurrence o → Type
  | .observation _ => PUnit
  | .operation op => Σ code : Code o, Σ _tail : Formed o c code, c.Declaration op code

def parentAt : {code : Code o} → (formed : Formed o c code) →
    (pos : Invocation o c formed) → Parent c (requestedAt formed pos) := by
  intro code formed
  induction formed with
  | atom _ => exact fun _ => PUnit.unit
  | output _ next tail decl ih =>
    intro pos
    change Unit ⊕ Invocation o c tail at pos
    cases pos with
    | inl u => cases u; exact ⟨next, tail, decl⟩
    | inr j => exact ih j

/-- The handoff uses this very declaration, input, domain and execution. Its
    destination is the start of the remaining original history. -/
def Continuation (c : OriginalComposition o) (final : SourceFrame o.native) :
    (req : RequestedOccurrence o) → Parent c req → InvocationData req → Type
  | .observation _, _, _ => PUnit
  | .operation _, ⟨_, tail, decl⟩, event =>
      Σ nextInput : SourceFrame o.native,
        c.handoff decl event.input event.domain event.execution nextInput ×
          History o c tail nextInput final

def continuationAt : {code : Code o} → (formed : Formed o c code) →
    {input final : SourceFrame o.native} → (history : History o c formed input final) →
    (pos : Invocation o c formed) → Continuation c final (requestedAt formed pos)
      (parentAt formed pos) (historyInvocation formed history pos) := by
  intro code formed
  induction formed with
  | atom _ =>
    intro _ _ _ _
    exact PUnit.unit
  | output _ _ tail _ ih =>
    intro _ _ h pos
    change Unit ⊕ Invocation o c tail at pos
    cases pos with
    | inl u => cases u; exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    | inr j => exact ih h.2.2.2.2 j

variable {L : PSM1Operand y} {ports : OriginalPorts o}
  {src : OriginalSource L o ports} {sector : src.Sector}

/-- Trace an actual target position back through the original 711 plug. -/
def declaredPosition {baseCode imageCode : Code o} {base : Formed o c baseCode}
    {marked : Marked ports base} {image : Formed o c imageCode}
    (plug : Plug src sector marked image) :
    Invocation o c image → Invocation o c base := by
  induction plug with
  | atomFixed _ => exact id
  | atomHole _ _ _ => exact id
  | outputFixed _ _ _ _ _ _ _ ih => exact Sum.map id ih
  | outputHole _ _ _ _ _ _ _ _ _ ih => exact Sum.map id ih

/-- Exact label/applied-port provenance for a position on the two sides of a plug. -/
def Origin (src : OriginalSource L o ports) (sector : src.Sector) :
    RequestedOccurrence o → RequestedOccurrence o → Type
  | .observation a, .observation b =>
      PLift (a = b) ⊕ (Σ port : ports.AtomPort a, Σ app : src.AtomApplication sector a port,
        PLift ((⟨a.1, a.2.1, (src.atomImage app).recipe⟩ : Atom o) = b))
  | .operation op, .operation target =>
      PLift (op = target) ⊕ (Σ port : ports.OperationPort op,
        Σ app : src.OperationApplication sector op port,
          PLift ((src.operationImage app).operation = target))
  | .observation _, .operation _ => Empty
  | .operation _, .observation _ => Empty

def originAt {baseCode imageCode : Code o} {base : Formed o c baseCode}
    {marked : Marked ports base} {image : Formed o c imageCode}
    (plug : Plug src sector marked image) (pos : Invocation o c image) :
    Origin src sector (requestedAt base (declaredPosition plug pos)) (requestedAt image pos) := by
  induction plug with
  | atomFixed a => exact .inl ⟨rfl⟩
  | atomHole a port app => exact .inr ⟨port, app, ⟨rfl⟩⟩
  | outputFixed _ _ _ _ _ _ _ ih =>
    cases pos with
    | inl u => cases u; exact .inl ⟨rfl⟩
    | inr j => exact ih j
  | outputHole _ port app _ _ _ _ _ _ ih =>
    cases pos with
    | inl u => cases u; exact .inr ⟨port, app, ⟨rfl⟩⟩
    | inr j => exact ih j

def operationParents {base : RequestedOccurrence o} {op : Operation o}
    (left : Parent c base) (right : Parent c (.operation op))
    (origin : Origin src sector base (.operation op)) :
    Σ baseOp : Operation o, PLift (base = .operation baseOp) ×
      Parent c (.operation baseOp) × Parent c (.operation op) ×
        Origin src sector (.operation baseOp) (.operation op) := by
  cases base with
  | observation _ => exact Empty.elim origin
  | operation baseOp => exact ⟨baseOp, ⟨rfl⟩, left, right, origin⟩

section OriginalInvocation

variable {d : OriginalPreparation y} {ops : AASC.SMCharacterOperation.OriginalOperations d.particles}
  (v : AASC.SMOriginalSourceInvocation073.Owner d ops)

def fixedBaseRequest (i : v.Invocation) : RequestedOccurrence v.backend :=
  requestedAt (v.declarations.formed i.point.parameter.declaration)
    (declaredPosition i.point.plug i.position)

/-- Invert an operation request at its actual 073 point. Both declaration
    receipts are recovered from the same plug. Changed positions retain the
    application in this point's sector with its exact original operation port. -/
def fixedOperationParents (i : v.Invocation) (target : Operation v.backend)
    (isOp : i.request = .operation target) :
    Σ sourceOp : Operation v.backend,
      PLift (fixedBaseRequest v i = .operation sourceOp) ×
        Parent v.composition (.operation sourceOp) × Parent v.composition (.operation target) ×
          Origin v.candidate i.point.sector (.operation sourceOp) (.operation target) := by
  have right : Parent v.composition i.request := parentAt i.point.image i.position
  have provenance : Origin v.candidate i.point.sector (fixedBaseRequest v i) i.request :=
    originAt i.point.plug i.position
  exact operationParents
    (parentAt (v.declarations.formed i.point.parameter.declaration)
      (declaredPosition i.point.plug i.position))
    (Eq.mp (congrArg (Parent v.composition) isOp) right)
    (Eq.mp (congrArg (Origin v.candidate i.point.sector (fixedBaseRequest v i)) isOp) provenance)

/-- The 073 owner stays fixed. If its very same image has a history, the
    continuation reads the handoff from that history under the same parent. -/
def fixedHandoffAt (i : v.Invocation) {input final : SourceFrame v.backend.native}
    (h : History v.backend v.composition i.point.image input final) :
    Continuation v.composition final i.request (parentAt i.point.image i.position)
      (historyInvocation i.point.image h i.position) :=
  continuationAt i.point.image h i.position

end OriginalInvocation

/-- Inverting an actual marked observation returns its original application and
    reconstructs the whole dependent image packet, including the plug itself. -/
def recoverAtomHole {a : Atom o} {port : ports.AtomPort a}
    {code : Code o} {image : Formed o c code}
    (plug : Plug src sector (.atomHole a port) image) :
    Σ app : src.AtomApplication sector a port,
      PLift ((⟨code, image, plug⟩ :
          Σ target : Code o, Σ formed : Formed o c target,
            Plug src sector (.atomHole a port) formed) =
        ⟨.atom ⟨a.1, a.2.1, (src.atomImage app).recipe⟩,
          .atom ⟨a.1, a.2.1, (src.atomImage app).recipe⟩,
            .atomHole a port app⟩) := by
  cases plug with
  | atomHole _ _ app => exact ⟨app, ⟨rfl⟩⟩

open AASC.SMSourceReaderCall104

variable {f : Formation y} {R : ResponseGraphs k}
  (p : Programme R f) (J : OriginalSourceRelations p)
  (comp : OriginalComposition (sourceOwner p J))
  {source : OriginalSource L (sourceOwner p J) (sourcePorts p J)}

/-- Specialize to the actual 104 root and all its 711 images under the fixed
    composition. There is one input application at the source's original
    observation port. No operation declaration is consumed by this branch. -/
def namedApplication (point : SourceInstance (originalDeclarations p J comp) source) :=
  recoverAtomHole point.plug

theorem named_application_recovers_whole_image
    (point : SourceInstance (originalDeclarations p J comp) source) :
    let d := point.parameter.declaration
    let a := sourceAtom p J d.2.2
    let app := (namedApplication p J comp point).1
    (⟨point.imageCode, point.image, point.plug⟩ :
      Σ code : Code (sourceOwner p J), Σ formed : Formed (sourceOwner p J) comp code,
        Plug source point.sector ((originalDeclarations p J comp).marked d) formed) =
        ⟨.atom ⟨a.1, a.2.1, (source.atomImage app).recipe⟩,
          .atom ⟨a.1, a.2.1, (source.atomImage app).recipe⟩,
          .atomHole a (show (sourcePorts p J).AtomPort a from ⟨d.2.2, ⟨rfl⟩⟩) app⟩ :=
  (namedApplication p J comp point).2.down

end AASC.SMOriginalSequencing137

namespace AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.OperationalSR
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingRawResponseGrammar
open AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

/-- Every original raw-field instruction emits at least one receiver instruction. -/
theorem empty_encoding_iff_empty (p : CoordinatePoint) (word : List (RawFieldOperation Ω n)) :
    entireFieldReceiverCode Ω n p word = [] ↔ word = [] := by
  cases word with
  | nil => simp [entireFieldReceiverCode]
  | cons op tail =>
    cases op <;> simp [entireFieldReceiverCode, fieldReceiverCode, forwardWord]

/-- Invert the original whole-program encoder at the marked comparison. A successful
endpoint is unnecessary for this statement about the actual pre-dispatch label. -/
theorem singleton_comparison_encoding_iff (p : CoordinatePoint) (word : List (RawFieldOperation Ω n)) :
    entireFieldReceiverCode Ω n p word = [.compare fieldEntryProbe (1/2)] ↔
      word = [.compare fieldEntryProbe (1/2)] := by
  cases word with
  | nil => simp [entireFieldReceiverCode]
  | cons op tail =>
    change fieldReceiverCode Ω n p op ++ entireFieldReceiverCode Ω n p tail =
      [.compare fieldEntryProbe (1/2)] ↔ op :: tail = [.compare fieldEntryProbe (1/2)]
    cases op <;> simp [fieldReceiverCode, forwardWord, empty_encoding_iff_empty]

/-- All eight original network operations leave the roster of exchange registrations
unchanged on their actual successful branch. -/
theorem network_step_keeps_exchange_schedule (op : NetworkOperation n)
    (x y : NetworkSource a s Ω n) (step : networkOperation a s Ω n op x = some y) :
    y.data.schedule = x.data.schedule := by
  have dataStep := network_operation_actual_data_square a s Ω n op x
  rw [step, Option.map_some] at dataStep
  have preserves (d e : NetworkData a s Ω n)
      (h : networkDataOperation a s Ω n op d = some e) : e.schedule = d.schedule := by
    cases op <;> simp only [networkDataOperation] at h
    all_goals
      first
      | cases h
        rfl
      | split_ifs at h
        all_goals cases h
        all_goals rfl
  exact preserves x.data y.data dataStep.symm

theorem base_step_keeps_exchange_schedule (op : SourceOperation Ω n)
    (x y : Base a s Ω n) (step : baseStep a s Ω n op x = some y) :
    y.old.data.schedule = x.old.data.schedule := by
  cases op with
  | old op =>
    cases h : networkOperation a s Ω n op x.old with
    | none => simp [baseStep, h] at step
    | some u =>
      simp only [baseStep, h, Option.map_some, Option.some.injEq] at step
      subst y
      exact network_step_keeps_exchange_schedule a s Ω n op x.old u h
  | native word =>
    simp only [baseStep] at step
    split_ifs at step
    all_goals cases step
    all_goals rfl
  | varyMetric K =>
    simp only [baseStep] at step
    split_ifs at step
    all_goals cases step
    all_goals rfl

theorem field_step_keeps_exchange_schedule (op : RawFieldOperation Ω n)
    (x y : RawFormedFieldSource a s Ω n I) (h : rawFieldExecute a s Ω n I op x = some y) :
    y.base.old.data.schedule = x.base.old.data.schedule := by
  have mapped (primitive : SourceOperation Ω n)
      (step : (baseStep a s Ω n primitive x.base).map (fun base => {x with base := base}) = some y) :
      y.base.old.data.schedule = x.base.old.data.schedule := by
    cases base : baseStep a s Ω n primitive x.base with
    | none => simp [base] at step
    | some b =>
      simp only [base, Option.map_some, Option.some.injEq] at step
      subst y
      exact base_step_keeps_exchange_schedule a s Ω n primitive x.base b base
  cases op with
  | legacy primitive => exact mapped primitive h
  | compare form threshold => exact mapped _ h
  | chargeNative form => exact mapped _ h
  | gauge g => cases h; rfl

theorem field_sequence_keeps_exchange_schedule (word : List (RawFieldOperation Ω n))
    (x y : RawFormedFieldSource a s Ω n I) (h : rawFieldRun a s Ω n I word x = some y) :
    y.base.old.data.schedule = x.base.old.data.schedule := by
  induction word generalizing x with
  | nil => cases h; rfl
  | cons op tail ih =>
    cases step : rawFieldExecute a s Ω n I op x with
    | none => simp [rawFieldRun, step] at h
    | some u =>
      change (rawFieldExecute a s Ω n I op x).bind (rawFieldRun a s Ω n I tail) = some y at h
      rw [step] at h
      exact (ih u h).trans (field_step_keeps_exchange_schedule a s Ω n I op x u step)

variable (z : GenerationPacket.EdgePhases I) (F : GenerationPacket.OriginalFamilyBasis I)
variable (μ : {r : ℝ // 0 < r}) (j : Fin (n+1)) (t : Set.Icc (0 : ℝ) 1)
variable (hp : markedPoint a s Ω n I z F μ j t ∈ Ω)

local notation "X" => atMarkedSite a s Ω n I z F μ j t hp

/-- After the marked comparison and any successful tail of original field instructions,
the actual operational-SR exchange roster is still empty. Its admission rule fails at
every index. This conclusion refers only to the original operational-SR relay. -/
theorem no_exchange_after_marked_comparison (tail : List (RawFieldOperation Ω n))
    (y : RawFormedFieldSource a s Ω n I)
    (success : rawFieldRun a s Ω n I (.compare fieldEntryProbe (1/2) :: tail) X = some y)
    (index : ℕ) (correction : ℝ) : ¬ requestDomain a s Ω n y.base.old.data index correction := by
  have emptySchedule : y.base.old.data.schedule = [] :=
    field_sequence_keeps_exchange_schedule a s Ω n I _ X y success
  rintro ⟨r, registered, _⟩
  rw [emptySchedule] at registered
  cases index <;> simp at registered

/-- Trying to perform the original relay certification after such a tail fails at its
head before any appended field instruction can execute. -/
theorem relay_certification_fails_after_marked_comparison
    (successfulTail tail : List (RawFieldOperation Ω n)) (y : RawFormedFieldSource a s Ω n I)
    (success : rawFieldRun a s Ω n I (.compare fieldEntryProbe (1/2) :: successfulTail) X = some y)
    (index : ℕ) (correction : ℝ) :
    rawFieldRun a s Ω n I (.legacy (.old (.certifyRadar index correction)) :: tail) y = none := by
  have denied := no_exchange_after_marked_comparison a s Ω n I z F μ j t hp successfulTail y success index correction
  simp [rawFieldRun, rawFieldExecute, baseStep, networkOperation, networkDataOperation, denied]

end AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137

namespace AASCKleinGordon.StructuralSM.PhysicalOperative.NativeHistory137

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136
open SSMOriginalReceivingRawResponseGrammar

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

/-- The original native-history dispatch can only append to the native component. -/
theorem legacy_native_success_keeps_upper_clock
    (word : List SSMOriginalSourceRawPreparation.Operation)
    (x y : RawFormedFieldSource a s Ω n I)
    (success : rawFieldExecute a s Ω n I (.legacy (.native word)) x = some y) :
    y.base.old.data.hi = x.base.old.data.hi := by
  simp only [rawFieldExecute, baseStep] at success
  split_ifs at success
  all_goals cases success
  all_goals rfl

variable (z : GenerationPacket.EdgePhases I) (F : GenerationPacket.OriginalFamilyBasis I)
variable (μ : {r : ℝ // 0 < r}) (j : Fin (n+1)) (t : Set.Icc (0 : ℝ) 1)
variable (hp : markedPoint a s Ω n I z F μ j t ∈ Ω)
local notation "X" => atMarkedSite a s Ω n I z F μ j t hp
local notation "Y" => extendedEndpoint a s Ω n I X

/-- Equality with the actual native append record forces the appended word to be
empty in the complete successful marked comparison. -/
theorem marked_comparison_native_append_must_be_empty
    (word : List SSMOriginalSourceRawPreparation.Operation)
    (y : RawFormedFieldSource a s Ω n I)
    (step : rawFieldExecute a s Ω n I (.compare fieldEntryProbe (1/2)) X = some y)
    (logged : y.base.native = SSMOriginalSourceRawPreparation.append (X).base.native word) :
    word = [] := by
  rw [marked_comparison_step a s Ω n I z F μ j t hp] at step
  have endEq : Y = y := Option.some.inj step
  subst y
  have program : (X).base.native.program = (X).base.native.program ++ word :=
    congrArg SSMOriginalSourceRawPreparation.History.program logged
  have lengths := congrArg List.length program
  cases word with
  | nil => rfl
  | cons op tail =>
    simp only [List.length_append, List.length_cons] at lengths
    omega

/-- No original native-history instruction, even the empty word at a licensed input,
has this full successful endpoint: the comparison actually extends the upper clock. -/
theorem marked_comparison_excludes_every_native_dispatch
    (word : List SSMOriginalSourceRawPreparation.Operation) :
    rawFieldExecute a s Ω n I (.compare fieldEntryProbe (1/2)) X ≠
      rawFieldExecute a s Ω n I (.legacy (.native word)) X := by
  intro same
  have native : rawFieldExecute a s Ω n I (.legacy (.native word)) X = some Y :=
    same.symm.trans (marked_comparison_step a s Ω n I z F μ j t hp)
  have clock := legacy_native_success_keeps_upper_clock a s Ω n I word X Y native
  change (X).base.old.data.hi + (1/2 : ℝ) = (X).base.old.data.hi at clock
  linarith

/-- In particular the other labelled physical field operation that charges the native
source cannot be the marked comparison's execution, for any original probe. -/
theorem marked_comparison_excludes_chargeNative (form : PhysicalFieldResponse →ₗ[ℂ] ℂ) :
    rawFieldExecute a s Ω n I (.compare fieldEntryProbe (1/2)) X ≠
      rawFieldExecute a s Ω n I (.chargeNative form) X :=
  marked_comparison_excludes_every_native_dispatch a s Ω n I z F μ j t hp
    [.scale (form (physicalResponse (formedConnectionJet (X).point (X).potential)))]

end AASCKleinGordon.StructuralSM.PhysicalOperative.NativeHistory137

namespace AASC.SMOriginalFixedOwnerNeutralLeg137

open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMLatticeSource AASC.SMLatticeResidual
open AASC.SMOriginalCodecComparison059 AASC.SMOriginalApplicationComparisonIncidence061
open AASC.SMOriginalQualifiedPhaseInterpreter072

variable {I : Type} {D : I} {y : OriginalYD I D}
  {d : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d.particles}
  (w : CurrentOwner d o)

local notation "B" => w.base.base

/-- On the fixed comparison owner, expose the complete application of an executed
    raw primitive. The older registered primitives are a different slot constructor. -/
def applicationOfSlot : (s : RepertoireSlot B) → (x : (repertoirePrimitive B s).Args) →
    (repertoirePrimitive B s).AD x → Option (RawApplication w.base.base.programme)
  | .old _, _, _ => none
  | .raw c, x, h => some (c.toApplication x h)

/-- Follow the actual 062 registered leg, using its own arguments and receipt. -/
def applicationAt (j : AASC.SMOriginalSharedMemberJoint062.Joint B)
    (l : AASC.SMOriginalSharedMemberJoint062.leg B j)
    (x : AASC.SMOriginalSharedMemberJoint062.sharedArgs B j)
    (h : AASC.SMOriginalSharedMemberJoint062.jointAD B j x) : Option (RawApplication w.base.base.programme) :=
  applicationOfSlot w (AASC.SMOriginalSharedMemberJoint062.legSlot B j l)
    (AASC.SMOriginalSharedMemberJoint062.legArgs B j l x)
    (AASC.SMOriginalSharedMemberJoint062.legReceipt B j l x h)

/-- Invert an actual execution on the unchanged owner. Retain the exact original
    joint, both argument lists, both raw domain/admission receipts and the full
    583 comparison. The sum records the side of the entire application. -/
def invertNeutralLeg (j : AASC.SMOriginalSharedMemberJoint062.Joint B)
    (l : AASC.SMOriginalSharedMemberJoint062.leg B j)
    (x : AASC.SMOriginalSharedMemberJoint062.sharedArgs B j)
    (h : AASC.SMOriginalSharedMemberJoint062.jointAD B j x)
    (a : RawApplication w.base.base.programme) (neutral : a.kind = .neutral)
    (hit : applicationAt w j l x h = some a) :
    Σ pair : PairSlots B, PLift (j = .old (.paired pair)) ×
      (Σ args : pair.Args, Σ admitted : pair.AD args,
        PLift ((pair.comparison args admitted).left = a) ⊕
        PLift ((pair.comparison args admitted).right = a)) := by
  cases j with
  | old previous =>
    cases previous with
    | old older =>
      change none = some a at hit
      cases hit
    | paired pair =>
      cases l with
      | left =>
        change some ((pair.comparison x h).left) = some a at hit
        exact ⟨pair, ⟨rfl⟩, x, h, Sum.inl ⟨Option.some.inj hit⟩⟩
      | right =>
        change some ((pair.comparison x h).right) = some a at hit
        exact ⟨pair, ⟨rfl⟩, x, h, Sum.inr ⟨Option.some.inj hit⟩⟩
  | shared slots =>
    cases l with
    | left =>
      change some ((slots.comparison x h).left) = some a at hit
      have hk : slots.leftKind = .neutral :=
        (congrArg (fun r : RawApplication w.base.base.programme => r.kind) (Option.some.inj hit)).trans neutral
      have impossible : Operand OperationKind.neutral :=
        Eq.mp (congrArg Operand hk) slots.leftPosition
      exact Empty.elim impossible
    | right =>
      change some ((slots.comparison x h).right) = some a at hit
      have hk : slots.rightKind = .neutral :=
        (congrArg (fun r : RawApplication w.base.base.programme => r.kind) (Option.some.inj hit)).trans neutral
      have impossible : Operand OperationKind.neutral :=
        Eq.mp (congrArg Operand hk) slots.rightPosition
      exact Empty.elim impossible

/-- The original 583 comparison realizes both complete applications in its
    registered paired joint. This direction uses the original comparison itself. -/
theorem originalPairReadback (c : FrameComparison B) :
    applicationAt w (.old (.paired (pairOfComparison c))) .left
      (argsOfComparison c) (receiptOfComparison c) = some c.left ∧
    applicationAt w (.old (.paired (pairOfComparison c))) .right
      (argsOfComparison c) (receiptOfComparison c) = some c.right := by
  change some (((pairOfComparison c).comparison (argsOfComparison c) (receiptOfComparison c)).left) =
    some c.left ∧
    some (((pairOfComparison c).comparison (argsOfComparison c) (receiptOfComparison c)).right) =
      some c.right
  exact ⟨congrArg (fun record : FrameComparison B => some record.left) (comparison_joint_roundtrip c),
    congrArg (fun record : FrameComparison B => some record.right) (comparison_joint_roundtrip c)⟩

theorem registeredNeutralIffOriginalSide (a : RawApplication w.base.base.programme) (neutral : a.kind = .neutral) :
    (∃ (j : AASC.SMOriginalSharedMemberJoint062.Joint B)
      (l : AASC.SMOriginalSharedMemberJoint062.leg B j)
      (x : AASC.SMOriginalSharedMemberJoint062.sharedArgs B j)
      (h : AASC.SMOriginalSharedMemberJoint062.jointAD B j x), applicationAt w j l x h = some a) ↔
    ∃ c : FrameComparison B, c.left = a ∨ c.right = a := by
  constructor
  · rintro ⟨j, l, x, h, hit⟩
    obtain ⟨pair, _, args, admitted, side⟩ := invertNeutralLeg w j l x h a neutral hit
    refine ⟨pair.comparison args admitted, ?_⟩
    cases side with
    | inl eq => exact Or.inl eq.down
    | inr eq => exact Or.inr eq.down
  · rintro ⟨c, side⟩
    rcases side with eq | eq
    · exact ⟨.old (.paired (pairOfComparison c)), .left, argsOfComparison c, receiptOfComparison c,
        (originalPairReadback w c).1.trans (congrArg some eq)⟩
    · exact ⟨.old (.paired (pairOfComparison c)), .right, argsOfComparison c, receiptOfComparison c,
        (originalPairReadback w c).2.trans (congrArg some eq)⟩

end AASC.SMOriginalFixedOwnerNeutralLeg137

#check AASC.SMOriginalSequencing137.Parent
#print axioms AASC.SMOriginalSequencing137.Parent
#check AASC.SMOriginalSequencing137.parentAt
#print axioms AASC.SMOriginalSequencing137.parentAt
#check AASC.SMOriginalSequencing137.Continuation
#print axioms AASC.SMOriginalSequencing137.Continuation
#check AASC.SMOriginalSequencing137.continuationAt
#print axioms AASC.SMOriginalSequencing137.continuationAt
#check AASC.SMOriginalSequencing137.declaredPosition
#print axioms AASC.SMOriginalSequencing137.declaredPosition
#check AASC.SMOriginalSequencing137.Origin
#print axioms AASC.SMOriginalSequencing137.Origin
#check AASC.SMOriginalSequencing137.originAt
#print axioms AASC.SMOriginalSequencing137.originAt
#check AASC.SMOriginalSequencing137.operationParents
#print axioms AASC.SMOriginalSequencing137.operationParents
#check AASC.SMOriginalSequencing137.fixedBaseRequest
#print axioms AASC.SMOriginalSequencing137.fixedBaseRequest
#check AASC.SMOriginalSequencing137.fixedOperationParents
#print axioms AASC.SMOriginalSequencing137.fixedOperationParents
#check AASC.SMOriginalSequencing137.fixedHandoffAt
#print axioms AASC.SMOriginalSequencing137.fixedHandoffAt
#check AASC.SMOriginalSequencing137.recoverAtomHole
#print axioms AASC.SMOriginalSequencing137.recoverAtomHole
#check AASC.SMOriginalSequencing137.namedApplication
#print axioms AASC.SMOriginalSequencing137.namedApplication
#check AASC.SMOriginalSequencing137.named_application_recovers_whole_image
#print axioms AASC.SMOriginalSequencing137.named_application_recovers_whole_image
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137.empty_encoding_iff_empty
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137.empty_encoding_iff_empty
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137.singleton_comparison_encoding_iff
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137.singleton_comparison_encoding_iff
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137.network_step_keeps_exchange_schedule
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137.network_step_keeps_exchange_schedule
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137.base_step_keeps_exchange_schedule
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137.base_step_keeps_exchange_schedule
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137.field_step_keeps_exchange_schedule
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137.field_step_keeps_exchange_schedule
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137.field_sequence_keeps_exchange_schedule
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137.field_sequence_keeps_exchange_schedule
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137.no_exchange_after_marked_comparison
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137.no_exchange_after_marked_comparison
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137.relay_certification_fails_after_marked_comparison
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137.relay_certification_fails_after_marked_comparison
#check AASCKleinGordon.StructuralSM.PhysicalOperative.NativeHistory137.legacy_native_success_keeps_upper_clock
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.NativeHistory137.legacy_native_success_keeps_upper_clock
#check AASCKleinGordon.StructuralSM.PhysicalOperative.NativeHistory137.marked_comparison_native_append_must_be_empty
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.NativeHistory137.marked_comparison_native_append_must_be_empty
#check AASCKleinGordon.StructuralSM.PhysicalOperative.NativeHistory137.marked_comparison_excludes_every_native_dispatch
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.NativeHistory137.marked_comparison_excludes_every_native_dispatch
#check AASCKleinGordon.StructuralSM.PhysicalOperative.NativeHistory137.marked_comparison_excludes_chargeNative
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.NativeHistory137.marked_comparison_excludes_chargeNative
#check AASC.SMOriginalFixedOwnerNeutralLeg137.applicationOfSlot
#print axioms AASC.SMOriginalFixedOwnerNeutralLeg137.applicationOfSlot
#check AASC.SMOriginalFixedOwnerNeutralLeg137.applicationAt
#print axioms AASC.SMOriginalFixedOwnerNeutralLeg137.applicationAt
#check AASC.SMOriginalFixedOwnerNeutralLeg137.invertNeutralLeg
#print axioms AASC.SMOriginalFixedOwnerNeutralLeg137.invertNeutralLeg
#check AASC.SMOriginalFixedOwnerNeutralLeg137.originalPairReadback
#print axioms AASC.SMOriginalFixedOwnerNeutralLeg137.originalPairReadback
#check AASC.SMOriginalFixedOwnerNeutralLeg137.registeredNeutralIffOriginalSide
#print axioms AASC.SMOriginalFixedOwnerNeutralLeg137.registeredNeutralIffOriginalSide
