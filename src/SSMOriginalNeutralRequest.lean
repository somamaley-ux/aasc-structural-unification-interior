import SSMOriginalSectorRestriction
import SSMOriginalContextAttachment
import SSMResidualSourceAttachment

/-!
Original PSM2 source incidence reception, BEFORE sector standing or quotient.
PSM2 Defs4.1--4.4/Lem4.5/Prop4.6; preferred CSP-R §§2.1--2.4,
BCRS-III Def3.1. Actual original candidate/component and whole-process
extraction spans, original formation/relevance inventory and their physical
interpretation are RECEIVED original conditional data. No source existence,
Lie qualification, completeness, activity classifier or SecStand follows from
the record types. Native requests and reads below use the actual689/690 graphs.
Raw occurrences/extraction receipts are retained outside observational quotients.
No completed-context equality, standing/kernel/survivor certificate is an input.
UNCOMPILED SOURCE-REVIEW CANDIDATE: compositional transport is installed below.
-/
namespace AASC.SMOriginalNeutralRequest
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMWholeSourceReader AASC.SMOriginalNativeSourceBinding
open AASC.SMOriginalProbeFactory AASC.SMOriginalContextAttachment AASC.SMA4Retention
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y}

/-- The endpoints are the original native operands, not factor names. -/
abbrev GpdNative (L : PSM1Operand y) :=
  Σ U : y.roles.Domain, Σ V : y.roles.Domain,
    Σ a : L.Representative L.value U,
      Σ b : L.Representative L.value V, L.Arrow a b

abbrev NablaNative (y : OriginalYD I D) := Σ U : y.roles.Domain, TransportCall y U
abbrev OmegaNative (y : OriginalYD I D) := Σ U : y.roles.Domain, A3StandingResidue y U

/-- A literal original whole-process input. It contains no result. -/
structure WholeNative (o : OriginalOwner (k := k)) where
  address : Address k
  target : y.roles.Domain
  particle : k.ParticleClass target
  test : o.native.OriginalTest address.region address.particle address.context target particle

/-- Original PSM1 source projection, retained as a witnessed local span.
The literal branch is an actual role-map equality. The refinement branch keeps
both admitted source-native restrictions; its TARGET square is derived below.
-/
def nativeGpdArrow (L : PSM1Operand y) (a : GpdNative L) :
    A1SourceArrow y.a1 a.1 a.2.1
      (L.presentation _ a.2.2.1) (L.presentation _ a.2.2.2.1) :=
  L.sourceArrow a.2.2.2.2

inductive GpdFidelity (candidate ambient : PSM1Operand y)
    (raw : GpdNative candidate) (image : GpdNative ambient) : Type 1 where
  | literal (roleMap : HEq (nativeGpdArrow candidate raw) (nativeGpdArrow ambient image))
  | refinement
      (ops : AASC.SMOriginalContinuationSite.NativeOperations
        (AASC.SMOriginalContinuationSite.originalSiteInput y.a1))
      {U V : y.roles.Domain} (common : y.a1.Interface U V)
      (kappa : y.roles.continuation U V)
      (left : AASC.SMOriginalSectorRestriction.OriginalRestrictionUse candidate ops common kappa)
      (right : AASC.SMOriginalSectorRestriction.OriginalRestrictionUse ambient ops common kappa)
      (rawOperand : HEq (AASC.SMOriginalSectorRestriction.originalSourceArrow left)
        (nativeGpdArrow candidate raw))
      (imageOperand : HEq (AASC.SMOriginalSectorRestriction.originalSourceArrow right)
        (nativeGpdArrow ambient image))
      (sourceAlignment : A1Preserves (y.a1.values common)
        (AASC.SMOriginalSectorRestriction.sourceReadingAt left)
        (AASC.SMOriginalSectorRestriction.sourceReadingAt right))

theorem gpd_refinement_derives_target_square
    {candidate ambient : PSM1Operand y}
    (ops : AASC.SMOriginalContinuationSite.NativeOperations
      (AASC.SMOriginalContinuationSite.originalSiteInput y.a1))
    {U V : y.roles.Domain} {common : y.a1.Interface U V}
    {kappa : y.roles.continuation U V}
    (left : AASC.SMOriginalSectorRestriction.OriginalRestrictionUse candidate ops common kappa)
    (right : AASC.SMOriginalSectorRestriction.OriginalRestrictionUse ambient ops common kappa)
    (alignment : A1Preserves (y.a1.values common)
      (AASC.SMOriginalSectorRestriction.sourceReadingAt left)
      (AASC.SMOriginalSectorRestriction.sourceReadingAt right)) :
    A1Preserves (y.a1.values common)
      (AASC.SMOriginalSectorRestriction.targetReadingAt left)
      (AASC.SMOriginalSectorRestriction.targetReadingAt right) := by
  exact AASC.SMOriginalContinuationSite.original_invariants_are_transitive _ _ _ _
    (AASC.SMOriginalContinuationSite.original_invariants_are_transitive _ _ _ _
      (AASC.SMOriginalSectorRestriction.original_invariants_are_symmetric _
        (AASC.SMOriginalSectorRestriction.invoked_original_restriction_preserves left)) alignment)
    (AASC.SMOriginalSectorRestriction.invoked_original_restriction_preserves right)

/-- The ORIGINAL whole LieSpec datum is received with its actual operational
projection, not identified with opaque L.Whole by a name. Its native role
fidelity is in each actual Gpd extraction receipt. Nabla/Omega source fibres
are indexed by THIS retained whole value. Complete PSM1 qualification and
physical source meaning remain original conditional hypotheses.
-/
structure OriginalCandidate (L : PSM1Operand y) (o : OriginalOwner (k := k)) where
  LieSpec : Type
  wholeLieSpec : LieSpec
  operationalView : LieSpec → PSM1Operand y
  NablaUse : LieSpec → Type
  OmegaUse : LieSpec → Type
  WholeUse : Type
  gpdExtract : GpdNative (operationalView wholeLieSpec) → GpdNative L → Type
  gpdFidelity : ∀ raw image, gpdExtract raw image →
    GpdFidelity (operationalView wholeLieSpec) L raw image
  nablaExtract : NablaUse wholeLieSpec → NablaNative y → Type
  omegaExtract : OmegaUse wholeLieSpec → OmegaNative y → Type
  wholeExtract : WholeUse → WholeNative o → Type
  /-- These are only source-supplied assembly occurrences of THIS very same
  whole-process extraction. No universal formation-to-native-test lift. -/
  AssemblyOccurrence : (raw : WholeUse) → (native : WholeNative o) →
    wholeExtract raw native → Type
  assembly : (raw : WholeUse) → (native : WholeNative o) →
    (span : wholeExtract raw native) → AssemblyOccurrence raw native span → Formation y

variable {o : OriginalOwner (k := k)} {c : OriginalComposition o}

/-- Literal position BEFORE execution. It is not690's successful occurrence. -/
inductive RequestedOccurrence (o : OriginalOwner (k := k)) where
  | observation (atom : Atom o)
  | operation (operation : Operation o)

def requestedAt : {code : Code o} → (formed : Formed o c code) →
    Invocation o c formed → RequestedOccurrence o
  | _, .atom a, _ => .observation a
  | _, .output op _next _tail _decl, Sum.inl _ => .operation op
  | _, .output _op _next tail _decl, Sum.inr pos => requestedAt tail pos

def requestedAddress : RequestedOccurrence o → Address k
  | .observation a => a.2.2.address
  | .operation op => op.address

def requestedEffect : (pos : RequestedOccurrence o) → Effect (R := o.native) (requestedAddress pos)
  | .observation a => a.2.2.effect
  | .operation op => op.effect

def requestedDomain : (pos : RequestedOccurrence o) → SourceFrame o.native → Type
  | .observation a, input => Domain o.observers input a.1 a.2
  | .operation op, input => OperationDomain o op input

def requestedExecution : (pos : RequestedOccurrence o) → (input : SourceFrame o.native) →
    requestedDomain pos input → Type
  | .observation _a, _input, domain => Execution o.observers (requestOfDomain o.observers domain)
  | .operation _op, _input, domain => OperationExecution o domain

def requestedOutput : (pos : RequestedOccurrence o) → (input : SourceFrame o.native) →
    (domain : requestedDomain pos input) → requestedExecution pos input domain → SourceFrame o.native
  | .observation _a, _input, _domain, execution => stepOutput o execution
  | .operation _op, _input, _domain, execution => operationOutput o execution

/-- Raw graph fibre with all native authority/action/extraction/persistence
receipts. It is retained data, not an added observable of raw proof identity. -/
def requestedGraph (pos : RequestedOccurrence o) (input target : SourceFrame o.native) : Type :=
  Σ domain : requestedDomain pos input,
    Σ execution : requestedExecution pos input domain,
      PLift (requestedOutput pos input domain execution = target)

/-- This is source operation definedness, not an activity/success/failure classifier. -/
def requestedDomainSupport (pos : RequestedOccurrence o) (input : SourceFrame o.native) : Prop :=
  Nonempty (requestedDomain pos input)

/-- The whole experiment, actual declaration tree and selected input positions
are fixed BEFORE a candidate is supplied. Input is separate from intrinsic
parameters and fixed siblings in `formed`. Nothing here contains a History,
response, positive standing witness or factor count. -/
structure Request (o : OriginalOwner (k := k)) (c : OriginalComposition o) where
  code : Code o
  formed : Formed o c code
  input : SourceFrame o.native
  selected : Invocation o c formed → Prop

inductive Interface where
  | transition | transport | loop | boundary | quotient | field | particle

def interfaceClass : Interface → ProbeClass
  | .transition => .transition
  | .transport => .transport
  | .loop => .loop
  | .boundary => .boundary
  | .quotient => .quotient
  | .field => .carrier
  | .particle => .particle

def terminalAtom : {code : Code o} → Formed o c code → Atom o
  | _, .atom a => a
  | _, .output _op _next tail _decl => terminalAtom tail

/-- The original observer may classify a domain/graph/status question at a
PSM2 interface even if its native recipe uses the `other` whole-process form.
We do not discard such questions by filtering Recipe.kind. -/
def InterfaceReceipt (request : Request o c) (kind : Interface) : Prop :=
  o.observers.hasClass (terminalAtom request.formed).2.1 (interfaceClass kind)

/-- Source mechanism/readout constructor shapes, not sector names. -/
inductive Mechanism where
  | transition | transport | loop | whole

def mechanism {a : Address k} : Effect (R := o.native) a → Mechanism
  | .transition _ _ _ _ => .transition
  | .transport _ _ => .transport
  | .loop _ => .loop
  | .sourceTest _ _ => .whole

inductive ObservationOrder where
  | after | transition | transport | loop

def observationOrder {a : Address k} {effect : Effect (R := o.native) a} :
    ReadoutOrder effect → ObservationOrder
  | .after _ => .after
  | .transitionWitness _ _ _ _ => .transition
  | .transportWitness _ _ => .transport
  | .loopWitness _ => .loop

/-- Actual original component span at the literal requested native effect.
All equality fields compare PRE-EFFECT operands/parameters. No answer or
standing comparison is received. Whole-process incidence is indexed by the
literal R.OriginalTest; it does not invent a native whole-process payload.
-/
inductive ComponentIncidence {L : PSM1Operand y} (candidate : OriginalCandidate L o)
    (pos : RequestedOccurrence o) : Type where
  | transition (raw : GpdNative (candidate.operationalView candidate.wholeLieSpec)) {V : y.roles.Domain}
      (particle : k.ParticleClass V)
      (left : L.Representative L.value (requestedAddress pos).region)
      (right : L.Representative L.value V) (arrow : L.Arrow left right)
      (span : candidate.gpdExtract raw ⟨(requestedAddress pos).region,V,left,right,arrow⟩)
      (native : requestedEffect pos = .transition particle
        (L.presentation _ left) (L.presentation _ right) (L.sourceArrow arrow)) :
      ComponentIncidence candidate pos
  | transport (raw : candidate.NablaUse candidate.wholeLieSpec)
      (call : TransportCall y (requestedAddress pos).region)
      (particle : k.ParticleClass call.target)
      (span : candidate.nablaExtract raw ⟨_,call⟩)
      (native : requestedEffect pos = .transport call particle) : ComponentIncidence candidate pos
  | loop (raw : candidate.OmegaUse candidate.wholeLieSpec)
      (residue : A3StandingResidue y (requestedAddress pos).region)
      (span : candidate.omegaExtract raw ⟨_,residue⟩)
      (native : requestedEffect pos = .loop residue) : ComponentIncidence candidate pos
  | whole (raw : candidate.WholeUse) {V : y.roles.Domain}
      (particle : k.ParticleClass V)
      (test : o.native.OriginalTest (requestedAddress pos).region
        (requestedAddress pos).particle (requestedAddress pos).context V particle)
      (span : candidate.wholeExtract raw ⟨requestedAddress pos,V,particle,test⟩)
      (native : requestedEffect pos = .sourceTest particle test) : ComponentIncidence candidate pos

/-- Applying the candidate hole changes only indicated source parameters.
Both declarations are actual original source formation receipts. This is not
an observational equivalence and licenses no missing composite. -/
inductive ContextApplication : {leftCode rightCode : Code o} →
    Formed o c leftCode → Formed o c rightCode → Type where
  | atomFixed (a : Atom o) : ContextApplication (.atom a) (.atom a)
  | atomInput {r : LedgerRole} (observer : o.observers.Observer r)
      (left right : Recipe o.observers observer)
      (address : left.address = right.address)
      (kind : left.kind = right.kind)
      (operator : mechanism left.effect = mechanism right.effect)
      (order : observationOrder left.order = observationOrder right.order) :
      ContextApplication (.atom ⟨r,observer,left⟩) (.atom ⟨r,observer,right⟩)
  | outputFixed (op : Operation o) {leftCode rightCode : Code o}
      {left : Formed o c leftCode} {right : Formed o c rightCode}
      (leftDeclaration : c.Declaration op leftCode)
      (rightDeclaration : c.Declaration op rightCode)
      (tail : ContextApplication left right) :
      ContextApplication (.output op leftCode left leftDeclaration)
        (.output op rightCode right rightDeclaration)
  | outputInput (leftOp rightOp : Operation o)
      (address : leftOp.address = rightOp.address)
      (operator : mechanism leftOp.effect = mechanism rightOp.effect)
      {leftCode rightCode : Code o}
      {left : Formed o c leftCode} {right : Formed o c rightCode}
      (leftDeclaration : c.Declaration leftOp leftCode)
      (rightDeclaration : c.Declaration rightOp rightCode)
      (tail : ContextApplication left right) :
      ContextApplication (.output leftOp leftCode left leftDeclaration)
        (.output rightOp rightCode right rightDeclaration)

def sourceSelected {leftCode rightCode : Code o}
    {left : Formed o c leftCode} {right : Formed o c rightCode}
    (applied : ContextApplication left right) : Invocation o c left → Prop := by
  induction applied with
  | atomFixed => exact fun _ => False
  | atomInput => exact fun _ => True
  | outputFixed _op _leftDeclaration _rightDeclaration _tail ih =>
      exact Sum.elim (fun _ => False) ih
  | outputInput _leftOp _rightOp _address _operator _leftDeclaration _rightDeclaration _tail ih =>
      exact Sum.elim (fun _ => True) ih

def targetSelected {leftCode rightCode : Code o}
    {left : Formed o c leftCode} {right : Formed o c rightCode}
    (applied : ContextApplication left right) : Invocation o c right → Prop := by
  induction applied with
  | atomFixed => exact fun _ => False
  | atomInput => exact fun _ => True
  | outputFixed _op _leftDeclaration _rightDeclaration _tail ih =>
      exact Sum.elim (fun _ => False) ih
  | outputInput _leftOp _rightOp _address _operator _leftDeclaration _rightDeclaration _tail ih =>
      exact Sum.elim (fun _ => True) ih

def terminalKey {code : Code o} (formed : Formed o c code) :=
  Sigma.mk (terminalAtom formed).1 (terminalAtom formed).2.1

theorem context_application_keeps_original_observer
    {leftCode rightCode : Code o} {left : Formed o c leftCode} {right : Formed o c rightCode}
    (applied : ContextApplication left right) : terminalKey left = terminalKey right := by
  induction applied with
  | atomFixed => rfl
  | atomInput => rfl
  | outputFixed _ _ _ _ ih => exact ih
  | outputInput _ _ _ _ _ _ _ ih => exact ih

/-- The ORIGINAL neutral parameter family is received before candidate data.
Its whole intrinsic pointed context is retained. Original neutrality and full
source coverage remain source hypotheses, never conclusions of this type. -/
structure OriginalNeutralSource (o : OriginalOwner (k := k)) (c : OriginalComposition o) where
  Parameter : Type
  parameter : Parameter → Request o c
  FrameComparison : SourceFrame o.native → SourceFrame o.native → Type
  ParameterComparison : Parameter → Parameter → Type
  inputComparison : ∀ {a b}, ParameterComparison a b →
    FrameComparison (parameter a).input (parameter b).input

structure AppliedRequest (base : Request o c) where
  code : Code o
  formed : Formed o c code
  application : ContextApplication base.formed formed
  originalHoles : ∀ pos, sourceSelected application pos ↔ base.selected pos

def AppliedRequest.request {base : Request o c} (applied : AppliedRequest base) : Request o c :=
  ⟨applied.code,applied.formed,base.input,targetSelected applied.application⟩

/-- The input and position belong to this original declared domain question.
A reader does not obtain permission for arbitrary extra input questions. -/
structure DeclaredDomainQuestion (request : Request o c) where
  position : Invocation o c request.formed
  input : SourceFrame o.native

/-- Raw original candidate/question/extraction data, received under their
original hypotheses. Questions/relevance do not require an execution or a
successful extraction. Native request application is before effects.

RawStep/stepExtract receives the candidate's FULL original partial graph:
the actual prefix input/domain/execution, including source authority, action,
extraction and persistence. Descriptor membership alone is insufficient.
DomainQuestion likewise retains the original declared pointed input and its
partial extraction graph. No classifier, response callback, SecStand, kernel,
survivor certificate or whole-context equality field is supplied.

Physical meaning, original Lie qualification, source-extraction fidelity and
completeness of the original neutral/relevance/domain inventory are explicit
original source hypotheses; this receiving record certifies none of them.
-/
structure OriginalInventory (L : PSM1Operand y) (o : OriginalOwner (k := k))
    (c : OriginalComposition o) (neutral : OriginalNeutralSource o c) where
  Candidate : Type
  candidate : Candidate → OriginalCandidate L o
  CandidateComparison : Candidate → Candidate → Type
  Question : Type
  owner : Question → Candidate
  parameter : Question → neutral.Parameter
  application : (q : Question) → AppliedRequest (neutral.parameter (parameter q))
  interface : Question → Interface
  originalClass : (q : Question) → InterfaceReceipt (neutral.parameter (parameter q)) (interface q)
  RawStep : (q : Question) → Invocation o c (application q).formed → Type
  stepExtract : (q : Question) → (pos : Invocation o c (application q).formed) →
    RawStep q pos → (input : SourceFrame o.native) →
    (domain : requestedDomain (requestedAt (application q).formed pos) input) →
    requestedExecution (requestedAt (application q).formed pos) input domain → Type
  stepComponent : (q : Question) → (pos : Invocation o c (application q).formed) →
    (raw : RawStep q pos) → targetSelected (application q).application pos →
    ComponentIncidence (candidate (owner q)) (requestedAt (application q).formed pos)
  DomainQuestion : Type
  domainOwner : DomainQuestion → Question
  domainQuestion : (q : DomainQuestion) → DeclaredDomainQuestion (application (domainOwner q)).request
  DomainComparison : DomainQuestion → DomainQuestion → Type
  RawDomain : DomainQuestion → Type
  domainExtract : (q : DomainQuestion) → RawDomain q →
    requestedDomain (requestedAt (application (domainOwner q)).formed (domainQuestion q).position)
      (domainQuestion q).input → Type

variable {neutral : OriginalNeutralSource o c} {L : PSM1Operand y}
  (source : OriginalInventory L o c neutral) (statuses : OriginalCompositeStatuses o c)

def actualRequest (q : source.Question) : Request o c := (source.application q).request

theorem actual_request_keeps_intrinsic_input (q : source.Question) :
    (actualRequest source q).input = (neutral.parameter (source.parameter q)).input := rfl

/-- A family of source partial-step fibres at actual native operands.
It is instantiated by the source extraction spans below; it is not a new
physical operation or a globally selected graph representative. -/
def StepData {code : Code o} (formed : Formed o c code) :=
  (pos : Invocation o c formed) → (input : SourceFrame o.native) →
    (domain : requestedDomain (requestedAt formed pos) input) →
      requestedExecution (requestedAt formed pos) input domain → Type

def candidateSteps (q : source.Question) : StepData (actualRequest source q).formed :=
  fun pos input domain execution =>
    (selected : (actualRequest source q).selected pos) →
      Σ raw : source.RawStep q pos, source.stepExtract q pos raw input domain execution

def tailSteps {code : Code o} (op : Operation o) (tail : Formed o c code)
    (declaration : c.Declaration op code)
    (steps : StepData (.output op code tail declaration)) : StepData tail :=
  fun pos input domain execution => steps (Sum.inr pos) input domain execution

/-- Original partial source histories, recursively formed from actual native
steps plus their candidate extraction fibres at each actual PREFIX input.
Unselected background steps keep their original entire graph and handoff.
All extraction and execution receipts remain Type-valued outside quotients.
-/
def SourceHistory : {code : Code o} → (formed : Formed o c code) →
    StepData formed → SourceFrame o.native → SourceFrame o.native → Type
  | _, .atom a, steps, input, final =>
      Σ domain : Domain o.observers input a.1 a.2,
        Σ execution : Execution o.observers (requestOfDomain o.observers domain),
          steps () input domain execution × PLift (stepOutput o execution = final)
  | _, .output op _next tail declaration, steps, input, final =>
      Σ domain : OperationDomain o op input,
        Σ execution : OperationExecution o domain,
          steps (Sum.inl ()) input domain execution ×
          Σ nextInput : SourceFrame o.native,
            c.handoff declaration input domain execution nextInput ×
              SourceHistory tail (tailSteps op tail declaration steps) nextInput final

/-- Computed receiving, never a supplied source-to-finished-response equation. -/
def receiveHistory : {code : Code o} → (formed : Formed o c code) →
    (steps : StepData formed) → {input final : SourceFrame o.native} →
    SourceHistory formed steps input final → History o c formed input final
  | _, .atom _a, _steps, _input, _final, history =>
      ⟨history.1,history.2.1,history.2.2.2⟩
  | _, .output op _next tail declaration, steps, _input, _final, history =>
      ⟨history.1,history.2.1,history.2.2.2.1,history.2.2.2.2.1,
        receiveHistory tail (tailSteps op tail declaration steps) history.2.2.2.2.2⟩

/-- Full invocation data obtained from a GIVEN native history. This does not
choose an output on a partial relation or treat history existence as activity. -/
structure InvocationData (pos : RequestedOccurrence o) where
  input : SourceFrame o.native
  domain : requestedDomain pos input
  execution : requestedExecution pos input domain

def historyInvocation : {code : Code o} → (formed : Formed o c code) →
    {input final : SourceFrame o.native} → History o c formed input final →
    (pos : Invocation o c formed) → InvocationData (requestedAt formed pos)
  | _, .atom _a, input, _final, history, _ => ⟨input,history.1,history.2.1⟩
  | _, .output _op _next _tail _declaration, input, _final, history, Sum.inl _ =>
      ⟨input,history.1,history.2.1⟩
  | _, .output _op _next tail _declaration, _input, _final, history, Sum.inr pos =>
      historyInvocation tail history.2.2.2.2 pos

def AllStepReceipts {code : Code o} (formed : Formed o c code) (steps : StepData formed)
    {input final : SourceFrame o.native} (history : History o c formed input final) : Type :=
  (pos : Invocation o c formed) →
    steps pos (historyInvocation formed history pos).input
      (historyInvocation formed history pos).domain (historyInvocation formed history pos).execution

/-- Reconstruct the original partial source history from the EXACT given
native history and all its source extraction receipts. No receipt bijection
between different lawful representatives is postulated. -/
def sourceHistoryFromNative : {code : Code o} → (formed : Formed o c code) →
    (steps : StepData formed) → {input final : SourceFrame o.native} →
    (history : History o c formed input final) → AllStepReceipts formed steps history →
    SourceHistory formed steps input final
  | _, .atom _a, _steps, _input, _final, history, receipts =>
      ⟨history.1,history.2.1,receipts (),history.2.2⟩
  | _, .output op _next tail declaration, steps, _input, _final, history, receipts =>
      ⟨history.1,history.2.1,receipts (Sum.inl ()),history.2.2.1,history.2.2.2.1,
        sourceHistoryFromNative tail (tailSteps op tail declaration steps)
          history.2.2.2.2 (fun pos => receipts (Sum.inr pos))⟩

def sourceStepReceipts : {code : Code o} → (formed : Formed o c code) →
    (steps : StepData formed) → {input final : SourceFrame o.native} →
    (history : SourceHistory formed steps input final) →
    AllStepReceipts formed steps (receiveHistory formed steps history)
  | _, .atom _a, _steps, _input, _final, history, _ => history.2.2.1
  | _, .output _op _next _tail _decl, _steps, _input, _final, history, Sum.inl _ => history.2.2.1
  | _, .output op _next tail declaration, steps, _input, _final, history, Sum.inr pos =>
      sourceStepReceipts tail (tailSteps op tail declaration steps) history.2.2.2.2.2 pos

theorem native_history_readback {code : Code o} (formed : Formed o c code)
    (steps : StepData formed) {input final : SourceFrame o.native}
    (history : History o c formed input final) (receipts : AllStepReceipts formed steps history) :
    receiveHistory formed steps (sourceHistoryFromNative formed steps history receipts) = history := by
  induction formed generalizing input final with
  | atom a => rcases history with ⟨domain,execution,same⟩; rfl
  | output op next tail declaration ih =>
      rcases history with ⟨domain,execution,nextInput,handoff,rest⟩
      dsimp [receiveHistory, sourceHistoryFromNative]
      rw [ih]

def RestrictedHistory (q : source.Question) (final : SourceFrame o.native) : Type :=
  SourceHistory (actualRequest source q).formed (candidateSteps source q)
    (actualRequest source q).input final

def restrictedBoundary (q : source.Question) (answer : Answer o c (actualRequest source q).formed) : Prop :=
  Nonempty (Σ final : SourceFrame o.native, Σ history : RestrictedHistory source q final,
    PLift (historyAnswer o c (actualRequest source q).formed
      (receiveHistory _ _ history) = answer))

/-- The original recorded status remains askable without a candidate history,
step extraction success or active-domain witness. No classifier is invented. -/
def recordedStatusSupport (q : source.Question)
    (status : Status o c statuses (actualRequest source q).formed) : Prop :=
  (read o c statuses (actualRequest source q).formed (actualRequest source q).input).status status

/-- Candidate domain support at the input of the ORIGINAL declared question.
The total space retains raw original domain and native extraction witnesses.
-/
def NativeDomain (q : source.DomainQuestion) : Type :=
  Σ raw : source.RawDomain q,
    Σ native : requestedDomain
      (requestedAt (source.application (source.domainOwner q)).formed (source.domainQuestion q).position)
      (source.domainQuestion q).input,
      source.domainExtract q raw native

def domainSupport (q : source.DomainQuestion) : Prop := Nonempty (NativeDomain source q)

theorem restricted_boundary_exact (q : source.Question)
    (answer : Answer o c (actualRequest source q).formed) :
    restrictedBoundary source q answer ↔
      ∃ final, ∃ history : History o c (actualRequest source q).formed (actualRequest source q).input final,
        Nonempty (AllStepReceipts (actualRequest source q).formed (candidateSteps source q) history) ∧
          historyAnswer o c (actualRequest source q).formed history = answer := by
  constructor
  · rintro ⟨final,history,same⟩
    exact ⟨final,receiveHistory _ _ history,⟨sourceStepReceipts _ _ history⟩,same.down⟩
  · rintro ⟨final,history,⟨receipts⟩,same⟩
    refine ⟨final,sourceHistoryFromNative _ _ history receipts,?_⟩
    exact ⟨by rw [native_history_readback]; exact same⟩

theorem original_recorded_status_needs_no_source_history (q : source.Question)
    (status : Status o c statuses (actualRequest source q).formed)
    (record : recordedStatus o c statuses (actualRequest source q).formed
      (actualRequest source q).input status) : recordedStatusSupport source statuses q status :=
  recorded_status_needs_no_history o c statuses _ _ status record

theorem original_domain_receipt_is_received (q : source.DomainQuestion)
    (raw : source.RawDomain q)
    (native : requestedDomain
      (requestedAt (source.application (source.domainOwner q)).formed (source.domainQuestion q).position)
      (source.domainQuestion q).input)
    (span : source.domainExtract q raw native) : domainSupport source q := ⟨⟨raw,native,span⟩⟩

/-- Source extraction at a particular actual prefix, computed from a GIVEN
source history. Neither a native state nor an extraction receipt is selected
from a quotient or an existential source image. -/
def selectedStepAt (q : source.Question) {final : SourceFrame o.native}
    (history : RestrictedHistory source q final)
    (pos : Invocation o c (actualRequest source q).formed)
    (selected : (actualRequest source q).selected pos) :=
  sourceStepReceipts _ _ history pos selected

def selectedComponentAt (q : source.Question) {final : SourceFrame o.native}
    (history : RestrictedHistory source q final)
    (pos : Invocation o c (actualRequest source q).formed)
    (selected : (actualRequest source q).selected pos) :
    ComponentIncidence (source.candidate (source.owner q))
      (requestedAt (actualRequest source q).formed pos) :=
  source.stepComponent q pos (selectedStepAt source q history pos selected).1 selected

section PrimitiveTransport

/- P is the original pre-effect source-frame comparison graph, not a kernel
defined from response equality. All laws below are original LOCAL primitive
comparison antecedents at actual matched operands. They assert no source
occupancy and do not invert a physical operation. -/
variable (P : SourceFrame o.native → SourceFrame o.native → Type)

def SourceAtomUse (a : Atom o) (steps : StepData (Formed.atom (c := c) a))
    (input : SourceFrame o.native) : Type :=
  Σ domain : Domain o.observers input a.1 a.2,
    Σ execution : Execution o.observers (requestOfDomain o.observers domain),
      steps () input domain execution

def OperationStepData (op : Operation o) :=
  (input : SourceFrame o.native) → (domain : OperationDomain o op input) →
    OperationExecution o domain → Type

def headSteps {code : Code o} (op : Operation o) (tail : Formed o c code)
    (declaration : c.Declaration op code)
    (steps : StepData (.output op code tail declaration)) : OperationStepData op :=
  fun input domain execution => steps (Sum.inl ()) input domain execution

def SourceOperationUse (op : Operation o) (steps : OperationStepData op)
    (input : SourceFrame o.native) : Type :=
  Σ domain : OperationDomain o op input,
    Σ execution : OperationExecution o domain, steps input domain execution

/-- The original local readout/extraction correspondence. Its witness spans
match actual native domain/execution AND candidate-step receipts. Output
comparison is the original atomic boundary quotient; it is not equality of
completed context profiles. No raw-receipt bijection or total action is used.
-/
structure AtomicCorrespondence {r : LedgerRole} (observer : o.observers.Observer r)
    (left right : Recipe o.observers observer)
    (leftSteps : StepData (Formed.atom (c := c) ⟨r,observer,left⟩))
    (rightSteps : StepData (Formed.atom (c := c) ⟨r,observer,right⟩)) where
  Match : {inputLeft inputRight : SourceFrame o.native} → P inputLeft inputRight →
    SourceAtomUse ⟨r,observer,left⟩ leftSteps inputLeft →
    SourceAtomUse ⟨r,observer,right⟩ rightSteps inputRight → Type
  forth : ∀ {inputLeft inputRight} (input : P inputLeft inputRight)
    (use : SourceAtomUse ⟨r,observer,left⟩ leftSteps inputLeft),
    Nonempty (Σ other : SourceAtomUse ⟨r,observer,right⟩ rightSteps inputRight,
      Match input use other)
  back : ∀ {inputLeft inputRight} (input : P inputLeft inputRight)
    (use : SourceAtomUse ⟨r,observer,right⟩ rightSteps inputRight),
    Nonempty (Σ other : SourceAtomUse ⟨r,observer,left⟩ leftSteps inputLeft,
      Match input other use)
  extraction : ∀ {inputLeft inputRight} {input : P inputLeft inputRight}
    {leftUse : SourceAtomUse ⟨r,observer,left⟩ leftSteps inputLeft}
    {rightUse : SourceAtomUse ⟨r,observer,right⟩ rightSteps inputRight},
    Match input leftUse rightUse →
      (o.observers.boundaryEq observer).r leftUse.2.1.boundary rightUse.2.1.boundary

/-- Original partial OPERATION graph correspondence. Both physical
executions keep their original direction. Forth/back compare presentations,
not inverse physical evolution. Output P preserves the original graph leg.
-/
structure OperationCorrespondence (left right : Operation o)
    (leftSteps : OperationStepData left) (rightSteps : OperationStepData right) where
  Match : {inputLeft inputRight : SourceFrame o.native} → P inputLeft inputRight →
    SourceOperationUse left leftSteps inputLeft →
    SourceOperationUse right rightSteps inputRight → Type
  forth : ∀ {inputLeft inputRight} (input : P inputLeft inputRight)
    (use : SourceOperationUse left leftSteps inputLeft),
    Nonempty (Σ other : SourceOperationUse right rightSteps inputRight, Match input use other)
  back : ∀ {inputLeft inputRight} (input : P inputLeft inputRight)
    (use : SourceOperationUse right rightSteps inputRight),
    Nonempty (Σ other : SourceOperationUse left leftSteps inputLeft, Match input other use)
  output : ∀ {inputLeft inputRight} {input : P inputLeft inputRight}
    {leftUse : SourceOperationUse left leftSteps inputLeft}
    {rightUse : SourceOperationUse right rightSteps inputRight},
    Match input leftUse rightUse →
      P (operationOutput o leftUse.2.1) (operationOutput o rightUse.2.1)

/-- Source-owned compatibility of actual declaration/handoff incidences.
It is indexed by the matched primitive applications, not merely endpoints
with equal labels. It gives no new composite from formal syntax alone. -/
structure HandoffCorrespondence {leftOp rightOp : Operation o}
    {leftSteps : OperationStepData leftOp} {rightSteps : OperationStepData rightOp}
    (operations : OperationCorrespondence P leftOp rightOp leftSteps rightSteps)
    {leftCode rightCode : Code o}
    (leftDeclaration : c.Declaration leftOp leftCode)
    (rightDeclaration : c.Declaration rightOp rightCode) where
  forth : ∀ {inputLeft inputRight} (input : P inputLeft inputRight)
    {leftUse : SourceOperationUse leftOp leftSteps inputLeft}
    {rightUse : SourceOperationUse rightOp rightSteps inputRight}
    (_matched : operations.Match input leftUse rightUse)
    (nextLeft : SourceFrame o.native),
    c.handoff leftDeclaration inputLeft leftUse.1 leftUse.2.1 nextLeft →
    Nonempty (Σ nextRight : SourceFrame o.native,
      c.handoff rightDeclaration inputRight rightUse.1 rightUse.2.1 nextRight × P nextLeft nextRight)
  back : ∀ {inputLeft inputRight} (input : P inputLeft inputRight)
    {leftUse : SourceOperationUse leftOp leftSteps inputLeft}
    {rightUse : SourceOperationUse rightOp rightSteps inputRight}
    (_matched : operations.Match input leftUse rightUse)
    (nextRight : SourceFrame o.native),
    c.handoff rightDeclaration inputRight rightUse.1 rightUse.2.1 nextRight →
    Nonempty (Σ nextLeft : SourceFrame o.native,
      c.handoff leftDeclaration inputLeft leftUse.1 leftUse.2.1 nextLeft × P nextLeft nextRight)

/-- Lawful same-experiment comparison is SEPARATE from hole application.
Only original primitive comparison/handoff receipts form this tree. There is
no constructor from ContextApplication, mechanism/order equality or equal
observed outputs. This native grammar does not claim all original comparison
coverage or all raw re-presentations; that source coverage remains explicit.
-/
inductive ContextTransport : {leftCode rightCode : Code o} →
    (left : Formed o c leftCode) → StepData left →
    (right : Formed o c rightCode) → StepData right → Type 1 where
  | atom {r : LedgerRole} (observer : o.observers.Observer r)
      (left right : Recipe o.observers observer)
      (leftSteps : StepData (Formed.atom (c := c) ⟨r,observer,left⟩))
      (rightSteps : StepData (Formed.atom (c := c) ⟨r,observer,right⟩))
      (primitive : AtomicCorrespondence P observer left right leftSteps rightSteps) :
      ContextTransport (.atom ⟨r,observer,left⟩) leftSteps
        (.atom ⟨r,observer,right⟩) rightSteps
  | output {leftOp rightOp : Operation o} {leftCode rightCode : Code o}
      {left : Formed o c leftCode} {right : Formed o c rightCode}
      {leftDeclaration : c.Declaration leftOp leftCode}
      {rightDeclaration : c.Declaration rightOp rightCode}
      (leftSteps : StepData (.output leftOp leftCode left leftDeclaration))
      (rightSteps : StepData (.output rightOp rightCode right rightDeclaration))
      (operations : OperationCorrespondence P leftOp rightOp
        (headSteps leftOp left leftDeclaration leftSteps)
        (headSteps rightOp right rightDeclaration rightSteps))
      (handoff : HandoffCorrespondence P operations leftDeclaration rightDeclaration)
      (tail : ContextTransport left (tailSteps leftOp left leftDeclaration leftSteps)
        right (tailSteps rightOp right rightDeclaration rightSteps)) :
      ContextTransport (.output leftOp leftCode left leftDeclaration) leftSteps
        (.output rightOp rightCode right rightDeclaration) rightSteps

/-- The intrinsic observer quotient is the same along this original
comparison tree. Its type equality is proved, not received. Only the cast
between those equal types is computational; induction over the Type1
comparison certificate stays in the erased proof, avoiding an unsupported
runtime recursor. No physical value or raw history is selected. -/
def contextAnswerEquiv {leftCode rightCode : Code o}
    {left : Formed o c leftCode} {leftSteps : StepData left}
    {right : Formed o c rightCode} {rightSteps : StepData right}
    (transport : ContextTransport P left leftSteps right rightSteps) :
    Answer o c left ≃ Answer o c right :=
  Equiv.cast (by
    induction transport with
    | atom _observer _left _right _leftSteps _rightSteps _primitive => rfl
    | output _leftSteps _rightSteps _operations _handoff _tail ih => exact ih)

def sourceAnswer {code : Code o} (formed : Formed o c code) (steps : StepData formed)
    {input final : SourceFrame o.native} (history : SourceHistory formed steps input final) :
    Answer o c formed := historyAnswer o c formed (receiveHistory formed steps history)

/-- Compositional covariance is DERIVED from original local primitive graphs
and handoff laws. It keeps every candidate step fibre. It asserts no inverse
to a raw construction history and chooses no global representative. -/
theorem context_transport_forth {leftCode rightCode : Code o}
    {left : Formed o c leftCode} {leftSteps : StepData left}
    {right : Formed o c rightCode} {rightSteps : StepData right}
    (transport : ContextTransport P left leftSteps right rightSteps)
    {inputLeft inputRight : SourceFrame o.native} (input : P inputLeft inputRight)
    {finalLeft : SourceFrame o.native} (history : SourceHistory left leftSteps inputLeft finalLeft) :
    Nonempty (Σ finalRight : SourceFrame o.native,
      Σ other : SourceHistory right rightSteps inputRight finalRight,
        PLift (contextAnswerEquiv P transport (sourceAnswer left leftSteps history) =
          sourceAnswer right rightSteps other)) := by
  induction transport generalizing inputLeft inputRight finalLeft with
  | atom observer left right leftSteps rightSteps primitive =>
      rcases history with ⟨domain,execution,step,⟨rfl⟩⟩
      obtain ⟨⟨other,matched⟩⟩ := primitive.forth input ⟨domain,execution,step⟩
      refine ⟨⟨stepOutput o other.2.1,⟨other.1,other.2.1,other.2.2,⟨rfl⟩⟩,?_⟩⟩
      exact ⟨Quotient.sound (primitive.extraction matched)⟩
  | output leftSteps rightSteps operations handoff tail ih =>
      rcases history with ⟨domain,execution,step,nextLeft,continued,rest⟩
      obtain ⟨⟨other,matched⟩⟩ := operations.forth input ⟨domain,execution,step⟩
      obtain ⟨⟨nextRight,continuedRight,nextInput⟩⟩ := handoff.forth input matched nextLeft continued
      obtain ⟨⟨finalRight,restRight,same⟩⟩ := ih nextInput rest
      exact ⟨⟨finalRight,
        ⟨other.1,other.2.1,other.2.2,nextRight,continuedRight,restRight⟩,same⟩⟩

theorem context_transport_back {leftCode rightCode : Code o}
    {left : Formed o c leftCode} {leftSteps : StepData left}
    {right : Formed o c rightCode} {rightSteps : StepData right}
    (transport : ContextTransport P left leftSteps right rightSteps)
    {inputLeft inputRight : SourceFrame o.native} (input : P inputLeft inputRight)
    {finalRight : SourceFrame o.native} (history : SourceHistory right rightSteps inputRight finalRight) :
    Nonempty (Σ finalLeft : SourceFrame o.native,
      Σ other : SourceHistory left leftSteps inputLeft finalLeft,
        PLift (contextAnswerEquiv P transport (sourceAnswer left leftSteps other) =
          sourceAnswer right rightSteps history)) := by
  induction transport generalizing inputLeft inputRight finalRight with
  | atom observer left right leftSteps rightSteps primitive =>
      rcases history with ⟨domain,execution,step,⟨rfl⟩⟩
      obtain ⟨⟨other,matched⟩⟩ := primitive.back input ⟨domain,execution,step⟩
      refine ⟨⟨stepOutput o other.2.1,⟨other.1,other.2.1,other.2.2,⟨rfl⟩⟩,?_⟩⟩
      exact ⟨Quotient.sound (primitive.extraction matched)⟩
  | output leftSteps rightSteps operations handoff tail ih =>
      rcases history with ⟨domain,execution,step,nextRight,continued,rest⟩
      obtain ⟨⟨other,matched⟩⟩ := operations.back input ⟨domain,execution,step⟩
      obtain ⟨⟨nextLeft,continuedLeft,nextInput⟩⟩ := handoff.back input matched nextRight continued
      obtain ⟨⟨finalLeft,restLeft,same⟩⟩ := ih nextInput rest
      exact ⟨⟨finalLeft,
        ⟨other.1,other.2.1,other.2.2,nextLeft,continuedLeft,restLeft⟩,same⟩⟩

def supportedBoundary {code : Code o} (formed : Formed o c code) (steps : StepData formed)
    (input : SourceFrame o.native) (answer : Answer o c formed) : Prop :=
  Nonempty (Σ final : SourceFrame o.native, Σ history : SourceHistory formed steps input final,
    PLift (sourceAnswer formed steps history = answer))

theorem context_boundary_covariance {leftCode rightCode : Code o}
    {left : Formed o c leftCode} {leftSteps : StepData left}
    {right : Formed o c rightCode} {rightSteps : StepData right}
    (transport : ContextTransport P left leftSteps right rightSteps)
    {inputLeft inputRight : SourceFrame o.native} (input : P inputLeft inputRight)
    (answer : Answer o c left) :
    supportedBoundary left leftSteps inputLeft answer ↔
      supportedBoundary right rightSteps inputRight (contextAnswerEquiv P transport answer) := by
  constructor
  · rintro ⟨final,history,same⟩
    obtain ⟨⟨finalRight,other,compared⟩⟩ := context_transport_forth P transport input history
    exact ⟨finalRight,other,⟨compared.down.symm.trans
      (congrArg (contextAnswerEquiv P transport) same.down)⟩⟩
  · rintro ⟨final,history,same⟩
    obtain ⟨⟨finalLeft,other,compared⟩⟩ := context_transport_back P transport input history
    exact ⟨finalLeft,other,⟨(contextAnswerEquiv P transport).injective (compared.down.trans same.down)⟩⟩

end PrimitiveTransport

/-- Original LOCAL domain-graph correspondence at the two actual declared
source questions. It preserves/reflexes availability independently of a
successful execution; it supplies no cause-of-failure classification. -/
structure DomainCorrespondence (left right : source.DomainQuestion) where
  original : source.DomainComparison left right
  Span : NativeDomain source left → NativeDomain source right → Type
  forth : ∀ use : NativeDomain source left,
    Nonempty (Σ other : NativeDomain source right, Span use other)
  back : ∀ use : NativeDomain source right,
    Nonempty (Σ other : NativeDomain source left, Span other use)

theorem original_domain_covariance {left right : source.DomainQuestion}
    (comparison : DomainCorrespondence source left right) :
    domainSupport source left ↔ domainSupport source right := by
  constructor
  · rintro ⟨use⟩
    obtain ⟨⟨other,_span⟩⟩ := comparison.forth use
    exact ⟨other⟩
  · rintro ⟨use⟩
    obtain ⟨⟨other,_span⟩⟩ := comparison.back use
    exact ⟨other⟩

abbrev RawRecordedStatus (q : source.Question) :=
  Status o c statuses (actualRequest source q).formed

def originalStatusEq (q : source.Question) : Setoid (RawRecordedStatus source statuses q) :=
  statusEq o c statuses (actualRequest source q).formed

abbrev StatusRecord (q : source.Question) (status : RawRecordedStatus source statuses q) :=
  recordedStatus o c statuses (actualRequest source q).formed (actualRequest source q).input status

/-- The original diagnostic-value correspondence, not a universal classifier.
Source values retain their own quotients. Spans need only cover RECORDED
values; no global chart on unobserved statuses or raw-receipt bijection is
required. Unlicensed, failed, inactive and negative values are never inferred
from History existence or silently identified with a zero.

These are local laws of the original supplied diagnostic operation on its full
input record. They are not equality of every completed context response.
-/
structure RecordedStatusCorrespondence (left right : source.Question) where
  ValueSpan : RawRecordedStatus source statuses left → RawRecordedStatus source statuses right → Type
  leftRespect : ∀ {a a' b}, (originalStatusEq source statuses left).r a a' →
    ValueSpan a b → ValueSpan a' b
  rightRespect : ∀ {a b b'}, (originalStatusEq source statuses right).r b b' →
    ValueSpan a b → ValueSpan a b'
  leftUnique : ∀ {a b b'}, ValueSpan a b → ValueSpan a b' →
    (originalStatusEq source statuses right).r b b'
  rightUnique : ∀ {a a' b}, ValueSpan a b → ValueSpan a' b →
    (originalStatusEq source statuses left).r a a'
  forth : ∀ a, StatusRecord source statuses left a →
    Nonempty (Σ b : RawRecordedStatus source statuses right,
      StatusRecord source statuses right b × ValueSpan a b)
  back : ∀ b, StatusRecord source statuses right b →
    Nonempty (Σ a : RawRecordedStatus source statuses left,
      StatusRecord source statuses left a × ValueSpan a b)

theorem original_recorded_status_covariance {left right : source.Question}
    (comparison : RecordedStatusCorrespondence source statuses left right)
    {a : RawRecordedStatus source statuses left} {b : RawRecordedStatus source statuses right}
    (span : comparison.ValueSpan a b) :
    recordedStatusSupport source statuses left a ↔ recordedStatusSupport source statuses right b := by
  constructor
  · rintro ⟨raw,record,⟨same⟩⟩
    obtain ⟨⟨other,otherRecord,otherSpan⟩⟩ := comparison.forth raw record
    have thisSpan := comparison.leftRespect ((originalStatusEq source statuses left).symm same) span
    exact ⟨other,otherRecord,⟨comparison.leftUnique otherSpan thisSpan⟩⟩
  · rintro ⟨raw,record,⟨same⟩⟩
    obtain ⟨⟨other,otherRecord,otherSpan⟩⟩ := comparison.back raw record
    have thisSpan := comparison.rightRespect ((originalStatusEq source statuses right).symm same) span
    exact ⟨other,otherRecord,⟨comparison.rightUnique otherSpan thisSpan⟩⟩

/-- Original same-experiment/candidate comparison plus its primitive local
laws. Original parameter/candidate comparison data predate response/kernel
formation. No constructor is supplied from hole application or equal outputs.
Coverage of every original comparison is not proved by this receiving record.
-/
structure OriginalQuestionComparison (left right : source.Question) where
  candidate : source.CandidateComparison (source.owner left) (source.owner right)
  parameter : neutral.ParameterComparison (source.parameter left) (source.parameter right)
  context : ContextTransport neutral.FrameComparison
    (actualRequest source left).formed (candidateSteps source left)
    (actualRequest source right).formed (candidateSteps source right)
  diagnostic : RecordedStatusCorrespondence source statuses left right

def questionInputComparison {left right : source.Question}
    (comparison : OriginalQuestionComparison source statuses left right) :
    neutral.FrameComparison (actualRequest source left).input (actualRequest source right).input :=
  neutral.inputComparison comparison.parameter

theorem original_question_boundary_covariance {left right : source.Question}
    (comparison : OriginalQuestionComparison source statuses left right)
    (answer : Answer o c (actualRequest source left).formed) :
    restrictedBoundary source left answer ↔
      restrictedBoundary source right
        (contextAnswerEquiv neutral.FrameComparison comparison.context answer) :=
  context_boundary_covariance neutral.FrameComparison comparison.context
    (questionInputComparison source statuses comparison) answer

/-- Explicit reuse of the existing689 original native comparison theorem on
the actual terminal occurrences of the received histories. This compares its
COMPLETE AMBIENT witness profiles; it does not identify individual nondeterministic
raw outcomes or replace the proper candidate-graph covariance proved above.
-/
theorem actual_terminal_native_profiles_compare
    (operations : AASC.SMOriginalContinuationSite.NativeOperations
      (AASC.SMOriginalContinuationSite.originalSiteInput y.a1))
    (law : OriginalAdmissible o.observers operations)
    {left right : source.Question} {finalLeft finalRight : SourceFrame o.native}
    (leftHistory : RestrictedHistory source left finalLeft)
    (rightHistory : RestrictedHistory source right finalRight)
    {kind : AASC.SMA4Retention.ComparisonKind}
    (matched : Matching o.observers operations kind
      (AASC.SMOriginalContextAttachment.nativeRequest o
        (terminalOccurrence o c (actualRequest source left).formed
          (receiveHistory _ _ leftHistory)))
      (AASC.SMOriginalContextAttachment.nativeRequest o
        (terminalOccurrence o c (actualRequest source right).formed
          (receiveHistory _ _ rightHistory)))) :
    witnessAgreement o.observers operations matched
      (AASC.SMOriginalContextAttachment.nativeObservation o
        (terminalOccurrence o c (actualRequest source left).formed
          (receiveHistory _ _ leftHistory))).boundary
      (AASC.SMOriginalContextAttachment.nativeObservation o
        (terminalOccurrence o c (actualRequest source right).formed
          (receiveHistory _ _ rightHistory))).boundary :=
  original_laws_compare_actual_programmes o.observers operations law matched
    (AASC.SMOriginalContextAttachment.nativeObservation o
      (terminalOccurrence o c (actualRequest source left).formed (receiveHistory _ _ leftHistory)))
    (AASC.SMOriginalContextAttachment.nativeObservation o
      (terminalOccurrence o c (actualRequest source right).formed (receiveHistory _ _ rightHistory)))

/-- The assembly belongs to this exact original whole-process extraction
occurrence. We use628's attained map and the SAME supplied assemble function.
No arbitrary formation is turned into a native SourceTest or response. -/
def receivedAssembly {ambient : PSM1Operand y} (candidate : OriginalCandidate ambient o)
    (raw : candidate.WholeUse) (native : WholeNative o)
    (span : candidate.wholeExtract raw native)
    (occurrence : candidate.AssemblyOccurrence raw native span)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target) :=
  AASC.SMResidualSourceAttachment.assembledLedger y assemble
    (candidate.assembly raw native span occurrence)

theorem received_assembly_is_same_original {ambient : PSM1Operand y}
    (candidate : OriginalCandidate ambient o) (raw : candidate.WholeUse) (native : WholeNative o)
    (span : candidate.wholeExtract raw native)
    (occurrence : candidate.AssemblyOccurrence raw native span)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target) :
    (receivedAssembly candidate raw native span occurrence assemble).val =
      assemble (candidate.assembly raw native span occurrence).1
        (candidate.assembly raw native span occurrence).2 := rfl

end AASC.SMOriginalNeutralRequest

