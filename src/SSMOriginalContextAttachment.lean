import SSMOriginalProbeFactory
import SSMOriginalA5SR4Receiving

/-! UNCOMPILED original CSP-R section2.3 context attachment. Raw original
source ownership, composition declarations/handoff graphs and recorded statuses
are conditional inputs, not physical-source production. The generated context,
its witnessed history, reader and invocation interpreter are constructed below.
No formal expression licenses an operation, chooses a relational output, creates
a composed native Call, or supplies a finished comparison/Metricity conclusion.
-/
namespace AASC.SMOriginalContextAttachment
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMWholeSourceReader AASC.SMOriginalAlgebraImage
open AASC.SMOriginalProbeFactory
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y}

/-- The original operation slice BEFORE any chosen observer readout. Raw
domain, authority and recorded-status primitives are original source inputs.
They are not inferred from a successful test and have no output selector. -/
structure OriginalOperations (R : ResponseGraphs k) where
  Use : (address : Address k) → Effect (R := R) address → Type
  domain : (address : Address k) → (effect : Effect (R := R) address) →
    Use address effect → R.E address.region address.particle → Type
  authority : (address : Address k) → (effect : Effect (R := R) address) →
    (use : Use address effect) → (value : R.E address.region address.particle) →
    domain address effect use value → Type
  Status : (address : Address k) → (effect : Effect (R := R) address) → Use address effect → Type
  statusEq : (address : Address k) → (effect : Effect (R := R) address) →
    (use : Use address effect) → Setoid (Status address effect use)
  recorded : (address : Address k) → (effect : Effect (R := R) address) →
    (use : Use address effect) → SourceFrame R → Status address effect use → Type

/-- One original A4 source entry. Raw physical meaning/existence is an original
conditional input; the record name proves neither. Operations and observations
are projections of the SAME native graph, not separately matched sources. -/
structure OriginalOwner where
  native : ResponseGraphs k
  operations : OriginalOperations native
  observers : OriginalObservers (R := native)

variable (o : OriginalOwner (k := k))

abbrev Atom := Sigma (AD o.observers)

/-- Original pre-result operation, separate from a terminal observer programme. -/
structure Operation where
  address : Address k
  effect : Effect (R := o.native) address
  use : o.operations.Use address effect

structure OperationDomain (op : Operation o) (input : SourceFrame o.native) where
  value : o.native.E op.address.region op.address.particle
  original : o.operations.domain op.address op.effect op.use value
  incidence : op.address.frame value = input

structure OperationExecution {op : Operation o} {input : SourceFrame o.native}
    (domain : OperationDomain o op input) where
  authority : o.operations.authority op.address op.effect op.use domain.value domain.original
  result : ClassifiedResult o.native op.effect.target op.effect.particle
  action : actionGraph o.native op.effect.call domain.value result.response
  persistence : o.observers.persistence (op.address.frame domain.value)
    ⟨op.effect.target,op.effect.particle,result.context,result.response⟩ ⟨op.effect.call,action⟩

def operationOutput {op : Operation o} {input : SourceFrame o.native}
    {domain : OperationDomain o op input} (execution : OperationExecution o domain) :
    SourceFrame o.native :=
  ⟨op.effect.target,op.effect.particle,execution.result.context,execution.result.response⟩

def operationStatusSupport (op : Operation o) (input : SourceFrame o.native)
    (status : o.operations.Status op.address op.effect op.use) : Prop :=
  Nonempty (Sigma fun raw : o.operations.Status op.address op.effect op.use =>
    o.operations.recorded op.address op.effect op.use input raw ×
      PLift ((o.operations.statusEq op.address op.effect op.use).r raw status))

/-- Raw constructor syntax of CSP-R: original test/whole-process atom, or an
original operation followed by an output context. Raw syntax is NOT admission.
Original R.OriginalTest whole-process payloads remain literal in an atom. -/
inductive Code where
  | atom (a : Atom o)
  | output (operation : Operation o) (next : Code)

/-- Original source-owned composition data at fixed X_D. Declaration is the
original pre-result exposure/declaration relation on literal programmes.
Handoff is the original partial composition/restriction graph: it is indexed by
that declaration, the ACTUAL first domain/execution, and the original next-input frame.
The first native interface, authority, classified result and persistence
are present in those operands. This graph is an original conditional primitive;
it is not inferred from a name, endpoint equality, or 689.Use alone. -/
structure OriginalComposition where
  Declaration : Operation o → Code o → Type
  handoff : {op : Operation o} → {next : Code o} → Declaration op next →
    (input : SourceFrame o.native) → (domain : OperationDomain o op input) →
    OperationExecution o domain → SourceFrame o.native → Type

variable (c : OriginalComposition o)

/-- Formation is before execution. An output context requires its ORIGINAL
declaration; an empty/missing execution never removes its status question. -/
inductive Formed : Code o → Type where
  | atom (a : Atom o) : Formed (.atom a)
  | output (a : Operation o) (next : Code o) (tail : Formed next)
      (declaration : c.Declaration a next) : Formed (.output a next)

abbrev Context := Sigma (Formed o c)

/-- Composite recorded status is indexed by the ENTIRE pre-result programme,
including the tail's declaration tree and this original declaration receipt.
It is independent of active domains and histories. No status classifier is
manufactured. Atomic status below is the literal original689 status. -/
structure OriginalCompositeStatuses where
  Status : (op : Operation o) → (next : Code o) → Formed o c next → c.Declaration op next → Type
  statusEq : (op : Operation o) → (next : Code o) → (tail : Formed o c next) →
    (decl : c.Declaration op next) → Setoid (Status op next tail decl)
  recorded : (op : Operation o) → (next : Code o) → (tail : Formed o c next) →
    (decl : c.Declaration op next) → SourceFrame o.native → Status op next tail decl → Type

variable (statuses : OriginalCompositeStatuses o c)

def stepOutput {input : SourceFrame o.native} {a : Atom o}
    {domain : Domain o.observers input a.1 a.2}
    (execution : Execution o.observers (requestOfDomain o.observers domain)) :
    SourceFrame o.native := Recipe.output o.observers a.2.2 execution.result

/-- Actual relational history. All native and handoff receipts remain Type
valued. A continuation starts at the actual next-input frame of its original handoff.
No history is identified with a new native Call or R.ActTest. -/
def History (o : OriginalOwner (k := k)) (c : OriginalComposition o)
    {code : Code o} (formed : Formed o c code)
    (input final : SourceFrame o.native) : Type :=
  match formed with
  | .atom a =>
      Sigma fun domain : Domain o.observers input a.1 a.2 =>
      Sigma fun execution : Execution o.observers (requestOfDomain o.observers domain) =>
        PLift (stepOutput o execution = final)
  | .output op _next tail declaration =>
      Sigma fun domain : OperationDomain o op input =>
      Sigma fun execution : OperationExecution o domain =>
      Sigma fun nextInput : SourceFrame o.native =>
        c.handoff declaration input domain execution nextInput ×
          History o c tail nextInput final

/-- The requested FINAL output test, in its original quotient. The original operation, domain, action and persistence
receipts remain in History; no intermediate readout is required or promoted. -/
def Answer (o : OriginalOwner (k := k)) (c : OriginalComposition o)
    {code : Code o} (formed : Formed o c code) : Type :=
  match formed with
  | .atom a => Quotient (o.observers.boundaryEq a.2.1)
  | .output _op _next tail _decl => Answer o c tail

/-- Eliminate the freely indexed formation BEFORE consuming its dependent
history. This is the same original graph interpretation as source004. -/
def historyAnswer (o : OriginalOwner (k := k)) (c : OriginalComposition o)
    {code : Code o} (formed : Formed o c code) {input final : SourceFrame o.native} :
    History o c formed input final → Answer o c formed :=
  match formed with
  | .atom a => fun history =>
      Quotient.mk (o.observers.boundaryEq a.2.1) history.2.1.boundary
  | .output _op _next tail _decl => fun history =>
      historyAnswer o c tail history.2.2.2.2

def Status : {code : Code o} → Formed o c code → Type
  | _, .atom a => o.observers.Status a.2.1 a.2.2.kind a.2.2.address
      a.2.2.effect a.2.2.order a.2.2.use
  | _, .output a next tail decl => statuses.Status a next tail decl

def statusEq : {code : Code o} → (formed : Formed o c code) → Setoid (Status o c statuses formed)
  | _, .atom a => o.observers.statusEq a.2.1 a.2.2.kind a.2.2.address
      a.2.2.effect a.2.2.order a.2.2.use
  | _, .output a next tail decl => statuses.statusEq a next tail decl

def recordedStatus : {code : Code o} → (formed : Formed o c code) →
    SourceFrame o.native → Status o c statuses formed → Type
  | _, .atom a, input, status => o.observers.status a.2.1 a.2.2.kind a.2.2.address
      a.2.2.effect a.2.2.order a.2.2.use input status
  | _, .output a next tail decl, input, status => statuses.recorded a next tail decl input status

structure Reply {code : Code o} (formed : Formed o c code) where
  boundary : Answer o c formed → Prop
  status : Status o c statuses formed → Prop

/-- Complete context response graph: ALL original executions and raw recorded
statuses, including statuses without an active history. No output is selected. -/
def read {code : Code o} (formed : Formed o c code) (input : SourceFrame o.native) :
    Reply o c statuses formed where
  boundary := fun answer => Nonempty (Sigma fun final : SourceFrame o.native =>
    Sigma fun history : History o c formed input final =>
      PLift (historyAnswer o c formed history = answer))
  status := fun status => Nonempty (Sigma fun raw : Status o c statuses formed =>
    recordedStatus o c statuses formed input raw ×
      PLift ((statusEq o c statuses formed).r raw status))

/-- Exact first constructor of the original context interpretation. Both
boundary support (in the original raw quotient) and independent status support
match the accepted atomic reader. This equation is PROVED, never a source input. -/
theorem atom_reader_matches_existing_reader (a : Atom o) (input : SourceFrame o.native)
    (boundary : o.observers.Boundary a.2.1)
    (status : o.observers.Status a.2.1 a.2.2.kind a.2.2.address
      a.2.2.effect a.2.2.order a.2.2.use) :
    ((read o c statuses (.atom a) input).boundary
      (Quotient.mk (o.observers.boundaryEq a.2.1) boundary) ↔
      reportsRaw o.observers input a.1 a.2 boundary) ∧
    ((read o c statuses (.atom a) input).status status ↔
      (AASC.SMWholeSourceReader.read (protocol o.observers) input a.1 a.2).status status) := by
  constructor
  · rw [complete_reader_reports_exact_raw_profile]
    constructor
    · rintro ⟨final,⟨domain,execution,_endpoint⟩,same⟩
      exact ⟨domain,execution,⟨Quotient.exact same.down⟩⟩
    · rintro ⟨domain,execution,same⟩
      exact ⟨stepOutput o execution,⟨domain,execution,⟨rfl⟩⟩,⟨Quotient.sound same.down⟩⟩
  · constructor
    · rintro ⟨raw,record,same⟩
      exact ⟨⟨raw,record⟩,same⟩
    · rintro ⟨raw,same⟩
      exact ⟨raw.status,raw.witness,same⟩

theorem actual_history_answer_is_reported {code : Code o} (formed : Formed o c code)
    {input final : SourceFrame o.native} (history : History o c formed input final) :
    (read o c statuses formed input).boundary (historyAnswer o c formed history) :=
  ⟨final,history,⟨rfl⟩⟩

theorem recorded_status_needs_no_history {code : Code o} (formed : Formed o c code)
    (input : SourceFrame o.native) (status : Status o c statuses formed)
    (record : recordedStatus o c statuses formed input status) :
    (read o c statuses formed input).status status :=
  ⟨status,record,⟨(statusEq o c statuses formed).refl status⟩⟩

theorem no_history_creates_no_boundary {code : Code o} (formed : Formed o c code)
    (input : SourceFrame o.native)
    (empty : ∀ final, ¬ Nonempty (History o c formed input final)) :
    ∀ answer, ¬ (read o c statuses formed input).boundary answer := by
  rintro answer ⟨final,history,_⟩
  exact empty final ⟨history⟩

/-- Exactly the invocation positions of the ORIGINAL formed constructors.
This is computed by cases, not a supplied Coverage predicate or arbitrary list. -/
def Invocation : {code : Code o} → Formed o c code → Type
  | _, .atom _ => Unit
  | _, .output _ _ tail _ => Sum Unit (Invocation tail)

structure AtomicOccurrence where
  input : SourceFrame o.native
  atom : Atom o
  domain : Domain o.observers input atom.1 atom.2
  execution : Execution o.observers (requestOfDomain o.observers domain)

structure OperationOccurrence where
  input : SourceFrame o.native
  operation : Operation o
  domain : OperationDomain o operation input
  execution : OperationExecution o domain

inductive UseOccurrence where
  | observation (actual : AtomicOccurrence o)
  | operation (actual : OperationOccurrence o)

/-- Every actual original constructor is interpreted. No operation is coerced
into a successful observer; no declared whole process becomes a new rho. -/
def occurrence (o : OriginalOwner (k := k)) (c : OriginalComposition o)
    {code : Code o} (formed : Formed o c code) {input final : SourceFrame o.native} :
    History o c formed input final → Invocation o c formed → UseOccurrence o :=
  match formed with
  | .atom a => fun history _ =>
      .observation ⟨input,a,history.1,history.2.1⟩
  | .output op _next tail _decl => fun history invocation =>
      match invocation with
      | .inl _ => .operation ⟨input,op,history.1,history.2.1⟩
      | .inr selected => occurrence o c tail history.2.2.2.2 selected

/-- Syntax-position projection of a GIVEN history, not a selector on a raw
relation. Formation is eliminated before history selectors are elaborated. -/
def terminalOccurrence (o : OriginalOwner (k := k)) (c : OriginalComposition o)
    {code : Code o} (formed : Formed o c code) {input final : SourceFrame o.native} :
    History o c formed input final → AtomicOccurrence o :=
  match formed with
  | .atom a => fun history => ⟨input,a,history.1,history.2.1⟩
  | .output _op _next tail _decl => fun history =>
      terminalOccurrence o c tail history.2.2.2.2

def operationStep (a : OperationOccurrence o) :
    SourceStep a.input (operationOutput o a.execution) := by
  rcases a with ⟨input,op,domain,execution⟩
  rcases domain with ⟨value,original,incidence⟩
  cases incidence
  exact ⟨op.effect.call,execution.action⟩

/-- The source's actual operation-status record remains askable even if no
operation execution or context history is available. -/
theorem original_operation_status_is_retained (op : Operation o) (input : SourceFrame o.native)
    (status : o.operations.Status op.address op.effect op.use)
    (record : o.operations.recorded op.address op.effect op.use input status) :
    operationStatusSupport o op input status :=
  ⟨status,record,⟨(o.operations.statusEq op.address op.effect op.use).refl status⟩⟩

variable (operations : AASC.SMOriginalContinuationSite.NativeOperations
  (AASC.SMOriginalContinuationSite.originalSiteInput y.a1))

def nativeRequest (a : AtomicOccurrence o) : AASC.SMOriginalProbeRequest.NativeRequest (protocol o.observers) :=
  ⟨a.input,a.atom.1,a.atom.2,a.domain⟩

def application (a : AtomicOccurrence o) :
    Application (protocol o.observers) a.input a.atom.1 a.atom.2 :=
  receiveDomainExecution o.observers a.domain a.execution

/-- Original authority and persistence are transported only along their own
domain's input incidence; no history/source-state lift is added. -/
def nativeObservation (a : AtomicOccurrence o) : NativeObservation o.observers (nativeRequest o a) where
  authority := a.execution.authority
  result := (application o a).result
  action := (application o a).action
  boundary := (application o a).boundary
  extraction := (application o a).extraction
  persistence := by
    rcases a with ⟨input,atom,domain,execution⟩
    rcases domain with ⟨value,original,incidence⟩
    cases incidence
    exact execution.persistence

def originalObservation (formation : Formation y) (a : AtomicOccurrence o) :
    AASC.SMA4Retention.OriginalObservation (programme (protocol o.observers) formation)
      (canonicalRelations o.observers operations formation) :=
  AASC.SMOriginalProbeFactory.originalObservation o.observers operations formation (nativeObservation o a)

def receivedObservation (formation : Formation y) (a : AtomicOccurrence o) :=
  AASC.SMOriginalAdmittedReader.receiveOriginal (protocol o.observers) formation
    (canonicalRelations o.observers operations formation) (originalObservation o operations formation a)

theorem invoked_observation_is_retained (formation : Formation y) (a : AtomicOccurrence o) :
    AASC.SMOriginalAdmittedReader.originalObservationAt (protocol o.observers) formation
      (canonicalRelations o.observers operations formation) (receivedObservation o operations formation a) =
      originalObservation o operations formation a := rfl

theorem invoked_comparison_is_derived (law : OriginalAdmissible o.observers operations)
    {kind : ComparisonKind} {left right : AtomicOccurrence o}
    (matched : Matching o.observers operations kind (nativeRequest o left) (nativeRequest o right)) :
    witnessAgreement o.observers operations matched
      (nativeObservation o left).boundary (nativeObservation o right).boundary :=
  original_laws_compare_actual_programmes o.observers operations law matched
    (nativeObservation o left) (nativeObservation o right)

section OriginalOperationReceiving
open AASC.SMOriginalConsumerAssembly AASC.SMOriginalPSM3ActionBinding
open AASCMetricityOriginalAssembly AASC.KernelReference
variable (a : OperationOccurrence o)
  (inputUsed : ∃ f : Formation y, UsedSite (programme (protocol o.observers) f)
    ⟨a.operation.address.region,a.operation.address.particle⟩)
  (targetUsed : ∃ f : Formation y, UsedSite (programme (protocol o.observers) f)
    ⟨a.operation.effect.target,a.operation.effect.particle⟩)
  (isAction : IsAction a.operation.effect.call)

def qualifyingAct : AASC.SMOriginalSourceMetricTask.NativeAct (protocol o.observers) where
  input := ⟨⟨a.operation.address.region,a.operation.address.particle⟩,inputUsed⟩
  inputContext := a.operation.address.context
  source := a.domain.value
  target := ⟨⟨a.operation.effect.target,a.operation.effect.particle⟩,targetUsed⟩
  use := receiveActionUse (protocol o.observers) a.operation.address.context
    a.operation.effect.call inputUsed targetUsed isAction
  outputContext := a.execution.result.context

def qualifyingReceipt : AASC.SMOriginalSourceMetricTask.NativeReceipt (protocol o.observers)
    (qualifyingAct o a inputUsed targetUsed isAction) a.execution.result.response := by
  change actionGraph o.native
    (AASC.SMOriginalPSM3ActionBinding.nativeCall (protocol o.observers) a.operation.address.context
      (receiveActionUse (protocol o.observers) a.operation.address.context a.operation.effect.call
        inputUsed targetUsed isAction)) a.domain.value a.execution.result.response
  rw [received_action_is_literal_original_call]
  exact a.execution.action

variable (m : AASC.SMOriginalPSM3ActionBinding.ReceivedModule (protocol o.observers)) (algebra : m.carrier.Algebra)
  (license : (AASC.SMOriginalSourceMetricTask.rawOperation (protocol o.observers) m
    (qualifyingAct o a inputUsed targetUsed isAction) algebra).License)
  (value : m.carrier.V algebra (qualifyingAct o a inputUsed targetUsed isAction).input)
  (alpha : m.carrier.alpha algebra (qualifyingAct o a inputUsed targetUsed isAction).input
    a.domain.value value)

def qualifyingPresentation : AASC.SMOriginalSourceMetricTask.Presentation (protocol o.observers) m :=
  ⟨qualifyingAct o a inputUsed targetUsed isAction,algebra,license,value,alpha⟩

theorem qualifying_operation_has_kernel_and_license :
    AASC.Instances.KernelPaper.Manuscript.DerivedKernelRoles
      (ObjecthoodNecessity.canonicalRegime
        (originalIncidence (AASC.SMOriginalSourceMetricTask.task (protocol o.observers) m))) ∧
    constructedLicensing (AASC.SMOriginalSourceMetricTask.task (protocol o.observers) m)
      (qualifyingPresentation o a inputUsed targetUsed isAction m algebra license value alpha)
      (qualifyingAct o a inputUsed targetUsed isAction) ∧
    FiveLicensingConclusions (AASC.SMOriginalSourceMetricTask.task (protocol o.observers) m) := by
  apply AASC.SMOriginalSourceMetricTask.actual_source_kernel_and_licensing
  apply (AASC.SMOriginalSourceMetricTask.source_domain_exact (protocol o.observers) m _).mpr
  exact ⟨a.execution.result.response,qualifyingReceipt o a inputUsed targetUsed isAction⟩

end OriginalOperationReceiving

section LocalReceiving
variable {formation : Formation y} {i : ParticleIndex k formation} {e : NativeE o.native i}
  {role : LedgerRole} {query : (protocol o.observers).AD role}
  (domain : Domain o.observers (inputFrame o.native i e) role query)
  (execution : Execution o.observers (requestOfDomain o.observers domain))

def localEntry : ApplicationEntry (programme (protocol o.observers) formation) i e role query :=
  fromApplication (protocol o.observers) (receiveDomainExecution o.observers domain execution)

def localAdmission (law : OriginalAdmissible o.observers operations) :
    SourceAdmission (programme (protocol o.observers) formation)
      (canonicalRelations o.observers operations formation) (localEntry o domain execution) := by
  apply canonicalAdmission o.observers operations (localEntry o domain execution) law
  · exact execution.authority
  · exact (nativeObservation o
      ⟨inputFrame o.native i e,⟨role,query⟩,domain,execution⟩).persistence

def admittedEntry (law : OriginalAdmissible o.observers operations) :=
  AASC.SMOriginalConsumerAssembly.admittedEntry (localAdmission o operations domain execution law)

def admittedEntryAdmission (law : OriginalAdmissible o.observers operations) :=
  AASC.SMOriginalConsumerAssembly.admittedEntryAdmission (localAdmission o operations domain execution law)

theorem original_execution_result_is_preserved (law : OriginalAdmissible o.observers operations) :
    (admittedEntry o operations domain execution law).result = execution.result := rfl

end LocalReceiving
end AASC.SMOriginalContextAttachment
