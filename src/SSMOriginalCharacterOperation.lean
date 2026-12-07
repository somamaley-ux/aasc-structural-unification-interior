import SSMSameSourceCharacterAdmission

/-! Source-defined original partial operations and character execution.
The whole ORIGINAL E/test/domain/result producer is received before R/V/q.
R's four action relations are CONSTRUCTED as its exact execution graphs.
A phase executes an actual original Call; it is not an independent callback.
Partial domains, classified output contexts and execution histories are retained.
This does not prove an arbitrary relational R has a functional presentation,
physical occupancy, output-probe activation or downstream shared guards.
The native half and its quotient/domain laws remain ORIGINAL PSM3 inputs. -/
namespace AASC.SMCharacterOperation
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment AASC.SMAbelianAction
  AASC.SMChargeNeutral AASC.SMPreparedSource AASC.SMA4Origin
  AASC.SMAuthoritativeRatio AASC.SMSourceChargeInput AASC.SMResidualRatio
  AASC.SMPeriodicCharacter
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y}

/-- An actual original result, with its full classified target context. -/
structure ProducedResult (E : (U : y.roles.Domain) → k.ParticleClass U → Type)
    (U : y.roles.Domain) (pi : k.ParticleClass U) where
  response : E U pi
  context : ClassifiedContext k U pi

/-- The original partial operation. Its domain may retain execution/history
witnesses. No choice from a nonempty relation or outcome classifier is made. -/
structure PartialOperation (E : (U : y.roles.Domain) → k.ParticleClass U → Type)
    (U V : y.roles.Domain) (pi : k.ParticleClass U) (pj : k.ParticleClass V) where
  Domain : E U pi → Type
  result : (e : E U pi) → Domain e → ProducedResult E V pj

/-- Whole original source-operation producer, not a finite replacement grammar.
All original test objects and heterogeneous transition/transport targets remain.
These data must be the actual original producer under the paper's hypotheses;
field names do not independently establish that physical provenance. -/
structure OriginalOperations (k : OriginalParticleInputs y) where
  E : (U : y.roles.Domain) → k.ParticleClass U → Type
  Test : (U : y.roles.Domain) → (pi : k.ParticleClass U) →
    ClassifiedContext k U pi → (V : y.roles.Domain) → k.ParticleClass V → Type
  transition : {U V : y.roles.Domain} → (pi : k.ParticleClass U) → (pj : k.ParticleClass V) →
    ClassifiedContext k U pi → (p : y.a1.Presentation U) → (q : y.a1.Presentation V) →
    A1SourceArrow y.a1 U V p q → PartialOperation E U V pi pj
  transport : {U : y.roles.Domain} → (pi : k.ParticleClass U) → ClassifiedContext k U pi →
    (call : TransportCall y U) → (pj : k.ParticleClass call.target) →
    PartialOperation E U call.target pi pj
  loop : {U : y.roles.Domain} → (pi : k.ParticleClass U) → ClassifiedContext k U pi →
    A3StandingResidue y U → PartialOperation E U U pi pi
  test : {U V : y.roles.Domain} → (pi : k.ParticleClass U) → (pj : k.ParticleClass V) →
    (ctx : ClassifiedContext k U pi) → Test U pi ctx V pj → PartialOperation E U V pi pj

variable (o : OriginalOperations k)

def executionGraph {U V : y.roles.Domain} {pi : k.ParticleClass U} {pj : k.ParticleClass V}
    (op : PartialOperation o.E U V pi pj) (e : o.E U pi) (z : o.E V pj) : Type :=
  Σ d : op.Domain e, PLift ((op.result e d).response = z)

/-- All four original R graphs are defined from actual executions. -/
def graphs : ResponseGraphs k where
  E := o.E
  OriginalTest := o.Test
  ActG := fun pi pj ctx p q g => executionGraph o (o.transition pi pj ctx p q g)
  ActTransport := fun pi ctx call pj => executionGraph o (o.transport pi ctx call pj)
  ActOmega := fun pi ctx loop => executionGraph o (o.loop pi ctx loop)
  ActTest := fun pi pj ctx test => executionGraph o (o.test pi pj ctx test)

/-- Dispatch the actual original call to its original partial operation. -/
def callOperation {U V : y.roles.Domain} {pi : k.ParticleClass U} {pj : k.ParticleClass V}
    {ctx : ClassifiedContext k U pi} (call : Call o.Test U pi ctx V pj) :
    PartialOperation o.E U V pi pj :=
  match call with
  | .transition p q g => o.transition pi pj ctx p q g
  | .transport call j => o.transport pi ctx call j
  | .loop loop => o.loop pi ctx loop
  | .sourceTest test => o.test pi pj ctx test

/-- This is constructed by the actual domain witness and reflexivity, not a
supplied matching equation between two independent result callbacks. -/
def actual_execution_has_original_graph
    {U V : y.roles.Domain} {pi : k.ParticleClass U} {pj : k.ParticleClass V}
    {ctx : ClassifiedContext k U pi} (call : Call o.Test U pi ctx V pj)
    (e : o.E U pi) (d : (callOperation o call).Domain e) :
    actionGraph (graphs o) call e ((callOperation o call).result e d).response := by
  cases call <;> exact ⟨d,⟨rfl⟩⟩

/-- Exact converse: no extra result enters the constructed action graph. It
retains the full domain witness; no result representative is selected. -/
theorem original_graph_is_exact_execution_image
    {U V : y.roles.Domain} {pi : k.ParticleClass U} {pj : k.ParticleClass V}
    {ctx : ClassifiedContext k U pi} (call : Call o.Test U pi ctx V pj)
    (e : o.E U pi) (z : o.E V pj) :
    Nonempty (actionGraph (graphs o) call e z) ↔
      ∃ d : (callOperation o call).Domain e, ((callOperation o call).result e d).response = z := by
  cases call <;> constructor
  all_goals
    first
    | rintro ⟨⟨d,eq⟩⟩; exact ⟨d,eq.down⟩
    | rintro ⟨d,eq⟩; exact ⟨⟨d,⟨eq⟩⟩⟩

variable {f : Formation y}

/-- The COMPLETE original partial phase-call authority, before results.
Only the actually claimed homogeneous phase interface is received here; all
heterogeneous source operations remain in the whole producer above. No call
head or domain is required at an inactive index, and no output selects a call.
The original authority is indexed by the EXACT input and execution history,
so permission for one history does not silently authorize another. -/
structure PhaseFamily (o : OriginalOperations k) (f : Formation y) where
  Parameter : Type
  Admission : Parameter → Type
  PhaseCall : (t : Parameter) → (i : ParticleIndex k f) → (e : NativeE (graphs o) i) →
    (call : Call o.Test (localDomain i) (localParticle i) (actualOrigin i) (localDomain i) (localParticle i)) →
    (callOperation o call).Domain e → Type

variable (family : PhaseFamily o f)

def phaseDomain (t : family.Parameter) (i : ParticleIndex k f) (e : NativeE (graphs o) i) : Type :=
  Σ call : Call o.Test (localDomain i) (localParticle i) (actualOrigin i) (localDomain i) (localParticle i),
    Σ d : (callOperation o call).Domain e, family.PhaseCall t i e call d

def phaseResult (t : family.Parameter) (i : ParticleIndex k f) (e : NativeE (graphs o) i)
    (d : phaseDomain o family t i e) : ClassifiedResult (graphs o) (localDomain i) (localParticle i) :=
  let result := (callOperation o d.1).result e d.2.1
  ⟨result.response,result.context⟩

def phaseOutput (t : family.Parameter) (i : ParticleIndex k f) (e : NativeE (graphs o) i)
    (d : phaseDomain o family t i e) := (phaseResult o family t i e d).response

def phase_output_has_same_original_execution
    (t : family.Parameter) (i : ParticleIndex k f) (e : NativeE (graphs o) i)
    (d : phaseDomain o family t i e) :
    actionGraph (graphs o) d.1 e (phaseOutput o family t i e d) :=
  actual_execution_has_original_graph o d.1 e d.2.1

section Native
variable {d0 : OriginalPreparation y} {o : OriginalOperations d0.particles}
  (p : Programme (graphs o) d0.formation) (out : OriginalOutput p)
  {Z : Type} {F : OriginalResidualCarriers (sourcePreparation d0 p out) Z}
  (V : OriginalFullV (sourcePreparation d0 p out) Z F)
  (a : OriginalModuleInputs (source (sourcePreparation d0 p out)))
  (c : ResponseCore (modules V a)) (family : PhaseFamily o d0.formation)

/-- Actual ORIGINAL licensed PSM3 native realization of this source operation.
These quotient/domain laws are conditional source inputs. No commutativity,
PSM5/RedCh/baseline guard or complete SR4 admission is assumed or concluded. -/
structure NativeRealization where
  Domain : family.Parameter → (i : ParticleIndex d0.particles d0.formation) → (modules V a).V c.A.val i → Type
  act : (t : family.Parameter) → (i : ParticleIndex d0.particles d0.formation) →
    (v : (modules V a).V c.A.val i) → Domain t i v → (modules V a).V c.A.val i
  domainLift : ∀ t, family.Admission t → ∀ i e v,
    WitnessComparison c i e v → phaseDomain o family t i e → Nonempty (Domain t i v)
  actionSquare : ∀ t, family.Admission t → ∀ i e v,
    WitnessComparison c i e v → ∀ (sd : phaseDomain o family t i e) (nd : Domain t i v),
    WitnessComparison c i (phaseOutput o family t i e sd) (act t i v nd)

variable (native : NativeRealization p out V a c family)

def actions : ChargeActions c where
  Action := family.Parameter
  originalAdmission := family.Admission
  SourceDomain := phaseDomain o family
  sourceAct := phaseOutput o family
  NativeDomain := native.Domain
  nativeAct := native.act
  domainLift := native.domainLift
  actionSquare := native.actionSquare

/-- Original identity/composition syntax and admission remain the original
source antecedents; sourceAct is COMPUTED by the original call dispatcher. -/
def characterProgramme (input : CoreUse c) (Compose : family.Parameter → family.Parameter → family.Parameter → Type)
    (identity : family.Parameter) (admitted : ∀ t, family.Admission t) : CharacterProgramme c where
  actions := actions p out V a c family native
  input := input
  Parameter := family.Parameter
  action := id
  admission := admitted
  Compose := Compose
  identity := identity

variable {input : CoreUse c} {Compose : family.Parameter → family.Parameter → family.Parameter → Type}
  {identity : family.Parameter} {admitted : ∀ t, family.Admission t}

def every_constructed_phase_has_original_graph
    (r : PhaseApplication (characterProgramme p out V a c family native input Compose identity admitted)) :
    actionGraph (graphs o) r.domain.1
      input.response.original (sourcePhase r) :=
  phase_output_has_same_original_execution o family r.parameter input.response.index input.response.original r.domain

theorem every_original_phase_has_native_performance
    (r : PhaseApplication (characterProgramme p out V a c family native input Compose identity admitted)) :
    Nonempty (AASC.SMChargeNeutral.SingleLift (phaseRequest r)) :=
  every_original_single_request_has_native_lift (phaseRequest r)

/-- Both conclusions refer to the same computed source result. All original
raw queries are compared, not just selected coefficients or a phase label. -/
theorem native_phase_retains_actual_source_graph_and_full_readback
    (r : PhaseApplication (characterProgramme p out V a c family native input Compose identity admitted))
    (n : AASC.SMChargeNeutral.SingleLift (phaseRequest r)) :
    Nonempty (actionGraph (graphs o) r.domain.1
      input.response.original (sourcePhase r)) ∧
    WitnessComparison c input.response.index (sourcePhase r) (nativeAfter n) :=
  ⟨⟨every_constructed_phase_has_original_graph p out V a c family native r⟩,
    single_action_witness_square n⟩
end Native
end AASC.SMCharacterOperation
