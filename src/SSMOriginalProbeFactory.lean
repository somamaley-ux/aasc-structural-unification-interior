import SSMOriginalProbeRequest

/-! UNCOMPILED combined original-observer/COMPLETE-PROFILE test-program draft. Original A4 Def4.6/section6 and
R0 source telescope7/11--14/20. The original source-owned readout families,
admission, partial extraction and independent statuses remain raw source inputs.
A query contains its ACTUAL effect and actual readout/test selector. The raw
domain cannot choose an unrelated operation. No physical authority, complete
canonical J or K1 acceptance is claimed by this draft. -/
namespace AASC.SMOriginalProbeFactory
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMWholeSourceReader
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}

inductive ProbeClass where
  | transition | transport | loop | boundary | quotient | particle | carrier | other

/-- Source address, with no selected response or future frame. -/
structure Address (k : OriginalParticleInputs y) where
  region : y.roles.Domain
  particle : k.ParticleClass region
  context : ClassifiedContext k region particle

def Address.frame (a : Address k) (value : R.E a.region a.particle) : SourceFrame R :=
  ⟨a.region,a.particle,a.context,value⟩

/-- Original effect descriptor. Old arrows and whole other/test payloads stay
literal. These four native forms are NOT the eight observational classes. -/
inductive Effect (a : Address k) where
  | transition {V : y.roles.Domain} (particle : k.ParticleClass V)
      (left : y.a1.Presentation a.region) (right : y.a1.Presentation V)
      (arrow : A1SourceArrow y.a1 a.region V left right)
  | transport (call : TransportCall y a.region) (particle : k.ParticleClass call.target)
  | loop (residue : A3StandingResidue y a.region)
  | sourceTest {V : y.roles.Domain} (particle : k.ParticleClass V)
      (test : R.OriginalTest a.region a.particle a.context V particle)

def Effect.target {a : Address k} : Effect (R := R) a → y.roles.Domain
  | .transition (V := V) _ _ _ _ => V
  | .transport call _ => call.target
  | .loop _ => a.region
  | .sourceTest (V := V) _ _ => V

def Effect.particle {a : Address k} (op : Effect (R := R) a) : k.ParticleClass op.target :=
  match op with
  | .transition particle _ _ _ => particle
  | .transport _ particle => particle
  | .loop _ => a.particle
  | .sourceTest particle _ => particle

def Effect.call {a : Address k} (op : Effect (R := R) a) :
    Call R.OriginalTest a.region a.particle a.context op.target op.particle :=
  match op with
  | .transition _ left right arrow => .transition left right arrow
  | .transport call particle => .transport call particle
  | .loop residue => .loop residue
  | .sourceTest _ test => .sourceTest test


/-- Evaluation order is fixed BEFORE execution. It is not an extraction-time
choice. Witness orders use the original induced quotient operation. -/
inductive ReadoutOrder {a : Address k} : Effect (R := R) a → Type where
  | after (op : Effect (R := R) a) : ReadoutOrder op
  | transitionWitness {V : y.roles.Domain} (particle : k.ParticleClass V)
      (left : y.a1.Presentation a.region) (right : y.a1.Presentation V)
      (arrow : A1SourceArrow y.a1 a.region V left right) :
      ReadoutOrder (.transition particle left right arrow)
  | transportWitness (call : TransportCall y a.region) (particle : k.ParticleClass call.target) :
      ReadoutOrder (.transport call particle)
  | loopWitness (residue : A3StandingResidue y a.region) : ReadoutOrder (.loop residue)

/-- Full original witness operand: ALL original roles and observer objects.
This is not the atomic answer to one probe. -/
def FullProfile (Q : LedgerRole → Type) (B : (role : LedgerRole) → Q role → Type) :=
  (role : LedgerRole) → (observer : Q role) → B role observer → Prop

def fullProfileEq (Q : LedgerRole → Type) (B : (role : LedgerRole) → Q role → Type) :
    Setoid (FullProfile Q B) where
  r := fun a b => ∀ role observer raw, a role observer raw ↔ b role observer raw
  iseqv := ⟨fun _ _ _ _ => Iff.rfl,fun h r q b => (h r q b).symm,
    fun h g r q b => (h r q b).trans (g r q b)⟩

abbrev FullWitness (Q : LedgerRole → Type) (B : (role : LedgerRole) → Q role → Type) :=
  Quotient (fullProfileEq Q B)

/-- Original witness readback descends without selecting any representative. -/
def fullWitnessRead {Q : LedgerRole → Type} {B : (role : LedgerRole) → Q role → Type}
    (role : LedgerRole) (observer : Q role) (raw : B role observer) : FullWitness Q B → Prop :=
  Quotient.lift (fun p => p role observer raw) (fun _ _ h => propext (h role observer raw))

/-- ORIGINAL pre-effect A4 observer inventory. These are the actual original
source test objects, not newly invented channel names. R0 permits receiving
this source-owned raw interface; no inhabitance or completeness is proved from
its Lean record type. Use retains original partial native operation authority.
The induced operations act on the COMPLETE ORIGINAL WITNESS QUOTIENT, retaining all observer coordinates. No raw-state lift,
selected representative, finished J, whole reader or licensing equation occurs. -/
structure OriginalObservers where
  Observer : LedgerRole → Type
  hasClass : {r : LedgerRole} → Observer r → ProbeClass → Prop
  admitted : {r : LedgerRole} → Observer r → Type
  Boundary : {r : LedgerRole} → Observer r → Type
  boundaryEq : {r : LedgerRole} → (q : Observer r) → Setoid (Boundary q)
  Use : {r : LedgerRole} → Observer r → (kind : ProbeClass) →
    (a : Address k) → (op : Effect (R := R) a) → ReadoutOrder op → Type
  /-- Original diagnostic sort belongs to the actual pre-result programme.
  It does not require an active Domain or Execution. Observer-only diagnostics
  are a constant specialization, never imposed on different programmes. -/
  Status : {r : LedgerRole} → (q : Observer r) → (kind : ProbeClass) →
    (a : Address k) → (op : Effect (R := R) a) → (order : ReadoutOrder op) →
    Use q kind a op order → Type
  statusEq : {r : LedgerRole} → (q : Observer r) → (kind : ProbeClass) →
    (a : Address k) → (op : Effect (R := R) a) → (order : ReadoutOrder op) →
    (use : Use q kind a op order) → Setoid (Status q kind a op order use)
  domain : {r : LedgerRole} → (q : Observer r) → (kind : ProbeClass) →
    (a : Address k) → (op : Effect (R := R) a) → (order : ReadoutOrder op) →
    Use q kind a op order → R.E a.region a.particle → Type
  authority : {r : LedgerRole} → (q : Observer r) → (kind : ProbeClass) →
    (a : Address k) → (op : Effect (R := R) a) → (order : ReadoutOrder op) →
    (use : Use q kind a op order) → (value : R.E a.region a.particle) →
    domain q kind a op order use value → Type
  extract : {r : LedgerRole} → (q : Observer r) → SourceFrame R → Boundary q → Type
  status : {r : LedgerRole} → (q : Observer r) → (kind : ProbeClass) →
    (a : Address k) → (op : Effect (R := R) a) → (order : ReadoutOrder op) →
    (use : Use q kind a op order) → SourceFrame R → Status q kind a op order use → Type
  inducedTransition : (a : Address k) →
    {V : y.roles.Domain} → (particle : k.ParticleClass V) →
    (left : y.a1.Presentation a.region) → (right : y.a1.Presentation V) →
    A1SourceArrow y.a1 a.region V left right →
    FullWitness Observer (fun _ q => Quotient (boundaryEq q)) →
    FullWitness Observer (fun _ q => Quotient (boundaryEq q)) → Type
  inducedTransport : (a : Address k) → (call : TransportCall y a.region) →
    k.ParticleClass call.target → FullWitness Observer (fun _ q => Quotient (boundaryEq q)) →
    FullWitness Observer (fun _ q => Quotient (boundaryEq q)) → Type
  inducedLoop : (a : Address k) → A3StandingResidue y a.region →
    FullWitness Observer (fun _ q => Quotient (boundaryEq q)) →
    FullWitness Observer (fun _ q => Quotient (boundaryEq q)) → Type
  persistence : (x z : SourceFrame R) → SourceStep x z → Type

variable (s : OriginalObservers (R := R))

/-- Complete original admitted observer profile at a source frame. Every
raw original observer extraction and admitted-test receipt participates. -/
def originalWitnessProfile (input : SourceFrame R) :
    FullProfile s.Observer (fun _ q => Quotient (s.boundaryEq q)) := fun _role observer witness =>
  Nonempty (s.admitted observer ×
    (Σ extracted : s.Boundary observer, s.extract observer input extracted ×
      PLift (Quotient.mk (s.boundaryEq observer) extracted = witness)))

def originalWitness (input : SourceFrame R) :
    FullWitness s.Observer (fun _ q => Quotient (s.boundaryEq q)) :=
  Quotient.mk _ (originalWitnessProfile s input)

/-- A typed one-native-effect test program. The complete original other/test
payload is retained by Effect.sourceTest. This is not an assertion that a
finite syntax creates all physical contexts or admits formal composites. -/
structure Recipe {r : LedgerRole} (q : s.Observer r) where
  kind : ProbeClass
  classIncidence : s.hasClass q kind
  admitted : s.admitted q
  address : Address k
  effect : Effect (R := R) address
  order : ReadoutOrder effect
  use : s.Use q kind address effect order

variable {r : LedgerRole} {q : s.Observer r}

def Recipe.input (t : Recipe s q) (value : R.E t.address.region t.address.particle) : SourceFrame R :=
  t.address.frame value

def Recipe.output (t : Recipe s q) (result : ClassifiedResult R t.effect.target t.effect.particle) :
    SourceFrame R := ⟨t.effect.target,t.effect.particle,result.context,result.response⟩

def RawDomain (t : Recipe s q) (value : R.E t.address.region t.address.particle) : Type :=
  s.domain q t.kind t.address t.effect t.order t.use value

def RawAuthority (t : Recipe s q) (value : R.E t.address.region t.address.particle)
    (d : RawDomain s t value) : Type :=
  s.authority q t.kind t.address t.effect t.order t.use value d

/- Interpret the preselected raw test program. In induced modes only the
original WHOLE-witness quotient operation is read at the requested original observer; no per-probe closure is assumed. No
representative is chosen and a nontrivial loop output need not equal its input. -/
/-- Eliminate the freely indexed native order BEFORE specializing it to a
record projection. This is the same source interpretation, with a dependent
motive that Lean can elaborate. -/
def interpretOrder (observer : s.Observer r) (a : Address k) :
    (op : Effect (R := R) a) → ReadoutOrder op → R.E a.region a.particle →
    (result : ClassifiedResult R op.target op.particle) → s.Boundary observer → Type
  | op, .after _, _value, result, b =>
    s.extract observer ⟨op.target,op.particle,result.context,result.response⟩ b
  | _, .transitionWitness particle left right arrow, value, _result, b =>
    Σ output : FullWitness s.Observer (fun _ q => Quotient (s.boundaryEq q)),
      s.inducedTransition a particle left right arrow (originalWitness s (a.frame value)) output ×
      PLift (fullWitnessRead r observer (Quotient.mk (s.boundaryEq observer) b) output)
  | _, .transportWitness call particle, value, _result, b =>
    Σ output : FullWitness s.Observer (fun _ q => Quotient (s.boundaryEq q)),
      s.inducedTransport a call particle (originalWitness s (a.frame value)) output ×
      PLift (fullWitnessRead r observer (Quotient.mk (s.boundaryEq observer) b) output)
  | _, .loopWitness residue, value, _result, b =>
    Σ output : FullWitness s.Observer (fun _ q => Quotient (s.boundaryEq q)),
      s.inducedLoop a residue (originalWitness s (a.frame value)) output ×
      PLift (fullWitnessRead r observer (Quotient.mk (s.boundaryEq observer) b) output)

def readoutGraph (t : Recipe s q) (value : R.E t.address.region t.address.particle)
    (result : ClassifiedResult R t.effect.target t.effect.particle) (b : s.Boundary q) : Type :=
  interpretOrder s q t.address t.effect t.order value result b

/-- Query identity keeps the ORIGINAL observer and its actual typed use. -/
def AD (role : LedgerRole) := Σ observer : s.Observer role, Recipe s observer

/-- A real partial raw request, before its final result. -/
structure Request (role : LedgerRole) (observer : s.Observer role) where
  recipe : Recipe s observer
  value : R.E recipe.address.region recipe.address.particle
  domain : RawDomain s recipe value

/-- Raw native execution and original extraction; histories are not quotiented. -/
structure Execution (a : Request s r q) where
  authority : RawAuthority s a.recipe a.value a.domain
  result : ClassifiedResult R a.recipe.effect.target a.recipe.effect.particle
  action : actionGraph R a.recipe.effect.call a.value result.response
  boundary : s.Boundary q
  extraction : readoutGraph s a.recipe a.value result boundary
  persistence : s.persistence (Recipe.input s a.recipe a.value) (Recipe.output s a.recipe result)
    ⟨a.recipe.effect.call,action⟩

structure Domain (input : SourceFrame R) (role : LedgerRole) (query : AD s role) where
  value : R.E query.2.address.region query.2.address.particle
  original : RawDomain s query.2 value
  incidence : Recipe.input s query.2 value = input

def nativeCall (input : SourceFrame R) (role : LedgerRole) (query : AD s role)
    (d : Domain s input role query) :
    Call R.OriginalTest input.region input.particle input.context
      query.2.effect.target query.2.effect.particle := by
  rcases d with ⟨value,original,h⟩
  cases h
  exact query.2.effect.call


def requestOfDomain {input : SourceFrame R} {role : LedgerRole} {query : AD s role}
    (d : Domain s input role query) : Request s role query.1 :=
  ⟨query.2,d.value,d.original⟩

abbrev WitnessProfile (observer : s.Observer r) := s.Boundary observer → Prop

def profileEq (observer : s.Observer r) : Setoid (WitnessProfile s observer) where
  r := fun a b => ∀ raw, a raw ↔ b raw
  iseqv := ⟨fun _ _ => Iff.rfl, fun h raw => (h raw).symm,
    fun h g raw => (h raw).trans (g raw)⟩

/-- COMPLETE original raw witness profile. Every original domain, authority,
action, extraction and particle receipt is retained under Nonempty; no result,
raw representative or domain receipt is selected. -/
def rawProfile (input : SourceFrame R) (role : LedgerRole) (query : AD s role) :
    WitnessProfile s query.1 := fun raw =>
  Nonempty (Σ d : Domain s input role query, Σ execution : Execution s (requestOfDomain s d),
    PLift ((s.boundaryEq query.1).r execution.boundary raw))

/-- Constructed full-answer extraction graph. The complete profile is a
COMPUTED output index. Its incidence is produced by rfl by the receiver below,
not received as a physical equality or an additional source hypothesis. The
particular raw outcome and all original receipts remain inside this graph. -/
structure Extraction (input : SourceFrame R) (role : LedgerRole) (query : AD s role)
    (d : Domain s input role query)
    (result : ClassifiedResult R query.2.effect.target query.2.effect.particle)
    (boundary : WitnessProfile s query.1) where
  rawBoundary : s.Boundary query.1
  authority : RawAuthority s query.2 d.value d.original
  action : actionGraph R query.2.effect.call d.value result.response
  readout : readoutGraph s query.2 d.value result rawBoundary
  persistence : s.persistence (Recipe.input s query.2 d.value) (Recipe.output s query.2 result)
    ⟨query.2.effect.call,action⟩
  complete : boundary = rawProfile s input role query

def protocol : Protocol R where
  AD := AD s
  BoundaryAnswer := fun _ query => WitnessProfile s query.1
  boundaryEq := fun _ query => profileEq s query.1
  Status := fun _ query => s.Status query.1 query.2.kind query.2.address
    query.2.effect query.2.order query.2.use
  statusEq := fun _ query => s.statusEq query.1 query.2.kind query.2.address
    query.2.effect query.2.order query.2.use
  Domain := Domain s
  target := fun _ _ query _ => query.2.effect.target
  targetParticle := fun _ _ query _ => query.2.effect.particle
  call := nativeCall s
  extraction := Extraction s
  StatusGraph := fun input _ query status => s.status query.1 query.2.kind query.2.address
    query.2.effect query.2.order query.2.use input status

def nativeRequest (a : Request s r q) : AASC.SMOriginalProbeRequest.NativeRequest (protocol s) :=
  ⟨Recipe.input s a.recipe a.value,r,⟨q,a.recipe⟩,⟨a.value,a.domain,rfl⟩⟩

/-- Any supplied original raw execution is received at its actual input;
only the source-incidence equality transports native typing. -/
def receiveDomainExecution {input : SourceFrame R} {role : LedgerRole} {query : AD s role}
    (d : Domain s input role query) (e : Execution s (requestOfDomain s d)) :
    Application (protocol s) input role query where
  domain := d
  result := e.result
  action := by
    rcases d with ⟨value,original,h⟩
    cases h
    exact e.action
  boundary := rawProfile s input role query
  extraction := ⟨e.boundary,e.authority,e.action,e.extraction,e.persistence,rfl⟩

def receiveExecution {a : Request s r q} (e : Execution s a) :
    Application (protocol s) (Recipe.input s a.recipe a.value) r ⟨q,a.recipe⟩ :=
  receiveDomainExecution s ⟨a.value,a.domain,rfl⟩ e

theorem received_execution_keeps_result {a : Request s r q} (e : Execution s a) :
    (receiveExecution s e).result = e.result := rfl

theorem received_execution_keeps_raw_extraction {a : Request s r q} (e : Execution s a) :
    (receiveExecution s e).extraction.readout = e.extraction := rfl

theorem original_execution_is_in_computed_reply {a : Request s r q} (e : Execution s a) :
    (read (protocol s) (Recipe.input s a.recipe a.value) r ⟨q,a.recipe⟩).boundary
      (rawProfile s (Recipe.input s a.recipe a.value) r ⟨q,a.recipe⟩) :=
  actual_source_boundary_is_reported (protocol s) _ _ _ (receiveExecution s e)

/-- Decode raw witnesses from the complete issued answer. This reads all
outcomes; it chooses neither an execution nor a representative. -/
def reportsRaw (input : SourceFrame R) (role : LedgerRole) (query : AD s role)
    (raw : s.Boundary query.1) : Prop :=
  ∃ profile, (read (protocol s) input role query).boundary profile ∧ profile raw

theorem complete_reader_reports_exact_raw_profile (input : SourceFrame R)
    (role : LedgerRole) (query : AD s role) (raw : s.Boundary query.1) :
    reportsRaw s input role query raw ↔ rawProfile s input role query raw := by
  constructor
  · rintro ⟨profile,⟨application,h⟩,member⟩
    have original : application.boundary raw := (h.down raw).mpr member
    rw [application.extraction.complete] at original
    exact original
  · rintro ⟨d,execution,matched⟩
    let application := receiveDomainExecution s d execution
    refine ⟨rawProfile s input role query,?_,?_⟩
    · exact actual_source_boundary_is_reported (protocol s) _ _ _ application
    · exact ⟨d,execution,matched⟩

theorem original_status_is_in_computed_reply (input : SourceFrame R) (observer : s.Observer r)
    (recipe : Recipe s observer)
    (status : s.Status observer recipe.kind recipe.address recipe.effect recipe.order recipe.use)
    (receipt : s.status observer recipe.kind recipe.address recipe.effect recipe.order recipe.use input status) :
    (read (protocol s) input r ⟨observer,recipe⟩).status status :=
  actual_source_status_is_reported (protocol s) input r ⟨observer,recipe⟩ ⟨status,receipt⟩

/-- Actual two-order source packet. Both orders and their input domains are
original supplied incidences; none is produced from the other or made total. -/
structure OrderPacket (observer : s.Observer r) where
  address : Address k
  effect : Effect (R := R) address
  induced : ReadoutOrder effect
  leftKind : ProbeClass
  rightKind : ProbeClass
  leftClass : s.hasClass observer leftKind
  rightClass : s.hasClass observer rightKind
  admitted : s.admitted observer
  leftUse : s.Use observer leftKind address effect (.after effect)
  rightUse : s.Use observer rightKind address effect induced
  value : R.E address.region address.particle
  leftDomain : s.domain observer leftKind address effect (.after effect) leftUse value
  rightDomain : s.domain observer rightKind address effect induced rightUse value

def OrderPacket.leftRecipe (v : OrderPacket s q) : Recipe s q :=
  ⟨v.leftKind,v.leftClass,v.admitted,v.address,v.effect,.after v.effect,v.leftUse⟩

def OrderPacket.rightRecipe (v : OrderPacket s q) : Recipe s q :=
  ⟨v.rightKind,v.rightClass,v.admitted,v.address,v.effect,v.induced,v.rightUse⟩

def OrderPacket.left (v : OrderPacket s q) : Request s r q :=
  ⟨OrderPacket.leftRecipe s v,v.value,v.leftDomain⟩

def OrderPacket.right (v : OrderPacket s q) : Request s r q :=
  ⟨OrderPacket.rightRecipe s v,v.value,v.rightDomain⟩

/-- Kind certifies the actual induced operation stored in the packet. -/
inductive OrderKind {a : Address k} :
    (op : Effect (R := R) a) → ReadoutOrder op → ComparisonKind → Type where
  | redescription {V : y.roles.Domain} (particle : k.ParticleClass V)
      (left : y.a1.Presentation a.region) (right : y.a1.Presentation V)
      (arrow : A1SourceArrow y.a1 a.region V left right) :
      OrderKind _ (.transitionWitness particle left right arrow) .redescription
  | transport (call : TransportCall y a.region) (particle : k.ParticleClass call.target) :
      OrderKind _ (.transportWitness call particle) .transport
  | loop (residue : A3StandingResidue y a.region) : OrderKind _ (.loopWitness residue) .loop

variable (operations : AASC.SMOriginalContinuationSite.NativeOperations
  (AASC.SMOriginalContinuationSite.originalSiteInput y.a1))

/-- Qualified common-interface original representatives, using the same
pre-effect observer. Source agreement is input; target agreement is derived688. -/
structure RepresentativePacket (observer : s.Observer r) where
  left : Request s r observer
  right : Request s r observer
  leftAfter : left.recipe.order = .after left.recipe.effect
  rightAfter : right.recipe.order = .after right.recipe.effect
  /-- Prop10.1 evaluates equivalent representatives on the SAME original
  input witness class. This pre-effect source premise is not an output
  agreement or equality of raw states/receipts, and does not follow merely
  from sharing an observer name or the A1 seven-role reading. -/
  sourceWitnessAgreement :
    originalWitness s (Recipe.input s left.recipe left.value) =
      originalWitness s (Recipe.input s right.recipe right.value)
  leftTransition : AASC.SMOriginalProbeRequest.TransitionAt (protocol s) (nativeRequest s left)
  rightTransition : AASC.SMOriginalProbeRequest.TransitionAt (protocol s) (nativeRequest s right)
  comparison : AASC.SMOriginalProbeRequest.RepresentativeComparison (protocol s) operations
    (nativeRequest s left) (nativeRequest s right) leftTransition rightTransition

/-- Canonical matching is CONSTRUCTOR OCCURRENCE of the actual raw programs
and source operands. It is not an extra arbitrary Pair->Type callback. -/
inductive Matching : ComparisonKind →
    AASC.SMOriginalProbeRequest.NativeRequest (protocol s) →
    AASC.SMOriginalProbeRequest.NativeRequest (protocol s) → Type where
  | representatives {role : LedgerRole} {observer : s.Observer role}
      (packet : RepresentativePacket s operations observer) :
      Matching .transition (nativeRequest s packet.left) (nativeRequest s packet.right)
  | orders {role : LedgerRole} {observer : s.Observer role} (packet : OrderPacket s observer)
      {kind : ComparisonKind} (lawfulKind : OrderKind packet.effect packet.induced kind) :
      Matching kind (nativeRequest s (OrderPacket.left s packet))
        (nativeRequest s (OrderPacket.right s packet))


/-- The two ACTUAL original observer-use receipts in a matching constructor.
They need not be equal as raw receipts; their observer and source programmes
are already fixed by the matching indices. No separate free matching graph. -/
def originalProbeUses {kind : ComparisonKind}
    {a b : AASC.SMOriginalProbeRequest.NativeRequest (protocol s)}
    (matched : Matching s operations kind a b) : Type := by
  let UseOf := fun {role : LedgerRole} {observer : s.Observer role} (recipe : Recipe s observer) =>
    s.Use observer recipe.kind recipe.address recipe.effect recipe.order
  cases matched with
  | representatives packet => exact UseOf packet.left.recipe × UseOf packet.right.recipe
  | orders packet lawfulKind =>
    exact UseOf (OrderPacket.leftRecipe s packet) × UseOf (OrderPacket.rightRecipe s packet)

def actualProbeUses {kind : ComparisonKind}
    {a b : AASC.SMOriginalProbeRequest.NativeRequest (protocol s)}
    (matched : Matching s operations kind a b) : originalProbeUses s operations matched := by
  cases matched with
  | representatives packet => exact ⟨packet.left.recipe.use,packet.right.recipe.use⟩
  | orders packet lawfulKind => exact ⟨packet.leftUse,packet.rightUse⟩

/-- The quotient conclusion compares the actual two raw test-program outputs.
For a loop pair the right programme has ALREADY applied the original induced
loop witness. This does not equate the initial witness with its loop response. -/
def witnessAgreement {kind : ComparisonKind}
    {a b : AASC.SMOriginalProbeRequest.NativeRequest (protocol s)}
    (matched : Matching s operations kind a b)
    (left : (protocol s).BoundaryAnswer a.role a.query)
    (right : (protocol s).BoundaryAnswer b.role b.query) : Prop := by
  cases matched with
  | representatives packet => exact (profileEq s _).r left right
  | orders packet lawfulKind => exact (profileEq s _).r left right

def nativeAuthority (a : AASC.SMOriginalProbeRequest.NativeRequest (protocol s)) : Type :=
  RawAuthority s a.query.2 a.domain.value a.domain.original

/-- Original per-invocation action/extraction/authority/persistence. Protocol
is computed above; no canonical J or native quotient appears in this type. -/
structure NativeObservation (a : AASC.SMOriginalProbeRequest.NativeRequest (protocol s)) where
  authority : nativeAuthority s a
  result : ClassifiedResult R ((protocol s).target a.input a.role a.query a.domain)
    ((protocol s).targetParticle a.input a.role a.query a.domain)
  action : actionGraph R ((protocol s).call a.input a.role a.query a.domain)
    a.input.response result.response
  boundary : (protocol s).BoundaryAnswer a.role a.query
  extraction : (protocol s).extraction a.input a.role a.query a.domain result boundary
  persistence : s.persistence a.input
    ⟨(protocol s).target a.input a.role a.query a.domain,
      (protocol s).targetParticle a.input a.role a.query a.domain,result.context,result.response⟩
    ⟨(protocol s).call a.input a.role a.query a.domain,action⟩

/-- Source-level COMPLETE witness-profile comparison, before any J or
native whole reader is built. This is not arbitrary cross-pair raw equality. -/
def rawProfileAgreement {kind : ComparisonKind}
    {a b : AASC.SMOriginalProbeRequest.NativeRequest (protocol s)}
    (matched : Matching s operations kind a b) : Prop := by
  cases matched with
  | representatives packet =>
    exact (profileEq s _).r
      (rawProfile s (Recipe.input s packet.left.recipe packet.left.value) _ ⟨_,packet.left.recipe⟩)
      (rawProfile s (Recipe.input s packet.right.recipe packet.right.value) _ ⟨_,packet.right.recipe⟩)
  | orders packet lawfulKind =>
    exact (profileEq s _).r
      (rawProfile s (Recipe.input s (OrderPacket.leftRecipe s packet) packet.value) _
        ⟨_,OrderPacket.leftRecipe s packet⟩)
      (rawProfile s (Recipe.input s (OrderPacket.rightRecipe s packet) packet.value) _
        ⟨_,OrderPacket.rightRecipe s packet⟩)

/-- ORIGINAL conditional AdmRep clauses on raw source test programs. These
are not proved physical laws. They retain the exact original invocation/use
hypotheses, not a total action, total test transport, J.compatible, full reader
identity, source occupancy or final Kernel/SM conclusion. -/
structure OriginalAdmissible : Prop where
  representativeLaw : ∀ {role : LedgerRole} {observer : s.Observer role}
    (packet : RepresentativePacket s operations observer)
    (_targets : AASC.SMOriginalProbeRequest.TargetAgreement (protocol s) packet.comparison)
    (_left : NativeObservation s (nativeRequest s packet.left))
    (_right : NativeObservation s (nativeRequest s packet.right)),
    (profileEq s observer).r
      (rawProfile s (Recipe.input s packet.left.recipe packet.left.value) role ⟨observer,packet.left.recipe⟩)
      (rawProfile s (Recipe.input s packet.right.recipe packet.right.value) role ⟨observer,packet.right.recipe⟩)
  redescriptionLaw : ∀ {role : LedgerRole} {observer : s.Observer role}
    (packet : OrderPacket s observer)
    (_kind : OrderKind packet.effect packet.induced .redescription)
    (_left : NativeObservation s (nativeRequest s (OrderPacket.left s packet)))
    (_right : NativeObservation s (nativeRequest s (OrderPacket.right s packet))),
    (profileEq s observer).r
      (rawProfile s (Recipe.input s (OrderPacket.leftRecipe s packet) packet.value) role
        ⟨observer,OrderPacket.leftRecipe s packet⟩)
      (rawProfile s (Recipe.input s (OrderPacket.rightRecipe s packet) packet.value) role
        ⟨observer,OrderPacket.rightRecipe s packet⟩)
  transportLaw : ∀ {role : LedgerRole} {observer : s.Observer role}
    (packet : OrderPacket s observer)
    (_kind : OrderKind packet.effect packet.induced .transport)
    (_left : NativeObservation s (nativeRequest s (OrderPacket.left s packet)))
    (_right : NativeObservation s (nativeRequest s (OrderPacket.right s packet))),
    (profileEq s observer).r
      (rawProfile s (Recipe.input s (OrderPacket.leftRecipe s packet) packet.value) role
        ⟨observer,OrderPacket.leftRecipe s packet⟩)
      (rawProfile s (Recipe.input s (OrderPacket.rightRecipe s packet) packet.value) role
        ⟨observer,OrderPacket.rightRecipe s packet⟩)
  loopLaw : ∀ {role : LedgerRole} {observer : s.Observer role}
    (packet : OrderPacket s observer)
    (_kind : OrderKind packet.effect packet.induced .loop)
    (_left : NativeObservation s (nativeRequest s (OrderPacket.left s packet)))
    (_right : NativeObservation s (nativeRequest s (OrderPacket.right s packet))),
    (profileEq s observer).r
      (rawProfile s (Recipe.input s (OrderPacket.leftRecipe s packet) packet.value) role
        ⟨observer,OrderPacket.leftRecipe s packet⟩)
      (rawProfile s (Recipe.input s (OrderPacket.rightRecipe s packet) packet.value) role
        ⟨observer,OrderPacket.rightRecipe s packet⟩)

theorem original_order_laws_compare_raw_profiles (law : OriginalAdmissible s operations)
    (packet : OrderPacket s q) {kind : ComparisonKind}
    (lawfulKind : OrderKind packet.effect packet.induced kind)
    (left : NativeObservation s (nativeRequest s (OrderPacket.left s packet)))
    (right : NativeObservation s (nativeRequest s (OrderPacket.right s packet))) :
    (profileEq s q).r
      (rawProfile s (Recipe.input s (OrderPacket.leftRecipe s packet) packet.value) r
        ⟨q,OrderPacket.leftRecipe s packet⟩)
      (rawProfile s (Recipe.input s (OrderPacket.rightRecipe s packet) packet.value) r
        ⟨q,OrderPacket.rightRecipe s packet⟩) := by
  cases kind with
  | redescription => exact law.redescriptionLaw packet lawfulKind left right
  | transition =>
    have impossible : ∀ {address : Address k} {effect : Effect (R := R) address}
        {order : ReadoutOrder effect}, OrderKind effect order .transition → False := by
      intro address effect order proof
      cases proof
    exact False.elim (impossible lawfulKind)
  | transport => exact law.transportLaw packet lawfulKind left right
  | loop => exact law.loopLaw packet lawfulKind left right

theorem original_laws_compare_raw_profiles (law : OriginalAdmissible s operations)
    {kind : ComparisonKind} {a b : AASC.SMOriginalProbeRequest.NativeRequest (protocol s)}
    (matched : Matching s operations kind a b) (left : NativeObservation s a)
    (right : NativeObservation s b) : rawProfileAgreement s operations matched := by
  cases matched with
  | representatives packet =>
    exact law.representativeLaw packet
      (AASC.SMOriginalProbeRequest.representative_targets_agree (protocol s) packet.comparison) left right
  | orders packet lawfulKind =>
    exact original_order_laws_compare_raw_profiles s operations law packet lawfulKind left right

theorem original_laws_compare_actual_programmes (law : OriginalAdmissible s operations)
    {kind : ComparisonKind} {a b : AASC.SMOriginalProbeRequest.NativeRequest (protocol s)}
    (matched : Matching s operations kind a b) (left : NativeObservation s a)
    (right : NativeObservation s b) : witnessAgreement s operations matched left.boundary right.boundary := by
  have original := original_laws_compare_raw_profiles s operations law matched left right
  cases matched with
  | representatives packet =>
    change (profileEq s _).r left.boundary right.boundary
    rw [left.extraction.complete,right.extraction.complete]
    exact original
  | orders packet lawfulKind =>
    change (profileEq s _).r left.boundary right.boundary
    rw [left.extraction.complete,right.extraction.complete]
    exact original

/-- Canonical source relations from actual original programme occurrences. All
four comparison kinds are represented; nothing populates an arbitrary old J. -/
def canonicalRelations (f : Formation y) : OriginalSourceRelations (programme (protocol s) f) where
  Domain := AASC.SMOriginalProbeRequest.FrameDomain (protocol s) f
  probeAdmission := fun _ d => nativeAuthority s d.request
  boundaryExtraction := by
    intro frame dom result _action _fixation boundary
    rcases dom with ⟨a,h⟩
    cases h
    exact (protocol s).extraction a.input a.role a.query a.domain result boundary
  particleCorrespondence := s.persistence
  inputComparison := fun kind _ _ da db => Matching s operations kind da.request db.request
  probeCorrespondence := fun _ _ _ _ _ matched => originalProbeUses s operations matched
  boundaryComparison := by
    intro kind a b da db matched _uses left right
    rcases da with ⟨ra,ha⟩
    rcases db with ⟨rb,hb⟩
    cases ha
    cases hb
    exact witnessAgreement s operations matched left right

def originalObservation (f : Formation y)
    {a : AASC.SMOriginalProbeRequest.NativeRequest (protocol s)} (v : NativeObservation s a) :
    AASC.SMA4Retention.OriginalObservation (programme (protocol s) f) (canonicalRelations s operations f) where
  frame := AASC.SMOriginalProbeRequest.nativeFrame (protocol s) f a
  domain := ⟨a,rfl⟩
  probeAuthority := v.authority
  result := v.result
  action := v.action
  boundary := v.boundary
  extraction := v.extraction
  persistence := v.persistence

section Local
variable {f : Formation y} {i : ParticleIndex k f} {e : NativeE R i}
  {role : LedgerRole} {query : (protocol s).AD role}
  (entry : ApplicationEntry (programme (protocol s) f) i e role query)

def localRequest : AASC.SMOriginalProbeRequest.NativeRequest (protocol s) :=
  ⟨inputFrame R i e,role,query,entry.domain⟩

def localObservation (authority : nativeAuthority s (localRequest s entry))
    (persistence : s.persistence (inputFrame R i e) (resultFrame (programme (protocol s) f) entry)
      (actualStep (programme (protocol s) f) entry)) : NativeObservation s (localRequest s entry) :=
  ⟨authority,entry.result,entry.action,entry.boundary,entry.extraction,persistence⟩

/-- The canonical compatible field is PROVED by cases from the original raw
programme laws. Actual authority and particle persistence remain original
per-invocation inputs; their existence is not asserted here. -/
def canonicalAdmission (law : OriginalAdmissible s operations)
    (authority : nativeAuthority s (localRequest s entry))
    (persistence : s.persistence (inputFrame R i e) (resultFrame (programme (protocol s) f) entry)
      (actualStep (programme (protocol s) f) entry)) :
    SourceAdmission (programme (protocol s) f) (canonicalRelations s operations f) entry where
  originalDomain := ⟨localRequest s entry,rfl⟩
  probeAuthority := authority
  boundaryAuthority := entry.extraction
  persistence := persistence
  compatible := by
    intro kind other matched _uses
    rcases other with ⟨frame,⟨a,h⟩,auth,result,action,boundary,extraction,standing⟩
    cases h
    exact original_laws_compare_actual_programmes s operations law matched
      (localObservation s entry authority persistence)
      ⟨auth,result,action,boundary,extraction,standing⟩

/-- Existing683 whole-reader receiving consumes the constructed source J and
its DERIVED admission; it preserves all actual counterpart occurrences. This
is conditional original A4 programme receiving, not whole K1/root acceptance. -/
theorem computed_counterpart_covariance (law : OriginalAdmissible s operations)
    (authority : nativeAuthority s (localRequest s entry))
    (persistence : s.persistence (inputFrame R i e) (resultFrame (programme (protocol s) f) entry)
      (actualStep (programme (protocol s) f) entry)) :
    let J := canonicalRelations s operations f
    let admission := canonicalAdmission s operations entry law authority persistence
    ∀ (kind : ComparisonKind) {input : SourceFrame R} {r : LedgerRole} {q : (protocol s).AD r}
      (other : Application (AASC.SMOriginalAdmittedReader.received (protocol s) f J) input r q),
      let observed := AASC.SMOriginalAdmittedReader.originalObservationAt (protocol s) f J
        (AASC.SMOriginalAdmittedReader.fromApplication (protocol s) f J other)
      ∀ (matched : J.inputComparison kind (localProbeFrame (programme (protocol s) f) entry)
          observed.frame admission.originalDomain observed.domain)
        (probes : J.probeCorrespondence kind (localProbeFrame (programme (protocol s) f) entry)
          observed.frame admission.originalDomain observed.domain matched),
        J.boundaryComparison kind (localProbeFrame (programme (protocol s) f) entry) observed.frame
          admission.originalDomain observed.domain matched probes entry.boundary other.boundary :=
  AASC.SMOriginalAdmittedReader.original_admission_covers_every_computed_counterpart
    (protocol s) f (canonicalRelations s operations f)
    (canonicalAdmission s operations entry law authority persistence)

end Local
end AASC.SMOriginalProbeFactory
