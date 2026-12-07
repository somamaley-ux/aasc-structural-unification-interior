import SSMNativeA6Incidence

/-! A4 Def4.6 whole witness reply constructed from original partial receipts.
The original full AD, domain/action/extraction/status protocol is conditional
source data. No whole answer callback, selected outcome or finished comparison
equation is received. The canonical source profile is computed at actual
classified frames, including actual result frames outside the input formation.
Native domain/history/alpha receipts remain in their original objects; profile
equality does not identify them. This is a source-witness reader, not independent
bare-V algebraic action/readback, physical authority, full RedRep or Mraw. -/
namespace AASC.SMWholeSourceReader
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMSourceChargeInput
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}

/-- Original source operations on actual classified frames. Source qualification
supplies the physical/full-AD interpretation; this signature does not prove it.
There is no RawAnswer, wholeReply, native standing or final square field. -/
structure Protocol (R : ResponseGraphs k) where
  AD : LedgerRole → Type
  BoundaryAnswer : (r : LedgerRole) → AD r → Type
  boundaryEq : (r : LedgerRole) → (q : AD r) → Setoid (BoundaryAnswer r q)
  Status : (r : LedgerRole) → AD r → Type
  statusEq : (r : LedgerRole) → (q : AD r) → Setoid (Status r q)
  Domain : SourceFrame R → (r : LedgerRole) → AD r → Type
  target : ∀ s r q, Domain s r q → y.roles.Domain
  targetParticle : ∀ s r q (d : Domain s r q), k.ParticleClass (target s r q d)
  call : ∀ s r q (d : Domain s r q),
    Call R.OriginalTest s.region s.particle s.context (target s r q d) (targetParticle s r q d)
  extraction : ∀ s r q (d : Domain s r q),
    ClassifiedResult R (target s r q d) (targetParticle s r q d) → BoundaryAnswer r q → Type
  StatusGraph : SourceFrame R → (r : LedgerRole) → (q : AD r) → Status r q → Type

variable (p : Protocol R)

/-- Whole native receipts are retained outside the witness quotient. -/
structure Application (s : SourceFrame R) (r : LedgerRole) (q : p.AD r) where
  domain : p.Domain s r q
  result : ClassifiedResult R (p.target s r q domain) (p.targetParticle s r q domain)
  action : actionGraph R (p.call s r q domain) s.response result.response
  boundary : p.BoundaryAnswer r q
  extraction : p.extraction s r q domain result boundary

structure StatusReceipt (s : SourceFrame R) (r : LedgerRole) (q : p.AD r) where
  status : p.Status r q
  witness : p.StatusGraph s r q status

/-- The original answer quotient is used in support, never raw receipt equality. -/
structure Reply (r : LedgerRole) (q : p.AD r) where
  boundary : p.BoundaryAnswer r q → Prop
  status : p.Status r q → Prop

def replyEq (r : LedgerRole) (q : p.AD r) : Setoid (Reply p r q) where
  r := fun a b => (∀ x, a.boundary x ↔ b.boundary x) ∧ (∀ x, a.status x ↔ b.status x)
  iseqv := ⟨fun _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩,
    fun h => ⟨fun x => (h.1 x).symm, fun x => (h.2 x).symm⟩,
    fun h g => ⟨fun x => (h.1 x).trans (g.1 x), fun x => (h.2 x).trans (g.2 x)⟩⟩

def read (s : SourceFrame R) (r : LedgerRole) (q : p.AD r) : Reply p r q where
  boundary := fun b => Nonempty (Σ a : Application p s r q, PLift ((p.boundaryEq r q).r a.boundary b))
  status := fun b => Nonempty (Σ a : StatusReceipt p s r q, PLift ((p.statusEq r q).r a.status b))

theorem boundary_support_respects_original_quotient (s : SourceFrame R)
    (r : LedgerRole) (q : p.AD r) (b c : p.BoundaryAnswer r q)
    (h : (p.boundaryEq r q).r b c) :
    (read p s r q).boundary b ↔ (read p s r q).boundary c := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, ⟨(p.boundaryEq r q).trans ha.down h⟩⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, ⟨(p.boundaryEq r q).trans ha.down ((p.boundaryEq r q).symm h)⟩⟩

theorem status_support_respects_original_quotient (s : SourceFrame R)
    (r : LedgerRole) (q : p.AD r) (b c : p.Status r q)
    (h : (p.statusEq r q).r b c) :
    (read p s r q).status b ↔ (read p s r q).status c := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, ⟨(p.statusEq r q).trans ha.down h⟩⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, ⟨(p.statusEq r q).trans ha.down ((p.statusEq r q).symm h)⟩⟩

/-- Literal restriction of the same original operations to a formation. -/
def programme (f : Formation y) : Programme R f where
  sourceLedger := y.anchors.charge
  sameSource := rfl
  AD := p.AD
  BoundaryAnswer := p.BoundaryAnswer
  boundaryEq := p.boundaryEq
  Status := p.Status
  statusEq := p.statusEq
  RawAnswer := Reply p
  answerEq := replyEq p
  supportsBoundary := fun _ _ a => a.boundary
  supportsStatus := fun _ _ a => a.status
  boundarySupportStable := fun _ _ _ _ h => h.1
  statusSupportStable := fun _ _ _ _ h => h.2
  Domain := fun i e => p.Domain (inputFrame R i e)
  target := fun i e => p.target (inputFrame R i e)
  targetParticle := fun i e => p.targetParticle (inputFrame R i e)
  call := fun i e => p.call (inputFrame R i e)
  boundaryExtraction := fun i e => p.extraction (inputFrame R i e)
  StatusGraph := fun i e => p.StatusGraph (inputFrame R i e)

def fromApplication {f : Formation y} {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} (a : Application p (inputFrame R i e) r q) :
    ApplicationEntry (programme p f) i e r q :=
  ⟨a.domain, a.result, a.action, a.boundary, a.extraction⟩

def toApplication {f : Formation y} {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} (a : ApplicationEntry (programme p f) i e r q) :
    Application p (inputFrame R i e) r q :=
  ⟨a.domain, a.result, a.action, a.boundary, a.extraction⟩

def fromStatus {f : Formation y} {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} (a : StatusReceipt p (inputFrame R i e) r q) :
    StatusEntry (programme p f) i e r q := ⟨a.status, a.witness⟩

def toStatus {f : Formation y} {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} (a : StatusEntry (programme p f) i e r q) :
    StatusReceipt p (inputFrame R i e) r q := ⟨a.status, a.witness⟩

/-- WholeReply is PRODUCED from all actual fibers, not a supplied callback. -/
def output (f : Formation y) : OriginalOutput (programme p f) where
  wholeReply := fun i e r q => {
    value := read p (inputFrame R i e) r q
    boundaryFidelity := fun _ => ⟨fun ⟨a,h⟩ => ⟨fromApplication p a,h⟩,
      fun ⟨a,h⟩ => ⟨toApplication p a,h⟩⟩
    statusFidelity := fun _ => ⟨fun ⟨a,h⟩ => ⟨fromStatus p a,h⟩,
      fun ⟨a,h⟩ => ⟨toStatus p a,h⟩⟩ }

theorem constructed_output_is_computed_from_full_source {f : Formation y}
    (i : ParticleIndex k f) (e : NativeE R i) (r : LedgerRole) (q : p.AD r) :
    originalRead (programme p f) (output p f) i e r q = read p (inputFrame R i e) r q := rfl

theorem receiving_keeps_entire_application {f : Formation y}
    {i : ParticleIndex k f} {e : NativeE R i} {r : LedgerRole} {q : p.AD r}
    (a : Application p (inputFrame R i e) r q) :
    toApplication p (fromApplication p a) = a := rfl

theorem receiving_keeps_entire_status {f : Formation y}
    {i : ParticleIndex k f} {e : NativeE R i} {r : LedgerRole} {q : p.AD r}
    (a : StatusReceipt p (inputFrame R i e) r q) :
    toStatus p (fromStatus p a) = a := rfl

theorem actual_source_boundary_is_reported (s : SourceFrame R) (r : LedgerRole)
    (q : p.AD r) (a : Application p s r q) : (read p s r q).boundary a.boundary :=
  ⟨a, ⟨(p.boundaryEq r q).refl _⟩⟩

theorem actual_source_status_is_reported (s : SourceFrame R) (r : LedgerRole)
    (q : p.AD r) (a : StatusReceipt p s r q) : (read p s r q).status a.status :=
  ⟨a, ⟨(p.statusEq r q).refl _⟩⟩

/-- Existing native charge-coordinate receiving consumes the COMPUTED whole
source reply, not a newly supplied callback or a selected application. -/
theorem source_coordinate_reads_complete_computed_reply {f : Formation y}
    (Q : ChargeCoordinate (responseSource (programme p f) (output p f)).chargeSite)
    (i : ParticleIndex k f) (e : NativeE R i) (r : LedgerRole) (q : p.AD r) :
    Q.read (Q.Q (sourceCharge (programme p f) (output p f) ⟨i,e⟩)) r q =
      Quotient.mk (replyEq p r q) (read p (inputFrame R i e) r q) :=
  coordinate_reply_is_original_whole_answer (programme p f) (output p f) Q ⟨i,e⟩ r q

variable (G : NativeFamily (programme p))

/-- ACTUAL result frame, with no target-in-formation or E-preparation choice. -/
def outputFrame (rep : NativeRep G) : SourceFrame R := resultFrame (programme p rep.formation) rep.entry

def outputRead (rep : NativeRep G) (r : LedgerRole) (q : p.AD r) : Reply p r q :=
  read p (outputFrame p G rep) r q

def sourceWitnessPort : AASC.SMWholeResidualClass.Port (NativeRep G) where
  Probe := Σ r, p.AD r
  Answer := fun q => Reply p q.1 q.2
  answerEq := fun q => replyEq p q.1 q.2
  read := fun rep q => outputRead p G rep q.1 q.2

theorem output_reader_covers_all_original_queries (rep : NativeRep G)
    (r : LedgerRole) (q : p.AD r) :
    (sourceWitnessPort p G).read rep ⟨r,q⟩ = read p (outputFrame p G rep) r q := rfl

theorem output_reader_reports_actual_operation (rep : NativeRep G)
    (r : LedgerRole) (q : p.AD r) (a : Application p (outputFrame p G rep) r q) :
    (outputRead p G rep r q).boundary a.boundary := actual_source_boundary_is_reported p _ _ _ a

theorem output_reader_retains_status_without_active_result (rep : NativeRep G)
    (r : LedgerRole) (q : p.AD r) (a : StatusReceipt p (outputFrame p G rep) r q) :
    (outputRead p G rep r q).status a.status := actual_source_status_is_reported p _ _ _ a

/-- Type-valued original output alpha receipt is retained by the read object.
This is not a comparison law or a derivation of bare-V factorization. -/
def retainedOutputRealization (rep : NativeRep G) :
    G.alpha rep.algebra (embedSite (programme p) rep.formation (resultSite rep.entry))
      rep.entry.result.response rep.outputRealized := rep.outputRealization

end AASC.SMWholeSourceReader
