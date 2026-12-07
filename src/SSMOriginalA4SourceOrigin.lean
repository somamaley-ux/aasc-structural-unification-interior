import SSMOriginalSR4Ancestry

/-! Original A4 operational graph -> original boundary answer -> native reader.
Original partial response actions and SAME-result chi extraction are source
primitives. Invocation below is the COMPLETE graph of their actual receipts,
not an independent opaque callback annotated by a call token. Original whole
answer/status encoding and its OPERATION-LEVEL fidelity are upstream inputs;
these mention no native Q, standing or Kwit. Native answers/comparison remain
ORIGINAL RawAnswer/answerEq; no receipt-set equality or new graph equivalence.
Full AD is unchanged. No active-result selector, all-active premise, finite AD
grammar, unconditional R existence or fullSR4/Kwit/Kquot conclusion occurs. -/
namespace AASC.SMA4Origin
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMAbelianAction AASC.SMAuthoritativeRatio AASC.SMAuthoritativeNormalization
  AASC.SMResidualRatio AASC.SMSourceChargeInput
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D} {k : OriginalParticleInputs y}
  {f : Formation y}

def localDomain (i : ParticleIndex k f) : y.roles.Domain := f.1.region i.1
def localParticle (i : ParticleIndex k f) : k.ParticleClass (localDomain i) := i.2.1

/-- Native classified boundary data. A RESULT may carry these data under its
actual source extraction graph; no total E->presentation realizer is assumed. -/
structure ClassifiedContext (k : OriginalParticleInputs y) (U : y.roles.Domain)
    (pi : k.ParticleClass U) where
  carrier : y.roles.fieldCarrier U
  state : k.State U carrier
  particle : y.roles.particle U
  classification : y.roles.classification U
  standing : y.roles.standing U
  boundary : y.roles.boundary U
  classifies : k.Classifies U particle carrier state classification standing pi

def actualOrigin (i : ParticleIndex k f) : ClassifiedContext k (localDomain i) (localParticle i) where
  carrier := (formationKappa k f i.1).carrier
  state := (formationKappa k f i.1).state
  particle := (y.localData _ (f.2.presentation i.1)).particle
  classification := (formationKappa k f i.1).classification
  standing := (formationKappa k f i.1).status
  boundary := (y.localData _ (f.2.presentation i.1)).boundary
  classifies := i.2.2

structure TransportCall (y : OriginalYD I D) (U : y.roles.Domain) where
  target : y.roles.Domain
  interface : y.a1.Interface U target
  continuation : y.roles.continuation U target
  interfaceSupported : y.a1.supports interface continuation
  transition : y.roles.transition U target
  comparison : y.roles.comparison U target
  comparisonSupported : y.comparisonSupport U target interface continuation transition comparison

/-- Per-application actual native source operations, NOT an AD grammar.
OriginalTest retains the original whole other/composite test objects. -/
inductive Call (Test : (U : y.roles.Domain) → (pi : k.ParticleClass U) →
    ClassifiedContext k U pi → (V : y.roles.Domain) → k.ParticleClass V → Type)
    (U : y.roles.Domain) (pi : k.ParticleClass U) (ctx : ClassifiedContext k U pi) :
    (V : y.roles.Domain) → k.ParticleClass V → Type where
  | transition : {V : y.roles.Domain} → {pj : k.ParticleClass V} →
      (p : y.a1.Presentation U) → (q : y.a1.Presentation V) →
      A1SourceArrow y.a1 U V p q → Call Test U pi ctx V pj
  | transport : (c : TransportCall y U) → (pj : k.ParticleClass c.target) →
      Call Test U pi ctx c.target pj
  | loop : A3StandingResidue y U → Call Test U pi ctx U pi
  | sourceTest : {V : y.roles.Domain} → {pj : k.ParticleClass V} →
      Test U pi ctx V pj → Call Test U pi ctx V pj

/-- The original pre-linear R partial action/test graphs. An action result is
never inferred merely from membership in AD or from a coordinate equality. -/
structure ResponseGraphs (k : OriginalParticleInputs y) where
  E : (U : y.roles.Domain) → k.ParticleClass U → Type
  OriginalTest : (U : y.roles.Domain) → (pi : k.ParticleClass U) →
    ClassifiedContext k U pi → (V : y.roles.Domain) → k.ParticleClass V → Type
  ActG : {U V : y.roles.Domain} → (pi : k.ParticleClass U) → (pj : k.ParticleClass V) →
    ClassifiedContext k U pi → (p : y.a1.Presentation U) → (q : y.a1.Presentation V) →
    A1SourceArrow y.a1 U V p q → E U pi → E V pj → Type
  ActTransport : {U : y.roles.Domain} → (pi : k.ParticleClass U) → ClassifiedContext k U pi →
    (c : TransportCall y U) → (pj : k.ParticleClass c.target) → E U pi → E c.target pj → Type
  ActOmega : {U : y.roles.Domain} → (pi : k.ParticleClass U) → ClassifiedContext k U pi →
    A3StandingResidue y U → E U pi → E U pi → Type
  ActTest : {U V : y.roles.Domain} → (pi : k.ParticleClass U) → (pj : k.ParticleClass V) →
    (ctx : ClassifiedContext k U pi) → OriginalTest U pi ctx V pj → E U pi → E V pj → Type

variable (R : ResponseGraphs k)

def actionGraph {U V : y.roles.Domain} {pi : k.ParticleClass U} {pj : k.ParticleClass V}
    {ctx : ClassifiedContext k U pi} (call : Call R.OriginalTest U pi ctx V pj)
    (input : R.E U pi) (output : R.E V pj) : Type :=
  match call with
  | .transition p q g => R.ActG pi pj ctx p q g input output
  | .transport c j => R.ActTransport pi ctx c j input output
  | .loop w => R.ActOmega pi ctx w input output
  | .sourceTest t => R.ActTest pi pj ctx t input output

structure ClassifiedResult (U : y.roles.Domain) (pi : k.ParticleClass U) where
  response : R.E U pi
  context : ClassifiedContext k U pi

abbrev NativeE (i : ParticleIndex k f) := R.E (localDomain i) (localParticle i)

/-- Source programme before native quotient/q. Full original AD, original raw
answers/Eq and original boundary/status support operations are unchanged.
The original support congruence is quotient discipline on SOURCE answers, not
an assumed native standing or coordinate square. StatusGraph is original data;
we create no success/failure classifier or selected result. -/
structure Programme (R : ResponseGraphs k) (f : Formation y) where
  sourceLedger : y.roles.charge y.target
  sameSource : sourceLedger = y.anchors.charge
  AD : LedgerRole → Type
  BoundaryAnswer : (r : LedgerRole) → AD r → Type
  boundaryEq : (r : LedgerRole) → (a : AD r) → Setoid (BoundaryAnswer r a)
  Status : (r : LedgerRole) → AD r → Type
  statusEq : (r : LedgerRole) → (a : AD r) → Setoid (Status r a)
  RawAnswer : (r : LedgerRole) → AD r → Type
  answerEq : (r : LedgerRole) → (a : AD r) → Setoid (RawAnswer r a)
  supportsBoundary : (r : LedgerRole) → (a : AD r) → RawAnswer r a → BoundaryAnswer r a → Prop
  supportsStatus : (r : LedgerRole) → (a : AD r) → RawAnswer r a → Status r a → Prop
  boundarySupportStable : ∀ r a x z, (answerEq r a).r x z → ∀ b,
    supportsBoundary r a x b ↔ supportsBoundary r a z b
  statusSupportStable : ∀ r a x z, (answerEq r a).r x z → ∀ b,
    supportsStatus r a x b ↔ supportsStatus r a z b
  Domain : (i : ParticleIndex k f) → NativeE R i → (r : LedgerRole) → AD r → Type
  target : ∀ i e r a, Domain i e r a → y.roles.Domain
  targetParticle : ∀ i e r a (d : Domain i e r a), k.ParticleClass (target i e r a d)
  call : ∀ i e r a (d : Domain i e r a),
    Call R.OriginalTest (localDomain i) (localParticle i) (actualOrigin i)
      (target i e r a d) (targetParticle i e r a d)
  boundaryExtraction : ∀ i e r a (d : Domain i e r a),
    ClassifiedResult R (target i e r a d) (targetParticle i e r a d) → BoundaryAnswer r a → Type
  StatusGraph : (i : ParticleIndex k f) → NativeE R i → (r : LedgerRole) → (a : AD r) → Status r a → Type

variable {R} (p : Programme R f)

/-- EVERY source application result carries its ACTUAL source action receipt
and the chi/boundary extraction receipt for the SAME classified result. -/
structure ApplicationEntry (i : ParticleIndex k f) (e : NativeE R i)
    (r : LedgerRole) (a : p.AD r) where
  domain : p.Domain i e r a
  result : ClassifiedResult R (p.target i e r a domain) (p.targetParticle i e r a domain)
  action : actionGraph R (p.call i e r a domain) e result.response
  boundary : p.BoundaryAnswer r a
  extraction : p.boundaryExtraction i e r a domain result boundary

structure StatusEntry (i : ParticleIndex k f) (e : NativeE R i)
    (r : LedgerRole) (a : p.AD r) where
  status : p.Status r a
  witness : p.StatusGraph i e r a status

/-- Canonical original invocation = ALL application/status receipts. These
Type-valued complete graphs are not raw answers and are not compared by raw
receipt-set equality. No entry or application is selected. -/
def invocationGraph (i : ParticleIndex k f) (e : NativeE R i) (r : LedgerRole) (a : p.AD r) :=
  (ApplicationEntry p i e r a,StatusEntry p i e r a)

/-- Original WHOLE boundary-answer encoding with OPERATION-LEVEL fidelity.
It mentions only original source application/result/extraction/status graphs
and original answers. No native family, Q, standing, Kwit or SR4 object occurs.
Original whole-answer availability is received as source output; it does NOT
assert an active application or select an outcome from a partial graph. -/
structure WholeReply (i : ParticleIndex k f) (e : NativeE R i)
    (r : LedgerRole) (a : p.AD r) where
  value : p.RawAnswer r a
  boundaryFidelity : ∀ b, p.supportsBoundary r a value b ↔
    Nonempty (Σ w : ApplicationEntry p i e r a, PLift ((p.boundaryEq r a).r w.boundary b))
  statusFidelity : ∀ b, p.supportsStatus r a value b ↔
    Nonempty (Σ w : StatusEntry p i e r a, PLift ((p.statusEq r a).r w.status b))

structure OriginalOutput (p : Programme R f) where
  wholeReply : ∀ i e r a, WholeReply p i e r a

variable (out : OriginalOutput p)

def originalRead (i : ParticleIndex k f) (e : NativeE R i) (r : LedgerRole) (a : p.AD r) :=
  (out.wholeReply i e r a).value

def responseFamily : OriginalResponseFamily k f where
  sourceLedger := p.sourceLedger
  sameSource := p.sameSource
  E := NativeE R
  Query := p.AD
  Answer := p.RawAnswer
  answerEq := p.answerEq
  W_R := originalRead p out

def responseSource : OriginalResponseSource y := originalResponse (responseFamily p out)
abbrev RawResponse (R : ResponseGraphs k) := Σ i : ParticleIndex k f, NativeE R i

def sourceWitnessEq (x z : RawResponse (f := f) R) : Prop :=
  ∀ r a, (p.answerEq r a).r (originalRead p out x.1 x.2 r a) (originalRead p out z.1 z.2 r a)

def sourceCharge (x : RawResponse (f := f) R) := chargeClass (responseSource p out).chargeSite x

theorem native_query_family_is_exact_original_AD : (responseFamily p out).Query = p.AD := rfl

theorem native_charge_equality_iff_original_full_AD (x z : RawResponse (f := f) R) :
    sourceCharge p out x = sourceCharge p out z ↔ sourceWitnessEq p out x z :=
  source_charge_class_exact (responseSource p out).chargeSite x z

theorem actual_application_result_is_reported
    {i : ParticleIndex k f} {e : NativeE R i} {r : LedgerRole} {a : p.AD r}
    (entry : ApplicationEntry p i e r a) :
    p.supportsBoundary r a (originalRead p out i e r a) entry.boundary :=
  ((out.wholeReply i e r a).boundaryFidelity entry.boundary).mpr
    ⟨⟨entry,⟨(p.boundaryEq r a).refl entry.boundary⟩⟩⟩

theorem actual_status_is_preserved
    {i : ParticleIndex k f} {e : NativeE R i} {r : LedgerRole} {a : p.AD r}
    (entry : StatusEntry p i e r a) :
    p.supportsStatus r a (originalRead p out i e r a) entry.status :=
  ((out.wholeReply i e r a).statusFidelity entry.status).mpr
    ⟨⟨entry,⟨(p.statusEq r a).refl entry.status⟩⟩⟩

theorem coordinate_reply_is_original_whole_answer
    (Q : ChargeCoordinate (responseSource p out).chargeSite) (x : RawResponse (f := f) R)
    (r : LedgerRole) (a : p.AD r) :
    Q.read (Q.Q (sourceCharge p out x)) r a = Quotient.mk (p.answerEq r a) (originalRead p out x.1 x.2 r a) :=
  (Q.readback (sourceCharge p out x) r a).trans
    (source_charge_readback (responseSource p out).chargeSite x r a)

/-- Quotient discipline of the ORIGINAL answer support, not a new graph Eq. -/
def boundaryReadClass (r : LedgerRole) (a : p.AD r) (b : p.BoundaryAnswer r a) :
    Quotient (p.answerEq r a) → Prop :=
  Quotient.lift (fun x => p.supportsBoundary r a x b)
    (fun x z h => propext (p.boundarySupportStable r a x z h b))

theorem coordinate_reports_actual_source_result
    (Q : ChargeCoordinate (responseSource p out).chargeSite)
    {i : ParticleIndex k f} {e : NativeE R i} {r : LedgerRole} {a : p.AD r}
    (entry : ApplicationEntry p i e r a) :
    boundaryReadClass p r a entry.boundary (Q.read (Q.Q (sourceCharge p out ⟨i,e⟩)) r a) := by
  rw [coordinate_reply_is_original_whole_answer]
  exact actual_application_result_is_reported p out entry

/-- Source specialization before Modules/q; no old opaque qualification is
transported. The original formation/particle/reduction frame is unchanged. -/
def sourcePreparation (d : OriginalPreparation y) {R : ResponseGraphs d.particles}
    (p : Programme R d.formation) (out : OriginalOutput p) : OriginalPreparation y :=
  { d with responses := responseFamily p out }

section ActualPoint
variable {d : OriginalPreparation y} {R : ResponseGraphs d.particles}
  (p : Programme R d.formation) (out : OriginalOutput p)
  {P : OriginalProgramme (sourcePreparation d p out)} {Z : Type}
  {S : OriginalRedChSignature (sourcePreparation d p out) P}
  {o : OtherResidualCarriers (sourcePreparation d p out) Z}
  {V : OriginalFullV (sourcePreparation d p out) Z (sourceCarriers S o)}
  {a : OriginalModuleInputs (source (sourcePreparation d p out))}
  {c : OriginalCoreInputs (modules V a)} {n : OriginalNativeProgramme V a c}
  {g : OriginalQualifications (modules V a)}
  (rest : OriginalChargeRest (modules V a).chargeSite) [Monoid rest.Q.Carrier]
  (baseCoupling : rest.Q.Carrier)

theorem actual_574_point_reply_is_original_action_graph_answer
    (q : QualifiedSource (g := g) rest baseCoupling (programme n))
    (feature : SourceFeature (receivePoint q)) (operand : SourceOperand feature)
    (r : LedgerRole) (probe : p.AD r) :
    (AASC.SR4Ancestry.candidate rest baseCoupling (programme n) q).C.Q.read
      ((AASC.SR4Ancestry.candidate rest baseCoupling (programme n) q).C.Q.Q
        (responseChargeClass (receivePoint q) (operandUse feature operand).response)) r probe =
      Quotient.mk (p.answerEq r probe)
        (originalRead p out (operandUse feature operand).response.index
          (operandUse feature operand).response.original r probe) :=
  coordinate_reply_is_original_whole_answer p out (receivePoint q).parent.val.C.val.Q
    ⟨(operandUse feature operand).response.index,(operandUse feature operand).response.original⟩ r probe

theorem actual_PSM3_reply_matches_original_action_graph_answer
    (q : QualifiedSource (g := g) rest baseCoupling (programme n))
    (feature : SourceFeature (receivePoint q)) (operand : SourceOperand feature)
    (r : LedgerRole) (probe : p.AD r) :
    Quotient.mk (p.answerEq r probe)
      ((modules V a).responseChargeRead (receivePoint q).parent.val.A.val
        (operandUse feature operand).response r probe) =
      Quotient.mk (p.answerEq r probe)
        (originalRead p out (operandUse feature operand).response.index
          (operandUse feature operand).response.original r probe) :=
  (AASC.SR4Ancestry.assembled_operand_keeps_original_representation_readback
    rest baseCoupling (programme n) q feature operand r probe).symm.trans
      (actual_574_point_reply_is_original_action_graph_answer p out rest baseCoupling q feature operand r probe)

/-- An ACTUAL domain/result/action/extraction entry is consumed at the same
qualified point, and its source boundary observation survives the native Q view. -/
theorem actual_point_reports_same_classified_application
    (q : QualifiedSource (g := g) rest baseCoupling (programme n))
    (feature : SourceFeature (receivePoint q)) (operand : SourceOperand feature)
    (r : LedgerRole) (probe : p.AD r)
    (entry : ApplicationEntry p (operandUse feature operand).response.index
      (operandUse feature operand).response.original r probe) :
    boundaryReadClass p r probe entry.boundary
      ((AASC.SR4Ancestry.candidate rest baseCoupling (programme n) q).C.Q.read
        ((AASC.SR4Ancestry.candidate rest baseCoupling (programme n) q).C.Q.Q
          (responseChargeClass (receivePoint q) (operandUse feature operand).response)) r probe) :=
  coordinate_reports_actual_source_result p out (receivePoint q).parent.val.C.val.Q entry

end ActualPoint
end AASC.SMA4Origin
