import Init

/-! A5 Defs 5.1–5.8, Thm 10.1: a conditional realization of the
original endpoint comparison interface. All types/observers below are the
original source scope, fixed independently. They are not constructed physical
inhabitants. The source standing equivalence is its complete observer kernel;
no global finiteness, decidability, numerical zero, inverse or group is used.
The endpoint pair realizes neutrality/distinguishability; it is not asserted
to equal an unspecified source LedCmp carrier. -/
namespace AASC.SMA5
set_option autoImplicit false

inductive LedgerRole where
  | fieldCarrier | particle | representation | charge | quotient
  | transport | loop | boundary | classification | standing

universe u v w x
variable {Ledger : Type u} {Query : LedgerRole → Type v}
variable {Answer : (r : LedgerRole) → Query r → Type w}

def StandingEq (observe : Ledger → (r : LedgerRole) → (q : Query r) → Answer r q)
    (a b : Ledger) : Prop := ∀ r q, observe a r q = observe b r q

def standingSetoid (observe : Ledger → (r : LedgerRole) → (q : Query r) → Answer r q) :
    Setoid Ledger where
  r := StandingEq observe
  iseqv := ⟨fun _ _ _ => rfl, fun h r q => (h r q).symm,
    fun h k r q => (h r q).trans (k r q)⟩

abbrev StandingClass (observe : Ledger → (r : LedgerRole) → (q : Query r) → Answer r q) :=
  Quotient (standingSetoid observe)

def standingClass (observe : Ledger → (r : LedgerRole) → (q : Query r) → Answer r q)
    (a : Ledger) : StandingClass observe := Quotient.mk _ a

theorem standing_class_eq_iff
    (observe : Ledger → (r : LedgerRole) → (q : Query r) → Answer r q) (a b : Ledger) :
    standingClass observe a = standingClass observe b ↔ StandingEq observe a b :=
by
  constructor
  · intro h
    exact @Quotient.exact Ledger (standingSetoid observe) a b h
  · intro h
    exact @Quotient.sound Ledger (standingSetoid observe) a b h

def standingRead (observe : Ledger → (r : LedgerRole) → (q : Query r) → Answer r q)
    (r : LedgerRole) (q : Query r) : StandingClass observe → Answer r q :=
  Quotient.lift (fun a => observe a r q) (fun _ _ h => h r q)

theorem standing_read_retains_every_original_answer
    (observe : Ledger → (r : LedgerRole) → (q : Query r) → Answer r q)
    (a : Ledger) (r : LedgerRole) (q : Query r) :
    standingRead observe r q (standingClass observe a) = observe a r q := rfl

/-- A test is an original finite witness-bearing continuation test, not a
finite or decidable universe of all tests. Assembly/gauge types retain that
same test index; no selectors choose assemblies or gauge witnesses. -/
structure Probe (Test : Type x) (Assembly : Test → Type u)
    (Gauge : (t : Test) → Assembly t → Assembly t → Prop) where
  test : Test
  left : Assembly test
  right : Assembly test
  related : Gauge test left right

variable {Test : Type x} {Assembly : Test → Type u}
variable {Gauge : (t : Test) → Assembly t → Assembly t → Prop}

def endpointComparison
    (observe : Ledger → (r : LedgerRole) → (q : Query r) → Answer r q)
    (ledger : (t : Test) → Assembly t → Ledger) (p : Probe Test Assembly Gauge) :
    StandingClass observe × StandingClass observe :=
  (standingClass observe (ledger p.test p.left),
   standingClass observe (ledger p.test p.right))

def Neutral
    (observe : Ledger → (r : LedgerRole) → (q : Query r) → Answer r q)
    (ledger : (t : Test) → Assembly t → Ledger) (p : Probe Test Assembly Gauge) : Prop :=
  (endpointComparison observe ledger p).1 = (endpointComparison observe ledger p).2

theorem neutral_iff_original_standing_agrees
    (observe : Ledger → (r : LedgerRole) → (q : Query r) → Answer r q)
    (ledger : (t : Test) → Assembly t → Ledger) (p : Probe Test Assembly Gauge) :
    Neutral observe ledger p ↔
      StandingEq observe (ledger p.test p.left) (ledger p.test p.right) :=
  standing_class_eq_iff observe _ _

/-- Primitive source gauge standing preserves original observations;
no anomaly-neutrality conclusion or finished SR object is an input. -/
def GaugeAdmissible
    (observe : Ledger → (r : LedgerRole) → (q : Query r) → Answer r q)
    (ledger : (t : Test) → Assembly t → Ledger) : Prop :=
  ∀ t a b, Gauge t a b → StandingEq observe (ledger t a) (ledger t b)

theorem admitted_gauge_standing_derives_cancellation
    (observe : Ledger → (r : LedgerRole) → (q : Query r) → Answer r q)
    (ledger : (t : Test) → Assembly t → Ledger)
    (admitted : GaugeAdmissible (Gauge := Gauge) observe ledger) :
    ∀ p : Probe Test Assembly Gauge, Neutral observe ledger p := by
  intro p
  exact (neutral_iff_original_standing_agrees observe ledger p).mpr
    (admitted p.test p.left p.right p.related)

theorem nonneutral_probe_refutes_same_domain_admission
    (observe : Ledger → (r : LedgerRole) → (q : Query r) → Answer r q)
    (ledger : (t : Test) → Assembly t → Ledger)
    (p : Probe Test Assembly Gauge) (failure : ¬ Neutral observe ledger p) :
    ¬ GaugeAdmissible (Gauge := Gauge) observe ledger := by
  intro admitted
  exact failure (admitted_gauge_standing_derives_cancellation observe ledger admitted p)



/-! Original A5 native signature. Component types are source-owned, indexed by
local domain. Their values are retained, not generated by a free product
inhabitance assumption. Graph slots are finite admitted incidences; no
continuation between every pair of local domains is required. -/
structure TargetContext where
  Domain : Type
  fieldCarrier : Domain → Type
  particle : Domain → Type
  representation : Domain → Type
  charge : Domain → Type
  quotient : Domain → Type
  transport : Domain → Type
  loop : Domain → Type
  boundary : Domain → Type
  classification : Domain → Type
  standing : Domain → Type
  continuation : Domain → Domain → Type
  transition : Domain → Domain → Type
  comparison : Domain → Domain → Type
  tripleLoop : Domain → Domain → Domain → Type

structure SourceLedger (c : TargetContext) (d : c.Domain) where
  fieldCarrier : c.fieldCarrier d
  particle : c.particle d
  representation : c.representation d
  charge : c.charge d
  quotient : c.quotient d
  transport : c.transport d
  loop : c.loop d
  boundary : c.boundary d
  classification : c.classification d
  standing : c.standing d

structure ContinuationTest (c : TargetContext) where
  localCount : Nat
  localDomain : Fin localCount → c.Domain
  localLedger : (i : Fin localCount) → SourceLedger c (localDomain i)
  edgeCount : Nat
  start : Fin edgeCount → Fin localCount
  finish : Fin edgeCount → Fin localCount
  continuation : (e : Fin edgeCount) →
    c.continuation (localDomain (start e)) (localDomain (finish e))
  transition : (e : Fin edgeCount) →
    c.transition (localDomain (start e)) (localDomain (finish e))
  comparison : (e : Fin edgeCount) →
    c.comparison (localDomain (start e)) (localDomain (finish e))
  loopCount : Nat
  loopFirst : Fin loopCount → Fin localCount
  loopMiddle : Fin loopCount → Fin localCount
  loopLast : Fin loopCount → Fin localCount
  loopWitness : (e : Fin loopCount) → c.tripleLoop
    (localDomain (loopFirst e)) (localDomain (loopMiddle e)) (localDomain (loopLast e))

/-- Original target-owned assembly and comparison data. The admitted domain is
separate from gauge-relatedness; native probes retain the actual Type-valued
witness. Neither component includes anomaly neutrality. -/
structure AssemblyData (c : TargetContext) (d : c.Domain) where
  Assembly : ContinuationTest c → Type
  assembled : (t : ContinuationTest c) → Assembly t → SourceLedger c d
  GaugeWitness : (t : ContinuationTest c) → Assembly t → Assembly t → Type
  admitted : (t : ContinuationTest c) → (a b : Assembly t) → GaugeWitness t a b → Prop

structure AdmittedSourceProbe {c : TargetContext} {d : c.Domain} (s : AssemblyData c d) where
  test : ContinuationTest c
  left : s.Assembly test
  right : s.Assembly test
  gaugeWitness : s.GaugeWitness test left right
  admission : s.admitted test left right gaugeWitness

def nativeGauge {c : TargetContext} {d : c.Domain} (s : AssemblyData c d)
    (t : ContinuationTest c) (a b : s.Assembly t) : Prop :=
  ∃ w : s.GaugeWitness t a b, s.admitted t a b w

def originalProbe {c : TargetContext} {d : c.Domain} {s : AssemblyData c d}
    (p : AdmittedSourceProbe s) : Probe (ContinuationTest c) s.Assembly (nativeGauge s) :=
  ⟨p.test, p.left, p.right, ⟨p.gaugeWitness, p.admission⟩⟩

/-- Whole-ledger observers are the original admitted source family. They may
inspect coupled components. Defining source standing by their kernel uses
that original quotient discipline, not an asserted coverage of arbitrary
observations, and not componentwise equality of raw values. -/
def SourceGaugeStanding {c : TargetContext} {d : c.Domain} (s : AssemblyData c d)
    {Q : LedgerRole → Type} {V : (r : LedgerRole) → Q r → Type}
    (observe : SourceLedger c d → (r : LedgerRole) → (q : Q r) → V r q) : Prop :=
  ∀ t a b (w : s.GaugeWitness t a b), s.admitted t a b w →
    StandingEq observe (s.assembled t a) (s.assembled t b)

theorem native_source_gauge_standing_supplies_admission
    {c : TargetContext} {d : c.Domain} (s : AssemblyData c d)
    {Q : LedgerRole → Type} {V : (r : LedgerRole) → Q r → Type}
    (observe : SourceLedger c d → (r : LedgerRole) → (q : Q r) → V r q)
    (law : SourceGaugeStanding s observe) :
    GaugeAdmissible (Gauge := nativeGauge s) observe s.assembled := by
  intro t a b related
  obtain ⟨w, hw⟩ := related
  exact law t a b w hw

theorem original_A5_admitted_source_derives_neutral_comparison
    {c : TargetContext} {d : c.Domain} (s : AssemblyData c d)
    {Q : LedgerRole → Type} {V : (r : LedgerRole) → Q r → Type}
    (observe : SourceLedger c d → (r : LedgerRole) → (q : Q r) → V r q)
    (law : SourceGaugeStanding s observe) (p : AdmittedSourceProbe s) :
    Neutral observe s.assembled (originalProbe p) :=
  admitted_gauge_standing_derives_cancellation observe s.assembled
    (native_source_gauge_standing_supplies_admission s observe law) (originalProbe p)

theorem original_A5_retains_every_assembled_role_answer
    {c : TargetContext} {d : c.Domain} (s : AssemblyData c d)
    {Q : LedgerRole → Type} {V : (r : LedgerRole) → Q r → Type}
    (observe : SourceLedger c d → (r : LedgerRole) → (q : Q r) → V r q)
    (p : AdmittedSourceProbe s) (r : LedgerRole) (q : Q r) :
    standingRead observe r q (endpointComparison observe s.assembled (originalProbe p)).1 =
      observe (s.assembled p.test p.left) r q := rfl


/-! J4: use the ORIGINAL source answer relation, not raw written equality.
The original full admitted whole-ledger witness family is a conditional
source input (A5 sec6.7); it is not the seven A4 probe classes alone.
No replacement/selection/completeness claim about that source family occurs
in this adapter. Its identification with fixed Y_D is a separate held join. -/
section OriginalAnswerQuotient
variable {L : Type} {Q : LedgerRole → Type}
variable {Raw : (r : LedgerRole) → Q r → Type}

def originalStanding
    (answerEq : (r : LedgerRole) → (q : Q r) → Setoid (Raw r q))
    (read : L → (r : LedgerRole) → (q : Q r) → Raw r q) (a b : L) : Prop :=
  ∀ r q, (answerEq r q).r (read a r q) (read b r q)

def originalStandingSetoid
    (answerEq : (r : LedgerRole) → (q : Q r) → Setoid (Raw r q))
    (read : L → (r : LedgerRole) → (q : Q r) → Raw r q) : Setoid L where
  r := originalStanding answerEq read
  iseqv := ⟨fun a r q => (answerEq r q).refl (read a r q),
    fun h r q => (answerEq r q).symm (h r q),
    fun h k r q => (answerEq r q).trans (h r q) (k r q)⟩

def sourceNormalizedRead
    (answerEq : (r : LedgerRole) → (q : Q r) → Setoid (Raw r q))
    (read : L → (r : LedgerRole) → (q : Q r) → Raw r q)
    (a : L) (r : LedgerRole) (q : Q r) : Quotient (answerEq r q) :=
  Quotient.mk _ (read a r q)

theorem normalized_standing_iff_original
    (answerEq : (r : LedgerRole) → (q : Q r) → Setoid (Raw r q))
    (read : L → (r : LedgerRole) → (q : Q r) → Raw r q) (a b : L) :
    StandingEq (sourceNormalizedRead answerEq read) a b ↔
      originalStanding answerEq read a b := by
  constructor
  · intro h r q
    exact Quotient.exact (h r q)
  · intro h r q
    exact Quotient.sound (h r q)

def originalToConstructedStanding
    (answerEq : (r : LedgerRole) → (q : Q r) → Setoid (Raw r q))
    (read : L → (r : LedgerRole) → (q : Q r) → Raw r q) :
    Quotient (originalStandingSetoid answerEq read) →
      StandingClass (sourceNormalizedRead answerEq read) :=
  Quotient.lift (standingClass (sourceNormalizedRead answerEq read))
    (fun a b h => Quotient.sound
      ((normalized_standing_iff_original answerEq read a b).mpr h))

def constructedToOriginalStanding
    (answerEq : (r : LedgerRole) → (q : Q r) → Setoid (Raw r q))
    (read : L → (r : LedgerRole) → (q : Q r) → Raw r q) :
    StandingClass (sourceNormalizedRead answerEq read) →
      Quotient (originalStandingSetoid answerEq read) :=
  Quotient.lift (fun a => Quotient.mk _ a)
    (fun a b h => Quotient.sound
      ((normalized_standing_iff_original answerEq read a b).mp h))

theorem original_standing_round_trip
    (answerEq : (r : LedgerRole) → (q : Q r) → Setoid (Raw r q))
    (read : L → (r : LedgerRole) → (q : Q r) → Raw r q)
    (x : Quotient (originalStandingSetoid answerEq read)) :
    constructedToOriginalStanding answerEq read
      (originalToConstructedStanding answerEq read x) = x := by
  refine Quotient.inductionOn x ?_
  intro a
  rfl

theorem constructed_standing_round_trip
    (answerEq : (r : LedgerRole) → (q : Q r) → Setoid (Raw r q))
    (read : L → (r : LedgerRole) → (q : Q r) → Raw r q)
    (x : StandingClass (sourceNormalizedRead answerEq read)) :
    originalToConstructedStanding answerEq read
      (constructedToOriginalStanding answerEq read x) = x := by
  refine Quotient.inductionOn x ?_
  intro a
  rfl

theorem original_answer_class_readback
    (answerEq : (r : LedgerRole) → (q : Q r) → Setoid (Raw r q))
    (read : L → (r : LedgerRole) → (q : Q r) → Raw r q)
    (a : L) (r : LedgerRole) (q : Q r) :
    standingRead (sourceNormalizedRead answerEq read) r q
      (originalToConstructedStanding answerEq read
        (Quotient.mk (originalStandingSetoid answerEq read) a)) =
      Quotient.mk (answerEq r q) (read a r q) := rfl

theorem source_normalized_neutral_iff_original
    {T : Type} {A : T → Type} {G : (t : T) → A t → A t → Prop}
    (answerEq : (r : LedgerRole) → (q : Q r) → Setoid (Raw r q))
    (read : L → (r : LedgerRole) → (q : Q r) → Raw r q)
    (assembled : (t : T) → A t → L) (p : Probe T A G) :
    Neutral (sourceNormalizedRead answerEq read) assembled p ↔
      originalStanding answerEq read (assembled p.test p.left) (assembled p.test p.right) :=
  (neutral_iff_original_standing_agrees _ assembled p).trans
    (normalized_standing_iff_original answerEq read _ _)

end OriginalAnswerQuotient

/-! Native consumed A1/A5 boundary. These are original source primitives and
received upstream outputs, not a reconstruction of their existence. Every
local gauge witness below is an actual seven-invariant-preserving source
arrow with its interface/continuation/witness, not an arbitrary Gauge flag.
Unused partial groupoid operations are not reimplemented at this receiver. -/
structure A1RoleValues where
  fieldCarrier : Type
  particle : Type
  quotient : Type
  transport : Type
  boundary : Type
  classification : Type
  standing : Type
  fieldEq : Setoid fieldCarrier
  particleEq : Setoid particle
  quotientEq : Setoid quotient
  transportEq : Setoid transport
  boundaryEq : Setoid boundary

structure A1Reading (v : A1RoleValues) where
  fieldCarrier : v.fieldCarrier
  particle : v.particle
  quotient : v.quotient
  transport : v.transport
  boundary : v.boundary
  classification : v.classification
  standing : v.standing

def A1Preserves (v : A1RoleValues) (a b : A1Reading v) : Prop :=
  v.fieldEq.r a.fieldCarrier b.fieldCarrier ∧
  v.particleEq.r a.particle b.particle ∧
  v.quotientEq.r a.quotient b.quotient ∧
  v.transportEq.r a.transport b.transport ∧
  v.boundaryEq.r a.boundary b.boundary ∧
  a.classification = b.classification ∧ a.standing = b.standing

/-- The on-interface extraction and admitted boundary-witness codomain are
original source primitives (A1 Defs3.1,3.5,3.10); no total composition,
linearity, raw representative selection or global path independence. -/
structure A1SourceSite (c : TargetContext) where
  Presentation : c.Domain → Type
  Interface : c.Domain → c.Domain → Type
  values : {U V : c.Domain} → Interface U V → A1RoleValues
  sourceReading : {U V : c.Domain} → (I : Interface U V) →
    Presentation U → A1Reading (values I)
  targetReading : {U V : c.Domain} → (I : Interface U V) →
    Presentation V → A1Reading (values I)
  supports : {U V : c.Domain} → Interface U V → c.continuation U V → Prop
  BoundaryWitness : {U V : c.Domain} → (I : Interface U V) →
    c.continuation U V → Presentation U → Presentation V → Type

structure A1SourceArrow {c : TargetContext} (g : A1SourceSite c)
    (U V : c.Domain) (p : g.Presentation U) (q : g.Presentation V) where
  interface : g.Interface U V
  continuation : c.continuation U V
  supported : g.supports interface continuation
  omega : g.BoundaryWitness interface continuation p q
  preserves : A1Preserves (g.values interface)
    (g.sourceReading interface p) (g.targetReading interface q)

structure OriginalLoad (Degree Bulk Boundary Counterterm Measure : Type) where
  degree : Degree
  bulk : Bulk
  boundary : Boundary
  counterterm : Counterterm
  measure : Measure

/-- Original full boundary/answer family on the source ledger. Raw answers
are compared under their ORIGINAL quotient relation. This definition is the
source standing relation; no seven-class A4 exhaustiveness is asserted. -/
structure OriginalBoundaryFamily (c : TargetContext) where
  Query : c.Domain → LedgerRole → Type
  RawAnswer : (U : c.Domain) → (r : LedgerRole) → Query U r → Type
  answerEq : (U : c.Domain) → (r : LedgerRole) → (q : Query U r) →
    Setoid (RawAnswer U r q)
  read : (U : c.Domain) → SourceLedger c U → (r : LedgerRole) →
    (q : Query U r) → RawAnswer U r q

/-- The fixed original D and inherited Y_D are received at A5 Def5.1.
The anchor ledger retains Phi/Pi/C/transport/loop/Rep/Ch, while boundary
fixation and the used native A1/A2/A3 output interfaces remain distinct.
The original A4 local-data extraction and gauge compatibility are supplied
as upstream output laws; no assembled neutrality occurs in this context. -/
structure OriginalYD (Interior : Type) (D : Interior) where
  roles : TargetContext
  target : roles.Domain
  belongsToD : roles.Domain → Interior → Prop
  fixedDomain : ∀ U, belongsToD U D
  anchors : SourceLedger roles target
  FixBoundary : roles.Domain → Type
  fixation : (U : roles.Domain) → FixBoundary U
  fixationEq : (U : roles.Domain) → Setoid (FixBoundary U)
  a1 : A1SourceSite roles
  fixationOf : (U : roles.Domain) → a1.Presentation U → FixBoundary U
  localData : (U : roles.Domain) → a1.Presentation U → SourceLedger roles U
  boundaryFamily : OriginalBoundaryFamily roles
  localA4Compatibility : ∀ U (p q : a1.Presentation U),
    A1SourceArrow a1 U U p q →
    originalStanding (boundaryFamily.answerEq U) (boundaryFamily.read U)
      (localData U p) (localData U q)
  interfaceEq : (U V : roles.Domain) → Setoid (a1.Interface U V)
  transitionRepresents : {U V : roles.Domain} → {p : a1.Presentation U} →
    {q : a1.Presentation V} → A1SourceArrow a1 U V p q → roles.transition U V → Prop
  comparisonSupport : (U V : roles.Domain) → a1.Interface U V →
    roles.continuation U V → roles.transition U V → roles.comparison U V → Prop
  comparisonEq : (U V : roles.Domain) → Setoid (roles.comparison U V)
  AdjustmentWitness : (U V : roles.Domain) →
    roles.comparison U V → roles.comparison U V → Type
  adjustmentSupport : (U V : roles.Domain) → a1.Interface U V →
    roles.continuation U V → roles.transition U V → (a b : roles.comparison U V) →
    AdjustmentWitness U V a b → Prop
  Loop : roles.Domain → Type
  omega : (U : roles.Domain) → Loop U → Option (roles.loop U)
  Degree : Type
  Bulk : Type
  BoundaryLoad : Type
  Counterterm : Type
  Measure : Type
  baselineLoad : OriginalLoad Degree Bulk BoundaryLoad Counterterm Measure

structure A2SourceAdjustment {I : Type} {D : I} (y : OriginalYD I D)
    (U V : y.roles.Domain) (a b : y.roles.comparison U V) where
  witness : y.AdjustmentWitness U V a b
  preserves : (y.comparisonEq U V).r a b

structure A3StandingResidue {I : Type} {D : I} (y : OriginalYD I D)
    (U : y.roles.Domain) where
  loop : y.Loop U
  residue : y.roles.loop U
  isOriginalOmega : y.omega U loop = some residue

structure OriginalFiniteTest {I : Type} {D : I} (y : OriginalYD I D) where
  localCount : Nat
  region : Fin localCount → y.roles.Domain
  localLedger : (i : Fin localCount) → SourceLedger y.roles (region i)
  edgeCount : Nat
  start : Fin edgeCount → Fin localCount
  finish : Fin edgeCount → Fin localCount
  interface : (e : Fin edgeCount) → y.a1.Interface (region (start e)) (region (finish e))
  continuation : (e : Fin edgeCount) →
    y.roles.continuation (region (start e)) (region (finish e))
  supported : ∀ e, y.a1.supports (interface e) (continuation e)
  transition : (e : Fin edgeCount) →
    y.roles.transition (region (start e)) (region (finish e))
  comparison : (e : Fin edgeCount) →
    y.roles.comparison (region (start e)) (region (finish e))
  comparisonSupported : ∀ e, y.comparisonSupport _ _ (interface e)
    (continuation e) (transition e) (comparison e)
  loopCount : Nat
  loopRegion : Fin loopCount → Fin localCount
  residue : (e : Fin loopCount) → A3StandingResidue y (region (loopRegion e))

/-- An assembly route must actually retain the fixed test data, use admitted
A1 transitions and original A2 comparison classes, and match the same local
ledger under original source equivalence. Result evaluation is a separate
original assembly operation, not a freely supplied finished comparison. -/
structure OriginalAssembly {I : Type} {D : I} {y : OriginalYD I D}
    (t : OriginalFiniteTest y) where
  presentation : (i : Fin t.localCount) → y.a1.Presentation (t.region i)
  fixedBoundary : ∀ i, (y.fixationEq (t.region i)).r
    (y.fixationOf (t.region i) (presentation i)) (y.fixation (t.region i))
  inputMatches : ∀ i, originalStanding (y.boundaryFamily.answerEq (t.region i))
    (y.boundaryFamily.read (t.region i)) (y.localData (t.region i) (presentation i))
    (t.localLedger i)
  transition : (e : Fin t.edgeCount) → A1SourceArrow y.a1
    (t.region (t.start e)) (t.region (t.finish e))
    (presentation (t.start e)) (presentation (t.finish e))
  continuationMatches : ∀ e, (transition e).continuation = t.continuation e
  interfaceMatches : ∀ e, (y.interfaceEq _ _).r (transition e).interface (t.interface e)
  transitionMatches : ∀ e, y.transitionRepresents (transition e) (t.transition e)
  comparison : (e : Fin t.edgeCount) →
    y.roles.comparison (t.region (t.start e)) (t.region (t.finish e))
  comparisonMatches : ∀ e, (y.comparisonEq _ _).r (comparison e) (t.comparison e)
  comparisonSupported : ∀ e, y.comparisonSupport _ _ (t.interface e)
    (t.continuation e) (t.transition e) (comparison e)
  load : OriginalLoad y.Degree y.Bulk y.BoundaryLoad y.Counterterm y.Measure

structure OriginalGaugeFamily {I : Type} {D : I} {y : OriginalYD I D}
    {t : OriginalFiniteTest y} (a b : OriginalAssembly t) where
  localChange : (i : Fin t.localCount) → A1SourceArrow y.a1 (t.region i) (t.region i)
    (a.presentation i) (b.presentation i)
  adjustment : (e : Fin t.edgeCount) → A2SourceAdjustment y
    (t.region (t.start e)) (t.region (t.finish e)) (a.comparison e) (b.comparison e)
  adjustmentSupported : ∀ e, y.adjustmentSupport _ _ (t.interface e)
    (t.continuation e) (t.transition e) (a.comparison e) (b.comparison e)
    (adjustment e).witness

def OriginalSameDomain {I : Type} {D : I} {y : OriginalYD I D}
    {t : OriginalFiniteTest y} (a b : OriginalAssembly t) : Prop :=
  a.load = y.baselineLoad ∧ b.load = y.baselineLoad

structure OriginalProbe {I : Type} {D : I} (y : OriginalYD I D) where
  test : OriginalFiniteTest y
  left : OriginalAssembly test
  right : OriginalAssembly test
  gauge : OriginalGaugeFamily left right
  sameDomain : OriginalSameDomain left right

def originalProbeRelation {I : Type} {D : I} (y : OriginalYD I D)
    (t : OriginalFiniteTest y) (a b : OriginalAssembly t) : Prop :=
  Nonempty (OriginalGaugeFamily a b) ∧ OriginalSameDomain a b

def interpretedOriginalProbe {I : Type} {D : I} {y : OriginalYD I D}
    (p : OriginalProbe y) :
    Probe (OriginalFiniteTest y) (fun t => OriginalAssembly t) (originalProbeRelation y) :=
  ⟨p.test, p.left, p.right, ⟨⟨p.gauge⟩, p.sameDomain⟩⟩

/-- Original assembly-level physical admission (A5 Def5.4/Th10.1),
separate from LOCAL gauge-family and same-domain probe admission. -/
def OriginalAssemblyStanding {I : Type} {D : I} (y : OriginalYD I D)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target) : Prop :=
  ∀ p : OriginalProbe y,
    originalStanding (y.boundaryFamily.answerEq y.target) (y.boundaryFamily.read y.target)
      (assemble p.test p.left) (assemble p.test p.right)

theorem bound_original_A5_neutrality {I : Type} {D : I} (y : OriginalYD I D)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target)
    (physicalAdmission : OriginalAssemblyStanding y assemble) (p : OriginalProbe y) :
    Neutral (sourceNormalizedRead (y.boundaryFamily.answerEq y.target)
      (y.boundaryFamily.read y.target)) assemble (interpretedOriginalProbe p) :=
  (source_normalized_neutral_iff_original _ _ assemble (interpretedOriginalProbe p)).mpr
    (physicalAdmission p)

theorem bound_original_A5_local_data_preserved {I : Type} {D : I}
    {y : OriginalYD I D} (p : OriginalProbe y) (i : Fin p.test.localCount) :
    originalStanding (y.boundaryFamily.answerEq (p.test.region i))
      (y.boundaryFamily.read (p.test.region i))
      (y.localData _ (p.left.presentation i)) (y.localData _ (p.right.presentation i)) :=
  y.localA4Compatibility _ _ _ (p.gauge.localChange i)

theorem bound_original_A5_fixed_boundary_retained {I : Type} {D : I}
    {y : OriginalYD I D} (p : OriginalProbe y) (i : Fin p.test.localCount) :
    (y.fixationEq (p.test.region i)).r
      (y.fixationOf _ (p.left.presentation i)) (y.fixation (p.test.region i)) ∧
    (y.fixationEq (p.test.region i)).r
      (y.fixationOf _ (p.right.presentation i)) (y.fixation (p.test.region i)) :=
  ⟨p.left.fixedBoundary i, p.right.fixedBoundary i⟩

theorem bound_original_A5_fixed_continuation_retained {I : Type} {D : I}
    {y : OriginalYD I D} (p : OriginalProbe y) (e : Fin p.test.edgeCount) :
    (p.left.transition e).continuation = p.test.continuation e ∧
    (p.right.transition e).continuation = p.test.continuation e :=
  ⟨p.left.continuationMatches e, p.right.continuationMatches e⟩

end AASC.SMA5
