import SSMOriginalLatticeComparison

/-! Original SR3 DefBase receiving, SR4 Def16.1/Th21.3 charge slice.

The original baseline owns its WHOLE request, pre-answer Domain, source path,
action and heterogeneous comparison/probe data. Its source comparison law is
exposed BEFORE qualification, alongside (not instead of) the whole original
SR3 deformation qualification. No arbitrary old flag is given a native-law
eliminator. The native operations are independently computed via PSM3.

The conclusions concern the DECLARED original comparison slice. They do not
assert that all physical changes preserve all raw values/charge classes, that
every request is active, or that lawful residual collapse is impossible.
No total path section, source occupancy or full Klat conclusion is supplied.
-/
namespace AASC.SMLatticeContinuation
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment AASC.SMPreparedSource
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMAbelianAction
  AASC.SMAuthoritativeRatio AASC.SMLatticeSource AASC.SMLatticeResidual
  AASC.SMLatticeComparison
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} (R : ResponseGraphs k)

/-- Actual classified response frame at an original source-path node. -/
structure PathNode (t : OriginalFiniteTest y) (i : Fin t.localCount) where
  particle : k.ParticleClass (t.region i)
  context : ClassifiedContext k (t.region i) particle
  response : R.E (t.region i) particle

def nodeFrame {t : OriginalFiniteTest y} {i : Fin t.localCount} (u : PathNode R t i) : SourceFrame R :=
  ⟨t.region i,u.particle,u.context,u.response⟩

def edgeTransport (t : OriginalFiniteTest y) (e : Fin t.edgeCount) :
    TransportCall y (t.region (t.start e)) :=
  ⟨t.region (t.finish e),t.interface e,t.continuation e,t.supported e,
    t.transition e,t.comparison e,t.comparisonSupported e⟩

def edgeCall (t : OriginalFiniteTest y) (nodes : (i : Fin t.localCount) → PathNode R t i)
    (e : Fin t.edgeCount) :
    Call R.OriginalTest (t.region (t.start e)) (nodes (t.start e)).particle
      (nodes (t.start e)).context (t.region (t.finish e)) (nodes (t.finish e)).particle :=
  .transport (edgeTransport t e) (nodes (t.finish e)).particle

/-- A finite or symbolically finite ORIGINAL continuation-neighborhood walk.
Only traversed edges need actual R actions and particle-persistence receipts.
Each edge retains its whole original Call/actionGraph, including composite
source tests, and t retains its interface/continuation/comparison support.
Identity and compose build TRACE DATA. Genuine original R5 partial composition,
restoration, quotient and same-path action interpretation remain in the original
pre-answer BaselineSchema.Request/Domain; they are NOT proved from this syntax.
No arbitrary trace is thereby certified as a qualified bounded request. -/
inductive SourceWalk (R : ResponseGraphs k) {f : Formation y} (p : Programme R f) (J : OriginalSourceRelations p)
    (t : OriginalFiniteTest y) (nodes : (i : Fin t.localCount) → PathNode R t i) :
    Fin t.localCount → Fin t.localCount → Type where
  | identity (i : Fin t.localCount) : SourceWalk R p J t nodes i i
  | edge (e : Fin t.edgeCount)
      (step : SourceStep (nodeFrame R (nodes (t.start e))) (nodeFrame R (nodes (t.finish e))))
      (particle : J.particleCorrespondence (nodeFrame R (nodes (t.start e)))
        (nodeFrame R (nodes (t.finish e))) step) :
      SourceWalk R p J t nodes (t.start e) (t.finish e)
  | compose {i j l : Fin t.localCount} (left : SourceWalk R p J t nodes i j)
      (right : SourceWalk R p J t nodes j l) : SourceWalk R p J t nodes i l

/-- The actual transport-action subcase enters the same trace without
restricting other original source-call branches to this constructor. -/
def transportEdge {f : Formation y} (p : Programme R f) (J : OriginalSourceRelations p)
    (t : OriginalFiniteTest y) (nodes : (i : Fin t.localCount) → PathNode R t i)
    (e : Fin t.edgeCount)
    (action : actionGraph R (edgeCall R t nodes e)
      (nodes (t.start e)).response (nodes (t.finish e)).response)
    (particle : J.particleCorrespondence (nodeFrame R (nodes (t.start e)))
      (nodeFrame R (nodes (t.finish e))) ⟨edgeCall R t nodes e,action⟩) :
    SourceWalk R p J t nodes (t.start e) (t.finish e) :=
  .edge e ⟨edgeCall R t nodes e,action⟩ particle

structure SourcePath {f : Formation y} (p : Programme R f) (J : OriginalSourceRelations p)
    (left right : SourceFrame R) where
  test : OriginalFiniteTest y
  nodes : (i : Fin test.localCount) → PathNode R test i
  start : Fin test.localCount
  finish : Fin test.localCount
  walk : SourceWalk R p J test nodes start finish
  leftEndpoint : nodeFrame R (nodes start) = left
  rightEndpoint : nodeFrame R (nodes finish) = right

variable {R} {d0 : OriginalPreparation y} {R0 : ResponseGraphs d0.particles}
  (p : Programme R0 d0.formation) (s : OriginalStateFormation (d0 := d0) R0)
  (encoding : OriginalEncoding p s) (P : RawProgramme (prepared p s encoding))
  (J : OriginalSourceRelations p)

def rawFrame (u : RawApplication P) : SourceFrame R0 :=
  ⟨localDomain (rawOutputIndex (d := prepared p s encoding) (P := P) u),
    localParticle (rawOutputIndex (d := prepared p s encoding) (P := P) u),
    actualOrigin (rawOutputIndex (d := prepared p s encoding) (P := P) u),
    rawOutput (d := prepared p s encoding) (P := P) u⟩

/-- The ORIGINAL heterogeneous comparison recipe on unchanged source answers.
Respect for BOTH original answerEq setoids is its source quotient discipline.
There is no equality of local probes/carriers or finished native comparison. -/
structure ProbeComparison where
  leftRole : LedgerRole
  leftQuery : p.AD leftRole
  rightRole : LedgerRole
  rightQuery : p.AD rightRole
  relation : p.RawAnswer leftRole leftQuery → p.RawAnswer rightRole rightQuery → Prop
  respects : ∀ a a' b b', (p.answerEq leftRole leftQuery).r a a' →
    (p.answerEq rightRole rightQuery).r b b' → (relation a b ↔ relation a' b')

def sourceObservation (u : RawApplication P) (r : LedgerRole) (probe : p.AD r) :=
  originalRead p (constructedOutput p s encoding)
    (rawOutputIndex (d := prepared p s encoding) (P := P) u)
    (rawOutput (d := prepared p s encoding) (P := P) u) r probe

/-- All source endpoints and comparisons are projections of the original
pre-use request. The WHOLE original request/domain remain in BaselineSchema;
the two paths do not redefine that domain by their eventual answers. -/
structure SourcePacket where
  beforeLeft : RawApplication P
  beforeRight : RawApplication P
  afterLeft : RawApplication P
  afterRight : RawApplication P
  leftPath : SourcePath R0 p J (rawFrame p s encoding P beforeLeft) (rawFrame p s encoding P afterLeft)
  rightPath : SourcePath R0 p J (rawFrame p s encoding P beforeRight) (rawFrame p s encoding P afterRight)
  before : ProbeComparison p
  after : ProbeComparison p

/-- Fixed ORIGINAL DefBase schema and its full pre-answer partial family.
B is the original whole baseline type, not a fresh baseline label. Request,
Domain and packet MUST be the genuine source producer's complete projections,
including its original partial path/composition/restoration/quotient and
probe-correspondence authority in Request/Domain. ProbeCorrespondence/probes
expose the WHOLE original typed payload, including any original status/domain
information; packet is computed using that actual source-owned payload. Syntactic SourceWalk.compose
is not a derivation of that authority, and original same-role composability is
required only on the original declared composed requests. No all-path domain
inhabitant or literal-transport-only call restriction is introduced.
These field types alone do not certify arbitrary data as that producer.
Schema is a fixed parameter; the original B value remains the native DefBase.
-/
structure BaselineSchema (B : Type) where
  Request : B → Type
  Domain : (b : B) → Request b → Type
  ProbeCorrespondence : (b : B) → (request : Request b) → Domain b request → Type
  probes : (b : B) → (request : Request b) → (domain : Domain b request) → ProbeCorrespondence b request domain
  packet : (b : B) → (request : Request b) → (domain : Domain b request) →
    ProbeCorrespondence b request domain → SourcePacket p s encoding P J

/-- The packet uses the SAME original source's actual full probe correspondence.
No probe output or matching law is selected to manufacture preservation. -/
def baselinePacket {B : Type} (schema : BaselineSchema p s encoding P J B)
    (b : B) (request : schema.Request b) (domain : schema.Domain b request) :=
  schema.packet b request domain (schema.probes b request domain)

def beforeSource (w : SourcePacket p s encoding P J) : Prop :=
  w.before.relation
    (sourceObservation p s encoding P w.beforeLeft w.before.leftRole w.before.leftQuery)
    (sourceObservation p s encoding P w.beforeRight w.before.rightRole w.before.rightQuery)

def afterSource (w : SourcePacket p s encoding P J) : Prop :=
  w.after.relation
    (sourceObservation p s encoding P w.afterLeft w.after.leftRole w.after.leftQuery)
    (sourceObservation p s encoding P w.afterRight w.after.rightRole w.after.rightQuery)

/-- ORIGINAL parent SR3 response/charge preservation on its declared slice.
This is a source-level clause at original hypotheses, not a new native Q/NF,
Klat, guard-success or existence premise. Other original deformation content
is retained separately by expandedQualifications below. -/
def SourcePreserving {B : Type} (schema : BaselineSchema p s encoding P J B) (b : B) : Prop :=
  ∀ (request : schema.Request b) (domain : schema.Domain b request),
    beforeSource p s encoding P J (baselinePacket p s encoding P J schema b request domain) ↔
      afterSource p s encoding P J (baselinePacket p s encoding P J schema b request domain)

/-- Exact descent of the ORIGINAL relation to the EXISTING answer quotients.
Existential representatives are not selected; quotient_relation_exact proves
this does not weaken the original relation or introduce a coarser quotient. -/
def quotientRelation (c : ProbeComparison p)
    (x : Quotient (p.answerEq c.leftRole c.leftQuery))
    (z : Quotient (p.answerEq c.rightRole c.rightQuery)) : Prop :=
  ∃ a b, Quotient.mk (p.answerEq c.leftRole c.leftQuery) a = x ∧
    Quotient.mk (p.answerEq c.rightRole c.rightQuery) b = z ∧ c.relation a b

theorem quotient_relation_exact (c : ProbeComparison p)
    (a : p.RawAnswer c.leftRole c.leftQuery) (b : p.RawAnswer c.rightRole c.rightQuery) :
    quotientRelation p c (Quotient.mk _ a) (Quotient.mk _ b) ↔ c.relation a b := by
  constructor
  · rintro ⟨a',b',ha,hb,h⟩
    exact (c.respects a' a b' b (Quotient.exact ha) (Quotient.exact hb)).mp h
  · intro h
    exact ⟨a,b,rfl,rfl,h⟩

section Native
variable {Z : Type} {F : OriginalResidualCarriers (prepared p s encoding) Z}
  (V : OriginalFullV (prepared p s encoding) Z F)
  (a : OriginalModuleInputs (source (prepared p s encoding)))
  (sectors : a.SectorLedger) (product : a.ProductStatus sectors) (coupled : a.CoupledLedger sectors)
  {A : {A : a.Algebra // a.algebraQualified A}} {baseline : a.DefBase}
  (schema : BaselineSchema p s encoding P J a.DefBase)
  (g : OriginalQualifications (modules V (canonicalInputs p s encoding J a sectors product coupled)))

/-- Source-first expansion, preserving the WHOLE original SR3 qualification.
It exposes only the actual original producer's typed charge-comparison slice;
it does not identify that slice with all SR3 deformation content. -/
def expandedQualifications : OriginalQualifications (modules V (canonicalInputs p s encoding J a sectors product coupled)) where
  SR2 := g.SR2
  SR3 := fun clause r => match clause with
    | .deformation => g.SR3 .deformation r ∧ SourcePreserving p s encoding P J schema r.DefBase
    | other => g.SR3 other r

theorem expanded_clause_retains_original (clause : OtherSR3Clause)
    (r : RepresentationData (modules V (canonicalInputs p s encoding J a sectors product coupled)))
    (h : (expandedQualifications p s encoding P J V a sectors product coupled schema g).SR3 clause r) :
    g.SR3 clause r := by
  cases clause <;> first | exact h | exact h.1

def forgetExpandedPoint
    (r : RepresentationPoint (modules V (canonicalInputs p s encoding J a sectors product coupled))
      (expandedQualifications p s encoding P J V a sectors product coupled schema g)) :
    RepresentationPoint (modules V (canonicalInputs p s encoding J a sectors product coupled)) g where
  parent := r.parent
  originalOtherClauses := fun clause =>
    expanded_clause_retains_original p s encoding P J V a sectors product coupled schema g clause _ (r.originalOtherClauses clause)
  originalProductCoverage := r.originalProductCoverage

theorem forgetful_parent_retains_whole_original_candidate
    (r : RepresentationPoint (modules V (canonicalInputs p s encoding J a sectors product coupled))
      (expandedQualifications p s encoding P J V a sectors product coupled schema g)) :
    (forgetExpandedPoint p s encoding P J V a sectors product coupled schema g r).parent.val = r.parent.val := rfl

variable (n : NativeProgramme (V := V) (a := canonicalInputs p s encoding J a sectors product coupled)
  (c := canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)) P)
  (laws : RawClosure P)
  {rest : OriginalChargeRest (modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite}
  {ratio : SourceRatioProgramme (core V (canonicalInputs p s encoding J a sectors product coupled)
    (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)))}
  (q : OriginalSourceQualification (expandedQualifications p s encoding P J V a sectors product coupled schema g)
    (latticeRest (nativeSource n laws) rest) ratio)

include q in
theorem source_qualified_parent_exposes_original_deformation_law :
    SourcePreserving p s encoding P J schema baseline := (q.sr3 .deformation).2

theorem source_qualified_parent_keeps_same_whole_baseline :
    (receivePoint q).parent.val.DefBase = baseline := rfl

structure NativePerformance where
  request : schema.Request baseline
  domain : schema.Domain baseline request
  beforeLeftLift : NativeLift (receiveRequest n (baselinePacket p s encoding P J schema baseline request domain).beforeLeft)
  beforeRightLift : NativeLift (receiveRequest n (baselinePacket p s encoding P J schema baseline request domain).beforeRight)
  afterLeftLift : NativeLift (receiveRequest n (baselinePacket p s encoding P J schema baseline request domain).afterLeft)
  afterRightLift : NativeLift (receiveRequest n (baselinePacket p s encoding P J schema baseline request domain).afterRight)

theorem every_original_admitted_continuation_has_native_performance
    (request : schema.Request baseline) (domain : schema.Domain baseline request) :
    ∃ u : NativePerformance p s encoding P J V a sectors product coupled schema n,
      u.request = request ∧ HEq u.domain domain := by
  obtain ⟨bl⟩ := every_original_lattice_request_has_native_lift (receiveRequest n (baselinePacket p s encoding P J schema baseline request domain).beforeLeft)
  obtain ⟨br⟩ := every_original_lattice_request_has_native_lift (receiveRequest n (baselinePacket p s encoding P J schema baseline request domain).beforeRight)
  obtain ⟨al⟩ := every_original_lattice_request_has_native_lift (receiveRequest n (baselinePacket p s encoding P J schema baseline request domain).afterLeft)
  obtain ⟨ar⟩ := every_original_lattice_request_has_native_lift (receiveRequest n (baselinePacket p s encoding P J schema baseline request domain).afterRight)
  exact ⟨⟨request,domain,bl,br,al,ar⟩,rfl,HEq.rfl⟩

def beforeNative (u : NativePerformance p s encoding P J V a sectors product coupled schema n) : Prop :=
  let w := baselinePacket p s encoding P J schema baseline u.request u.domain
  w.before.relation
    (nativeReply (receiveRequest n w.beforeLeft) u.beforeLeftLift w.before.leftRole w.before.leftQuery)
    (nativeReply (receiveRequest n w.beforeRight) u.beforeRightLift w.before.rightRole w.before.rightQuery)

def afterNative (u : NativePerformance p s encoding P J V a sectors product coupled schema n) : Prop :=
  let w := baselinePacket p s encoding P J schema baseline u.request u.domain
  w.after.relation
    (nativeReply (receiveRequest n w.afterLeft) u.afterLeftLift w.after.leftRole w.after.leftQuery)
    (nativeReply (receiveRequest n w.afterRight) u.afterRightLift w.after.rightRole w.after.rightQuery)

theorem before_native_is_original_source_comparison
    (u : NativePerformance p s encoding P J V a sectors product coupled schema n) :
    beforeSource p s encoding P J (baselinePacket p s encoding P J schema baseline u.request u.domain) ↔
      beforeNative p s encoding P J V a sectors product coupled schema n u :=
  (baselinePacket p s encoding P J schema baseline u.request u.domain).before.respects _ _ _ _
    (lattice_operation_action_square _ u.beforeLeftLift _ _)
    (lattice_operation_action_square _ u.beforeRightLift _ _)

theorem after_native_is_original_source_comparison
    (u : NativePerformance p s encoding P J V a sectors product coupled schema n) :
    afterSource p s encoding P J (baselinePacket p s encoding P J schema baseline u.request u.domain) ↔
      afterNative p s encoding P J V a sectors product coupled schema n u :=
  (baselinePacket p s encoding P J schema baseline u.request u.domain).after.respects _ _ _ _
    (lattice_operation_action_square _ u.afterLeftLift _ _)
    (lattice_operation_action_square _ u.afterRightLift _ _)

include q in
theorem actual_native_continuation_preserves_original_comparison
    (u : NativePerformance p s encoding P J V a sectors product coupled schema n) :
    beforeNative p s encoding P J V a sectors product coupled schema n u ↔
      afterNative p s encoding P J V a sectors product coupled schema n u :=
  (before_native_is_original_source_comparison p s encoding P J V a sectors product coupled schema n u).symm.trans
    ((source_qualified_parent_exposes_original_deformation_law p s encoding P J V a sectors product coupled schema g n laws q u.request u.domain).trans
      (after_native_is_original_source_comparison p s encoding P J V a sectors product coupled schema n u))

include q in
theorem actual_native_continuation_preserves_original_distinction
    (u : NativePerformance p s encoding P J V a sectors product coupled schema n) :
    (¬ beforeNative p s encoding P J V a sectors product coupled schema n u) ↔
      ¬ afterNative p s encoding P J V a sectors product coupled schema n u := by
  have h := actual_native_continuation_preserves_original_comparison p s encoding P J V a sectors product coupled schema g n laws q u
  exact ⟨fun hbefore hafter => hbefore (h.mpr hafter),fun hafter hbefore => hafter (h.mp hbefore)⟩


def resultCoordinate (application : RawApplication P) (r : LedgerRole) (probe : p.AD r) :=
  (projectCharge (receivePoint q)).C.Q.read
    ((projectCharge (receivePoint q)).C.Q.Q
      (responseChargeClass (receivePoint q)
        (sourceResultUse (nativeSource n laws) q application.origin (receiveRequest n application)).source.response)) r probe

theorem result_coordinate_is_actual_native_readout (application : RawApplication P)
    (lift : NativeLift (receiveRequest n application)) (r : LedgerRole) (probe : p.AD r) :
    resultCoordinate p s encoding P J V a sectors product coupled schema g n laws q application r probe =
      Quotient.mk (p.answerEq r probe) (nativeReply (receiveRequest n application) lift r probe) :=
  output_member_coordinate_is_actual_native_readout (nativeSource n laws) application.origin
    (receiveRequest n application) lift (projectCharge (receivePoint q)).C.Q r probe

def beforeCoordinate (u : NativePerformance p s encoding P J V a sectors product coupled schema n) : Prop :=
  let w := baselinePacket p s encoding P J schema baseline u.request u.domain
  quotientRelation p w.before
    (resultCoordinate p s encoding P J V a sectors product coupled schema g n laws q w.beforeLeft w.before.leftRole w.before.leftQuery)
    (resultCoordinate p s encoding P J V a sectors product coupled schema g n laws q w.beforeRight w.before.rightRole w.before.rightQuery)

def afterCoordinate (u : NativePerformance p s encoding P J V a sectors product coupled schema n) : Prop :=
  let w := baselinePacket p s encoding P J schema baseline u.request u.domain
  quotientRelation p w.after
    (resultCoordinate p s encoding P J V a sectors product coupled schema g n laws q w.afterLeft w.after.leftRole w.after.leftQuery)
    (resultCoordinate p s encoding P J V a sectors product coupled schema g n laws q w.afterRight w.after.rightRole w.after.rightQuery)

theorem before_coordinate_is_actual_native_comparison
    (u : NativePerformance p s encoding P J V a sectors product coupled schema n) :
    beforeCoordinate p s encoding P J V a sectors product coupled schema g n laws q u ↔
      beforeNative p s encoding P J V a sectors product coupled schema n u := by
  dsimp only [beforeCoordinate]
  rw [result_coordinate_is_actual_native_readout p s encoding P J V a sectors product coupled schema g n laws q
    _ u.beforeLeftLift, result_coordinate_is_actual_native_readout p s encoding P J V a sectors product coupled schema g n laws q
    _ u.beforeRightLift]
  exact quotient_relation_exact p _ _ _

theorem after_coordinate_is_actual_native_comparison
    (u : NativePerformance p s encoding P J V a sectors product coupled schema n) :
    afterCoordinate p s encoding P J V a sectors product coupled schema g n laws q u ↔
      afterNative p s encoding P J V a sectors product coupled schema n u := by
  dsimp only [afterCoordinate]
  rw [result_coordinate_is_actual_native_readout p s encoding P J V a sectors product coupled schema g n laws q
    _ u.afterLeftLift, result_coordinate_is_actual_native_readout p s encoding P J V a sectors product coupled schema g n laws q
    _ u.afterRightLift]
  exact quotient_relation_exact p _ _ _

theorem actual_coordinate_continuation_preserves_original_comparison
    (u : NativePerformance p s encoding P J V a sectors product coupled schema n) :
    beforeCoordinate p s encoding P J V a sectors product coupled schema g n laws q u ↔
      afterCoordinate p s encoding P J V a sectors product coupled schema g n laws q u :=
  (before_coordinate_is_actual_native_comparison p s encoding P J V a sectors product coupled schema g n laws q u).trans
    ((actual_native_continuation_preserves_original_comparison p s encoding P J V a sectors product coupled schema g n laws q u).trans
      (after_coordinate_is_actual_native_comparison p s encoding P J V a sectors product coupled schema g n laws q u).symm)

theorem actual_coordinate_continuation_preserves_original_distinction
    (u : NativePerformance p s encoding P J V a sectors product coupled schema n) :
    (¬ beforeCoordinate p s encoding P J V a sectors product coupled schema g n laws q u) ↔
      ¬ afterCoordinate p s encoding P J V a sectors product coupled schema g n laws q u := by
  have h := actual_coordinate_continuation_preserves_original_comparison p s encoding P J V a sectors product coupled schema g n laws q u
  exact ⟨fun hbefore hafter => hbefore (h.mpr hafter),fun hafter hbefore => hafter (h.mp hbefore)⟩

def readout (u : NativePerformance p s encoding P J V a sectors product coupled schema n) :=
  (u,(receivePoint q).parent.val.DefBase,(receivePoint q).parent.val.V,
    baselinePacket p s encoding P J schema baseline u.request u.domain,
    schema.probes baseline u.request u.domain,
    PLift.up (actual_coordinate_continuation_preserves_original_comparison p s encoding P J V a sectors product coupled schema g n laws q u))

theorem readout_retains_same_whole_baseline
    (u : NativePerformance p s encoding P J V a sectors product coupled schema n) :
    (readout p s encoding P J V a sectors product coupled schema g n laws q u).2.1 = baseline := rfl

theorem readout_retains_same_full_residual_object
    (u : NativePerformance p s encoding P J V a sectors product coupled schema n) :
    (readout p s encoding P J V a sectors product coupled schema g n laws q u).2.2.1 = (receivePoint q).parent.val.V := rfl

theorem readout_retains_original_probe_correspondence
    (u : NativePerformance p s encoding P J V a sectors product coupled schema n) :
    (readout p s encoding P J V a sectors product coupled schema g n laws q u).2.2.2.2.1 =
      schema.probes baseline u.request u.domain := rfl

theorem readout_retains_whole_original_request_and_domain
    (u : NativePerformance p s encoding P J V a sectors product coupled schema n) :
    (readout p s encoding P J V a sectors product coupled schema g n laws q u).1 = u := rfl

end Native
end AASC.SMLatticeContinuation
