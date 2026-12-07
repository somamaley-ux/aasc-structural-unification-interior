import SSMOriginalPassiveRatio

/-! Original A4 sec2.4/Defs4.2–4.6 and A6/PSM6 source receiving join.
The actual original whole Formation is received upstream. Its local occurrence
index is CONSTRUCTED from the actual vertex, particle class and original
classification graph at kappa=(U,Phi,sigma,chi,beta); no opaque index/f selector.
The actual original reduction receipt has input definitionally that SAME f.
The WHOLE original eight-slot V is retained; its native NF projection is computed
from its own raw source/refinement without any qualification argument.
Original A4/PSM3 operational data, per-application realization, source-before
extraction and A6/PSM6 admission/refinement laws remain conditional ORIGINAL
inputs. No finished source-to-NF square or fullSR4 certificate is received.
This is a bounded J3 source-indexed receiving construction, not unconditional
physical existence, all13PSM6iff, fullKres, feature retirement or root closure. -/
namespace AASC.SMPreparedSource
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment AASC.SMAbelianAction
  AASC.SMAuthoritativeRatio
set_option autoImplicit false
variable {I : Type} {D : I} {y : OriginalYD I D}

/-- Original source state/excitation-class outputs. Classifies is the original
partial classification graph, not a selector or a theorem that every local
presentation has particle standing. These are received earlier-source primitives. -/
structure OriginalParticleInputs (y : OriginalYD I D) where
  State : (U : y.roles.Domain) → y.roles.fieldCarrier U → Type
  stateOf : (U : y.roles.Domain) → (a : y.a1.Presentation U) →
    State U (y.localData U a).fieldCarrier
  ParticleClass : y.roles.Domain → Type
  Classifies : (U : y.roles.Domain) → y.roles.particle U → (phi : y.roles.fieldCarrier U) →
    State U phi → y.roles.classification U → y.roles.standing U → ParticleClass U → Type

structure Kappa (k : OriginalParticleInputs y) (U : y.roles.Domain) where
  carrier : y.roles.fieldCarrier U
  state : k.State U carrier
  classification : y.roles.classification U
  status : y.roles.standing U

def formationKappa (k : OriginalParticleInputs y) (f : Formation y)
    (n : Fin f.1.localCount) : Kappa k (f.1.region n) where
  carrier := (y.localData _ (f.2.presentation n)).fieldCarrier
  state := k.stateOf _ (f.2.presentation n)
  classification := (y.localData _ (f.2.presentation n)).classification
  status := (y.localData _ (f.2.presentation n)).standing

/-- SOURCE-DEFINED before qualification: actual finite formation vertex, pi,
and original pi/kappa classification receipt. Domain and kappa are computed. -/
def ParticleIndex (k : OriginalParticleInputs y) (f : Formation y) :=
  Σ n : Fin f.1.localCount, Σ pi : k.ParticleClass (f.1.region n),
    k.Classifies (f.1.region n) (y.localData _ (f.2.presentation n)).particle
      (formationKappa k f n).carrier
      (formationKappa k f n).state (formationKappa k f n).classification
      (formationKappa k f n).status pi

/-- Actual original A4 comparison carrier/probes at pi,U. No canonical E state
is selected from a formation, and no all-E/global-preparation coverage is added. -/
structure OriginalResponseFamily (k : OriginalParticleInputs y) (f : Formation y) where
  sourceLedger : y.roles.charge y.target
  sameSource : sourceLedger = y.anchors.charge
  E : ParticleIndex k f → Type
  Query : LedgerRole → Type
  Answer : (r : LedgerRole) → Query r → Type
  answerEq : (r : LedgerRole) → (q : Query r) → Setoid (Answer r q)
  W_R : (i : ParticleIndex k f) → E i → (r : LedgerRole) → (q : Query r) → Answer r q

def originalResponse {k : OriginalParticleInputs y} {f : Formation y}
    (r : OriginalResponseFamily k f) : OriginalResponseSource y where
  sourceLedger := r.sourceLedger
  sameSource := r.sameSource
  ParticleLocalIndex := ParticleIndex k f
  E := r.E
  Query := r.Query
  Answer := r.Answer
  answerEq := r.answerEq
  W_R := r.W_R

variable {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}

/-- Actual ORIGINAL br graph occurrence, not a finished residual object.
Its representation/charge are REDUCED outputs; input remains f. -/
structure ReductionAt (p : ReductionData y b vs v assemble) (f : Formation y) where
  vacuum : VacuumPresentation v
  representation : p.RepRaw
  charge : p.ChargeRaw
  witness : p.response vacuum.context.profile f representation charge

def ReductionAt.occurrence {p : ReductionData y b vs v assemble} {f : Formation y}
    (r : ReductionAt p f) : Occurrence p :=
  ⟨r.vacuum,f,r.representation,r.charge,r.witness⟩

/-- One ORIGINAL full preparation/reduction context. No target point, NF value,
final normalization equation or SR4 survivor is a field. Original A6 admission
and source refinement conditions stay at their explicit conditional boundary. -/
structure OriginalPreparation (y : OriginalYD I D) where
  formation : Formation y
  particles : OriginalParticleInputs y
  responses : OriginalResponseFamily particles formation
  baselineTypes : BaselineTypes y
  vacuumSchema : VacuumSchema y baselineTypes
  vacuum : VacuumContext vacuumSchema
  assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target
  reduction : ReductionData y baselineTypes vacuumSchema vacuum assemble
  schema : ResidualSchema reduction
  admitted : AdmissibleReduction reduction schema
  refinement : OriginalRefinementData reduction schema
  actual : ReductionAt reduction formation
  retained : refinement.Retained (presentResidual reduction actual.occurrence)

def source (d : OriginalPreparation y) : OriginalResponseSource y := originalResponse d.responses

def occurrence (d : OriginalPreparation y) : Occurrence d.reduction := d.actual.occurrence

def candidate (d : OriginalPreparation y) : RefinedCandidate d.reduction d.schema d.refinement :=
  ⟨presentResidual d.reduction (occurrence d),d.retained⟩

def residual (d : OriginalPreparation y) : RefinedNormalForm d.reduction d.schema d.refinement :=
  normalizeRefined d.reduction d.schema d.refinement (candidate d)

/-- A derived reader on the ACTUAL native NF, using the original normalized
charge computation. Its descent is PROVED; no NF readback bridge is a field. -/
def normalChargeReply (d : OriginalPreparation y) (q : d.reduction.ChargeQuery) :
    RefinedNormalForm d.reduction d.schema d.refinement → Quotient (d.reduction.chargeEq q) :=
  Quotient.lift
    (fun x : RefinedCandidate d.reduction d.schema d.refinement =>
      d.refinement.normalChargeRead (d.refinement.normalizeCharge x.val x.property) q)
    (fun x z h => by
      change d.refinement.normalChargeRead (d.refinement.normalizeCharge x.val x.property) q =
        d.refinement.normalChargeRead (d.refinement.normalizeCharge z.val z.property) q
      rw [d.refinement.chargeReadback x.val x.property q,
        d.refinement.chargeReadback z.val z.property q]
      exact d.refinement.chargeWitnessFidelity x.val z.val x.property z.property
        ((normalized_standing_iff_original d.schema.answerEq
          (fun a : RefinedCandidate d.reduction d.schema d.refinement => d.schema.read a.val.1) x z).mp h) q)

theorem normalized_charge_reply_is_actual_reduced_reply (d : OriginalPreparation y)
    (q : d.reduction.ChargeQuery) : normalChargeReply d q (residual d) =
    Quotient.mk (d.reduction.chargeEq q) (d.reduction.chargeRead (occurrence d).charge q) :=
  d.refinement.chargeReadback (candidate d).val (candidate d).property q

/-- Complete ORIGINAL unused output carriers, at the SAME actual residual
origin and shared ResRef primitives. These are the actual whole source objects
(including their domains/statuses/readers/operations), not a label, flag, a
chosen native query or a theorem claiming native ref probes are complete.
Receiving them is the original qualified-upstream-output boundary, not their
unconditional construction or fullPSM6iff. Arbitrary carriers do not establish
that source interpretation or physical standing. -/
structure OriginalResidualCarriers (d : OriginalPreparation y) (Z : Type) where
  Unbr : ResidualImage d.reduction → Type
  RedRep : (r : OriginalRefinementData d.reduction d.schema) →
    (x : ResidualImage d.reduction) → r.Retained x → Type
  RedCh : (r : OriginalRefinementData d.reduction d.schema) →
    (x : ResidualImage d.reduction) → r.Retained x → Type
  ResAnom : Z → ResidualImage d.reduction → Type

/-- Structured ORIGINAL full source V under its original hypotheses. The Res
origin and associated ResRef are exposed in preparation; complete Unbr, RedRep,
RedCh and original Z/Res-generated ResAnom objects are kept WHOLE. The other four
canonical slots are the actual GVac/AdmBreak/Res/mu0 projections below. There is
NO NF value or finished FullV->NF equation among the inputs. -/
structure OriginalFullV (d : OriginalPreparation y) (Z : Type)
    (carriers : OriginalResidualCarriers d Z) where
  sourceZ : Z
  unbr : carriers.Unbr (candidate d).val
  redRep : carriers.RedRep d.refinement (candidate d).val (candidate d).property
  redCh : carriers.RedCh d.refinement (candidate d).val (candidate d).property
  resAnom : carriers.ResAnom sourceZ (candidate d).val

/- Schemas/origin are fixed source-context parameters, as in the original
fixed-D module. Actual whole payload values remain DATA of universe Type0.
The exposed context is exact; it is not inferred recoverable from the NF. -/
variable {d : OriginalPreparation y} {Z : Type} {F : OriginalResidualCarriers d Z}

def OriginalFullV.preparation (_V : OriginalFullV d Z F) : OriginalPreparation y := d

def OriginalFullV.anomalyType (_V : OriginalFullV d Z F) : Type := Z

def OriginalFullV.carriers (_V : OriginalFullV d Z F) : OriginalResidualCarriers d Z := F

def GVac (V : OriginalFullV d Z F) := V.preparation.vacuum

def AdmBreak (V : OriginalFullV d Z F) := V.preparation.admitted

/-- Full source/operation/refinement family AND this actual retained producer
occurrence. It is not replaced by the selected charge NF. -/
def Res (V : OriginalFullV d Z F) := (V.preparation,candidate V.preparation)

def Unbr (V : OriginalFullV d Z F) := V.unbr

/-- Keep the full original output, actual normalized view and whole shared
primitive packet (all its source maps, domains, statuses and readers). -/
def RedRep (V : OriginalFullV d Z F) :=
  (V.redRep,V.preparation.refinement.normalizeRep
    (candidate V.preparation).val (candidate V.preparation).property,V.preparation.refinement)

def RedCh (V : OriginalFullV d Z F) :=
  (V.redCh,V.preparation.refinement.normalizeCharge
    (candidate V.preparation).val (candidate V.preparation).property,V.preparation.refinement)

/-- Entire ORIGINAL Z/Res-generated output, not just the native ref.AnomalyDomain
family or a single neutral coordinate. Original sourceZ is also retained. -/
def ResAnom (V : OriginalFullV d Z F) := (V.sourceZ,V.resAnom)

/-- Original baseline itself. Reduced baseline support is a separate value. -/
def mu0 (V : OriginalFullV d Z F) := (V.preparation.vacuum.profile y.target).deformation

/-- Computed ONLY from this full source packet's own Res origin/retention and
associated RedRep/RedCh refinement primitives. No free FullV->NF bridge. -/
def nfProjection (V : OriginalFullV d Z F) :
    RefinedNormalForm V.preparation.reduction V.preparation.schema V.preparation.refinement :=
  normalizeRefined (Res V).1.reduction (Res V).1.schema (RedCh V).2.2 (Res V).2

/-- Identity forgetful map retains the WHOLE original output, not its NF view. -/
def forgetOriginalV (V : OriginalFullV d Z F) : OriginalFullV d Z F := V

theorem full_source_identity_preserves_every_original_observer
    (V : OriginalFullV d Z F) {A : Type} (read : OriginalFullV d Z F → A) :
    read (forgetOriginalV V) = read V := rfl

/-- Other ORIGINAL module operations, indexed by the actual source response.
Residual and sourceZ are installed from the full original V, not free replacements. -/
structure OriginalModuleInputs (src : OriginalResponseSource y) where
  SectorLedger : Type
  ProductStatus : SectorLedger → Type
  CoupledLedger : SectorLedger → Type
  ProductRole : (s : SectorLedger) → ProductStatus s → CoupledLedger s → Type
  Algebra : Type
  algebraQualified : Algebra → Prop
  V : Algebra → src.ParticleLocalIndex → Type
  alpha : (a : Algebra) → (i : src.ParticleLocalIndex) →
    src.E i → V a i → Type
  algebraRead : (a : Algebra) → (i : src.ParticleLocalIndex) → V a i →
    (r : LedgerRole) → (q : src.Query r) → src.Answer r q
  alphaPreserves : ∀ a i e v, alpha a i e v → ∀ r q,
    (src.answerEq r q).r (src.W_R i e r q) (algebraRead a i v r q)
  retainedResponse : (a : Algebra) → NativeResponse src (V a) (alpha a) → Prop
  repLedger : Algebra → y.roles.representation y.target
  repLedgerSource : ∀ a, repLedger a = y.anchors.representation
  chLedger : Algebra → y.roles.charge y.target
  chLedgerSource : ∀ a, chLedger a = src.sourceLedger
  productIncidence : (s : SectorLedger) → (p : ProductStatus s) → (c : CoupledLedger s) →
    (a : Algebra) → NativeResponse src (V a) (alpha a) → ProductRole s p c → Type
  chargeQualified : AbelianRefinement src.chargeSite → Prop
  DefBase : Type


def modules (V : OriginalFullV d Z F) (a : OriginalModuleInputs (source V.preparation)) : SourceModules y where
  responseSource := source V.preparation
  Residual := OriginalFullV d Z F
  Anomaly := V.anomalyType
  SectorLedger := a.SectorLedger
  ProductStatus := a.ProductStatus
  CoupledLedger := a.CoupledLedger
  ProductRole := a.ProductRole
  Algebra := a.Algebra
  algebraQualified := a.algebraQualified
  V := a.V
  alpha := a.alpha
  algebraRead := a.algebraRead
  alphaPreserves := a.alphaPreserves
  retainedResponse := a.retainedResponse
  repLedger := a.repLedger
  repLedgerSource := a.repLedgerSource
  chLedger := a.chLedger
  chLedgerSource := a.chLedgerSource
  productIncidence := a.productIncidence
  chargeQualified := a.chargeQualified
  DefBase := a.DefBase
/-- Earlier original source outputs, with NO residual value to supply. -/
structure OriginalCoreInputs (m : SourceModules y) where
  sectors : m.SectorLedger
  product : m.ProductStatus sectors
  coupled : m.CoupledLedger sectors
  A : {a : m.Algebra // m.algebraQualified a}
  baseline : m.DefBase
  productCoverage : ∀ z : m.Response A.val, m.retainedResponse A.val z →
    Nonempty (Σ r : m.ProductRole sectors product coupled,
      m.productIncidence sectors product coupled A.val z r)

def core (V : OriginalFullV d Z F) (a : OriginalModuleInputs (source V.preparation))
    (c : OriginalCoreInputs (modules V a)) : ResponseCore (modules V a) where
  sectors := c.sectors
  product := c.product
  coupled := c.coupled
  A := c.A
  Z := V.sourceZ
  residual := V
  baseline := c.baseline
  productCoverage := c.productCoverage

/-- Actual original A6 support witness: its input charge is ASSEMBLED BEFORE
reduction; its output charge is the raw REDUCED graph value. They are not equated. -/
def originalChargeSupport (d : OriginalPreparation y) :
    d.reduction.ChargeSupported d.formation
      (d.assemble d.formation.1 d.formation.2).charge (occurrence d).charge :=
  d.admitted.chargeCompatible (occurrence d)

/-- Original source-before extraction/query law, fixed independently of NF/Q/
qualification. It has no final normalized answer, equality or survival field.
Domain is the ORIGINAL actual before-query domain, never selected after success. -/
structure OriginalBeforePort (d : OriginalPreparation y) where
  Probe : Type
  role : Probe → LedgerRole
  sourceQuery : (b : Probe) → d.responses.Query (role b)
  residualQuery : Probe → d.reduction.ChargeQuery
  extract : (b : Probe) → d.responses.Answer (role b) (sourceQuery b) →
    d.reduction.ChargeAnswer (residualQuery b)
  extractRespects : ∀ b x z, (d.responses.answerEq (role b) (sourceQuery b)).r x z →
    (d.reduction.chargeEq (residualQuery b)).r (extract b x) (extract b z)
  Domain : Probe → (i : ParticleIndex d.particles d.formation) → d.responses.E i → Type
  originalBeforeRead : y.roles.charge y.target → (b : Probe) →
    d.reduction.ChargeAnswer (residualQuery b)
  sourceBeforeLaw : ∀ b i e, Domain b i e →
    (d.reduction.chargeEq (residualQuery b)).r
      (extract b (d.responses.W_R i e (role b) (sourceQuery b)))
      (originalBeforeRead (d.assemble d.formation.1 d.formation.2).charge b)

def extractAnswer {d : OriginalPreparation y} (p : OriginalBeforePort d) (b : p.Probe) :
    Quotient (d.responses.answerEq (p.role b) (p.sourceQuery b)) →
      Quotient (d.reduction.chargeEq (p.residualQuery b)) :=
  Quotient.lift (fun x => Quotient.mk (d.reduction.chargeEq (p.residualQuery b)) (p.extract b x))
    (fun x z h => Quotient.sound (p.extractRespects b x z h))

/-- Only the actual reduced baseline support, NOT the full original DefBase. -/
def reducedBaselineSupport (d : OriginalPreparation y) :=
  sr6DeformationBaseline d.reduction d.schema d.admitted (occurrence d)

variable {V : OriginalFullV d Z F} {a : OriginalModuleInputs (source V.preparation)}
  {c : OriginalCoreInputs (modules V a)}
variable {s : SourceRatioProgramme (core V a c)}
  {g : OriginalQualifications (modules V a)}
  {rest : OriginalChargeRest (modules V a).chargeSite}

/-- Original per-application data construct SourceInputAt, then565 receives
it on THIS already source-defined, originally qualified point. No updated C. -/
def preparedInput {i : ParticleIndex V.preparation.particles V.preparation.formation}
    {z : (modules V a).V c.A.val i} (e : V.preparation.responses.E i)
    (alpha : (modules V a).alpha c.A.val i e z)
    (kept : (modules V a).retainedResponse c.A.val ⟨i,e,z,alpha⟩)
    (role : (modules V a).ProductRole c.sectors c.product c.coupled)
    (witness : (modules V a).productIncidence c.sectors c.product c.coupled c.A.val
      ⟨i,e,z,alpha⟩ role) : SourceInputAt (core V a c) i z :=
  ⟨e,alpha,kept,role,witness⟩

def receivePreparedInput (q : OriginalSourceQualification g rest s)
    {i : ParticleIndex V.preparation.particles V.preparation.formation} {z : (modules V a).V c.A.val i}
    (u : SourceInputAt (core V a c) i z) : RepresentationUse (receivePoint q) :=
  receiveInput q u

/-- Domain, carrier, sigma, chi and beta are extracted from the SAME actual
formation local presentation; the source index also retains pi/classification. -/
def useKappa (q : OriginalSourceQualification g rest s) (u : RepresentationUse (receivePoint q)) :=
  formationKappa V.preparation.particles V.preparation.formation u.response.index.1

def useParticle (q : OriginalSourceQualification g rest s) (u : RepresentationUse (receivePoint q)) :=
  u.response.index.2.1

def useParticleLedger (q : OriginalSourceQualification g rest s)
    (u : RepresentationUse (receivePoint q)) :=
  (y.localData _ (V.preparation.formation.2.presentation u.response.index.1)).particle

def useClassification (q : OriginalSourceQualification g rest s) (u : RepresentationUse (receivePoint q)) :=
  u.response.index.2.2

theorem prepared_occurrence_uses_original_formation (d0 : OriginalPreparation y) :
    (occurrence d0).input = d0.formation := rfl

theorem qualified_point_retains_entire_original_V
    (q : OriginalSourceQualification g rest s) : (receivePoint q).parent.val.V = V := rfl

theorem qualified_point_native_NF_is_computed_from_same_occurrence
    (q : OriginalSourceQualification g rest s) :
    nfProjection (receivePoint q).parent.val.V = normalizeRefined V.preparation.reduction V.preparation.schema V.preparation.refinement
      ⟨presentResidual V.preparation.reduction (occurrence V.preparation),V.preparation.retained⟩ := rfl

theorem all_eight_original_V_slots_are_retained
    (q : OriginalSourceQualification g rest s) :
    GVac (receivePoint q).parent.val.V = GVac V ∧
    AdmBreak (receivePoint q).parent.val.V = AdmBreak V ∧
    Res (receivePoint q).parent.val.V = Res V ∧
    Unbr (receivePoint q).parent.val.V = Unbr V ∧
    RedRep (receivePoint q).parent.val.V = RedRep V ∧
    RedCh (receivePoint q).parent.val.V = RedCh V ∧
    ResAnom (receivePoint q).parent.val.V = ResAnom V ∧
    mu0 (receivePoint q).parent.val.V = mu0 V := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem source_qualified_charge_and_whole_DefBase_are_unchanged
    (q : OriginalSourceQualification g rest s) :
    (receivePoint q).parent.val.C = ⟨authoritativeCharge rest s,q.psm4⟩ ∧
      (receivePoint q).parent.val.DefBase = c.baseline := ⟨rfl,rfl⟩

theorem prepared_use_kappa_is_actual_local_data
    (q : OriginalSourceQualification g rest s) (u : RepresentationUse (receivePoint q)) :
    (useKappa q u).carrier =
      (y.localData _ (V.preparation.formation.2.presentation u.response.index.1)).fieldCarrier ∧
    (useKappa q u).classification =
      (y.localData _ (V.preparation.formation.2.presentation u.response.index.1)).classification ∧
    (useKappa q u).status =
      (y.localData _ (V.preparation.formation.2.presentation u.response.index.1)).standing := ⟨rfl,rfl,rfl⟩

def beforeReply (q : OriginalSourceQualification g rest s) (p : OriginalBeforePort V.preparation)
    (b : p.Probe) (u : RepresentationUse (receivePoint q)) :=
  extractAnswer p b ((receivePoint q).parent.val.C.val.Q.read
    (coordinateValue u) (p.role b) (p.sourceQuery b))

def afterReply (q : OriginalSourceQualification g rest s) (p : OriginalBeforePort V.preparation) (b : p.Probe) :=
  normalChargeReply V.preparation (p.residualQuery b) (nfProjection ((receivePoint q).parent.val.V))

theorem before_reply_is_actual_original_input_reply
    (q : OriginalSourceQualification g rest s) (p : OriginalBeforePort V.preparation)
    (b : p.Probe) (u : RepresentationUse (receivePoint q))
    (h : p.Domain b u.response.index u.response.original) :
    beforeReply q p b u = Quotient.mk (V.preparation.reduction.chargeEq (p.residualQuery b))
      (p.originalBeforeRead (V.preparation.assemble V.preparation.formation.1 V.preparation.formation.2).charge b) := by
  unfold beforeReply
  rw [projected_coordinate_preserves_original_response_witness u (p.role b) (p.sourceQuery b)]
  apply Quotient.sound
  have raw := (modules V a).responseChargeReadback c.A.val u.response (p.role b) (p.sourceQuery b)
  exact (V.preparation.reduction.chargeEq (p.residualQuery b)).trans
    ((V.preparation.reduction.chargeEq (p.residualQuery b)).symm (p.extractRespects b _ _ raw))
    (p.sourceBeforeLaw b u.response.index u.response.original h)

theorem after_reply_is_actual_original_reduced_reply
    (q : OriginalSourceQualification g rest s) (p : OriginalBeforePort V.preparation) (b : p.Probe) :
    afterReply q p b = Quotient.mk (V.preparation.reduction.chargeEq (p.residualQuery b))
      (V.preparation.reduction.chargeRead (occurrence V.preparation).charge (p.residualQuery b)) :=
  normalized_charge_reply_is_actual_reduced_reply V.preparation (p.residualQuery b)

theorem before_after_difference_iff_actual_source_difference
    (q : OriginalSourceQualification g rest s) (p : OriginalBeforePort V.preparation)
    (b : p.Probe) (u : RepresentationUse (receivePoint q))
    (h : p.Domain b u.response.index u.response.original) :
    beforeReply q p b u ≠ afterReply q p b ↔
      Quotient.mk (V.preparation.reduction.chargeEq (p.residualQuery b))
        (p.originalBeforeRead (V.preparation.assemble V.preparation.formation.1 V.preparation.formation.2).charge b) ≠
      Quotient.mk (V.preparation.reduction.chargeEq (p.residualQuery b))
        (V.preparation.reduction.chargeRead (occurrence V.preparation).charge (p.residualQuery b)) := by
  rw [before_reply_is_actual_original_input_reply q p b u h,
    after_reply_is_actual_original_reduced_reply q p b]

/-- The actual SR6 charge port is consumed on THIS computed same-point V. -/
theorem point_charge_port_retains_original_normalization
    (q : OriginalSourceQualification g rest s) :
    sr6ResCharge V.preparation.reduction V.preparation.schema V.preparation.refinement (nfProjection ((receivePoint q).parent.val.V)) =
      Quotient.mk V.preparation.refinement.chargeNormalEq
        (V.preparation.refinement.normalizeCharge (candidate V.preparation).val (candidate V.preparation).property) :=
  SR6_charge_port_retains_source_normalization V.preparation.reduction V.preparation.schema V.preparation.refinement (candidate V.preparation)

def preparedReadout (q : OriginalSourceQualification g rest s) (p : OriginalBeforePort V.preparation)
    (b : p.Probe) (u : RepresentationUse (receivePoint q))
    (h : p.Domain b u.response.index u.response.original) :=
  (u,forgetOriginalV (receivePoint q).parent.val.V,useKappa q u,useParticleLedger q u,useParticle q u,useClassification q u,occurrence V.preparation,h,
    originalChargeSupport V.preparation,beforeReply q p b u,afterReply q p b)

theorem prepared_readout_retains_the_exact_original_use
    (q : OriginalSourceQualification g rest s) (p : OriginalBeforePort V.preparation)
    (b : p.Probe) (u : RepresentationUse (receivePoint q))
    (h : p.Domain b u.response.index u.response.original) :
    (preparedReadout q p b u h).1 = u := rfl


end AASC.SMPreparedSource
