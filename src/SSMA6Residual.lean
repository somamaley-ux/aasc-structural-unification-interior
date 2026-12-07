import SSMA5StandingComparison

/-! Same-source A6 residual construction and PSM6 receiving normalization.
Original vacuum/reduction/support/refinement hypotheses remain explicit.
No finished residual ledger, normal form, SR survivor, SM, or Higgs object is
an input. Partial Type-valued reduction witnesses are never selected. -/
namespace AASC.SMA6
open AASC.SMA5
set_option autoImplicit false
variable {I : Type} {D : I}

abbrev Formation (y : OriginalYD I D) :=
  Σ t : OriginalFiniteTest y, OriginalAssembly t

structure BaselineTypes (y : OriginalYD I D) where
  Deformation : y.roles.Domain → Type
  Restoration : y.roles.Domain → Type

structure VacuumProfile (y : OriginalYD I D) (b : BaselineTypes y) (U : y.roles.Domain) where
  carrier : y.roles.fieldCarrier U
  boundary : y.roles.boundary U
  transport : y.roles.transport U
  quotient : y.roles.quotient U
  gauge : y.a1.Presentation U
  deformation : b.Deformation U
  restoration : b.Restoration U

abbrev VacuumFamily (y : OriginalYD I D) (b : BaselineTypes y) :=
  (U : y.roles.Domain) → VacuumProfile y b U

inductive VacuumRole where
  | transition | transport | loop | representation | charge | anomaly
  | carrier | particle | quotient | boundedTransport | boundary | deformation | restoration

/-- Original finite-probe support, not a global vacuum oracle. A Query is an
original admitted finite test payload on t, with its actual answer/status
carrier; no finite universe of all queries, metric or scalar energy is used. -/
structure VacuumSchema (y : OriginalYD I D) (b : BaselineTypes y) where
  Query : OriginalFiniteTest y → VacuumRole → Type
  Answer : (t : OriginalFiniteTest y) → (r : VacuumRole) → Query t r → Type
  answerEq : (t : OriginalFiniteTest y) → (r : VacuumRole) → (q : Query t r) → Setoid (Answer t r q)
  sourceRead : (t : OriginalFiniteTest y) → (r : VacuumRole) → (q : Query t r) → Answer t r q
  vacuumRead : VacuumFamily y b → (t : OriginalFiniteTest y) → (r : VacuumRole) →
    (q : Query t r) → Answer t r q
  VacuumRedescription : VacuumFamily y b → VacuumFamily y b → Type
  NonNull : (U : y.roles.Domain) → VacuumProfile y b U → Type
  LocalizedParticle : (U : y.roles.Domain) → VacuumProfile y b U → Prop

structure VacuumContext {y : OriginalYD I D} {b : BaselineTypes y} (s : VacuumSchema y b) where
  profile : VacuumFamily y b
  nonNull : (U : y.roles.Domain) → s.NonNull U (profile U)
  noLocalizedParticle : ∀ U, ¬ s.LocalizedParticle U (profile U)
  compatible : ∀ t r q, (s.answerEq t r q).r (s.vacuumRead profile t r q) (s.sourceRead t r q)

/-- Actual raw presentations of the SAME physical vacuum, with original
source comparison witnesses fixed before the reduction/residual readers.
A different physical vacuum/branch is not declared equivalent by this type. -/
structure VacuumPresentation {y : OriginalYD I D} {b : BaselineTypes y}
    {s : VacuumSchema y b} (v : VacuumContext s) where
  context : VacuumContext s
  samePhysicalVacuum : PSum (context.profile = v.profile)
    (s.VacuumRedescription v.profile context.profile)
  gaugePresentation : (U : y.roles.Domain) →
    PSum ((v.profile U).gauge = (context.profile U).gauge)
      (A1SourceArrow y.a1 U U (v.profile U).gauge (context.profile U).gauge)

def referenceVacuumPresentation {y : OriginalYD I D} {b : BaselineTypes y}
    {s : VacuumSchema y b} (v : VacuumContext s) : VacuumPresentation v :=
  ⟨v,PSum.inl rfl,fun _ => PSum.inl rfl⟩

inductive SourceChoiceKind where
  | gaugePresentation | vacuumPresentation | representationBasis | chargeNormalization
  | sourceCoordinate | downstreamNotation

/-- Primitive source br operations and their original witness codomains. The
response graph is partial and may have distinct physical branches. Witness
comparison below is only on the original admitted SAME-vacuum/br pairs. -/
structure ReductionData (y : OriginalYD I D) (b : BaselineTypes y)
    (s : VacuumSchema y b) (v : VacuumContext s)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target) where
  RepRaw : Type
  ChargeRaw : Type
  TransitionRaw : Type
  TransportRaw : Type
  LoopRaw : Type
  DeformationRaw : Type
  RestorationRaw : Type
  ChargeQuery : Type
  ChargeAnswer : ChargeQuery → Type
  chargeEq : (q : ChargeQuery) → Setoid (ChargeAnswer q)
  chargeRead : ChargeRaw → (q : ChargeQuery) → ChargeAnswer q
  response : VacuumFamily y b → Formation y → RepRaw → ChargeRaw → Type
  transition : (profile : VacuumFamily y b) → (f : Formation y) → (r : RepRaw) → (c : ChargeRaw) →
    response profile f r c → TransitionRaw
  transport : (profile : VacuumFamily y b) → (f : Formation y) → (r : RepRaw) → (c : ChargeRaw) →
    response profile f r c → TransportRaw
  loop : (profile : VacuumFamily y b) → (f : Formation y) → (r : RepRaw) → (c : ChargeRaw) → response profile f r c → LoopRaw
  deformation : (profile : VacuumFamily y b) → (f : Formation y) → (r : RepRaw) → (c : ChargeRaw) →
    response profile f r c → DeformationRaw
  restoration : (profile : VacuumFamily y b) → (f : Formation y) → (r : RepRaw) → (c : ChargeRaw) →
    response profile f r c → RestorationRaw
  afterLoad : (profile : VacuumFamily y b) → (f : Formation y) → (r : RepRaw) → (c : ChargeRaw) → response profile f r c →
    OriginalLoad y.Degree y.Bulk y.BoundaryLoad y.Counterterm y.Measure
  TransitionSupported : Formation y → RepRaw → ChargeRaw → TransitionRaw → Type
  TransportSupported : Formation y → RepRaw → ChargeRaw → TransportRaw → Type
  LoopSupported : Formation y → RepRaw → ChargeRaw → LoopRaw → Type
  ChargeSupported : (f : Formation y) → y.roles.charge y.target → ChargeRaw → Type
  deformationRelation : DeformationRaw → b.Deformation y.target → Prop
  restorationRelation : RestorationRaw → b.Restoration y.target → Prop
  Branch : Type
  branchEq : Setoid Branch
  branch : (profile : VacuumFamily y b) → (f : Formation y) → (r : RepRaw) → (c : ChargeRaw) →
    response profile f r c → Branch
  comparison : (lv rv : VacuumPresentation v) → (p : OriginalProbe y) →
    (lr : RepRaw) → (lc : ChargeRaw) → response lv.context.profile ⟨p.test,p.left⟩ lr lc →
    (rr : RepRaw) → (rc : ChargeRaw) → response rv.context.profile ⟨p.test,p.right⟩ rr rc → Type
  originalChoice : SourceChoiceKind → (lv rv : VacuumPresentation v) → (p : OriginalProbe y) →
    (lr : RepRaw) → (lc : ChargeRaw) → response lv.context.profile ⟨p.test,p.left⟩ lr lc →
    (rr : RepRaw) → (rc : ChargeRaw) → response rv.context.profile ⟨p.test,p.right⟩ rr rc → Type

  choiceComparison : ∀ (k : SourceChoiceKind) (lv rv : VacuumPresentation v) (p : OriginalProbe y)
    (lr : RepRaw) (lc : ChargeRaw) (lw : response lv.context.profile ⟨p.test,p.left⟩ lr lc)
    (rr : RepRaw) (rc : ChargeRaw) (rw : response rv.context.profile ⟨p.test,p.right⟩ rr rc),
    originalChoice k lv rv p lr lc lw rr rc rw → comparison lv rv p lr lc lw rr rc rw
  choiceBranch : ∀ (k : SourceChoiceKind) (lv rv : VacuumPresentation v) (p : OriginalProbe y)
    (lr : RepRaw) (lc : ChargeRaw) (lw : response lv.context.profile ⟨p.test,p.left⟩ lr lc)
    (rr : RepRaw) (rc : ChargeRaw) (rw : response rv.context.profile ⟨p.test,p.right⟩ rr rc),
    originalChoice k lv rv p lr lc lw rr rc rw → branchEq.r
      (branch lv.context.profile ⟨p.test,p.left⟩ lr lc lw)
      (branch rv.context.profile ⟨p.test,p.right⟩ rr rc rw)

variable {y : OriginalYD I D} {b : BaselineTypes y} {s : VacuumSchema y b}
  {v : VacuumContext s}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}

structure Occurrence (p : ReductionData y b s v assemble) where
  vacuum : VacuumPresentation v
  input : Formation y
  representation : p.RepRaw
  charge : p.ChargeRaw
  witness : p.response vacuum.context.profile input representation charge

def chargeSetoid (p : ReductionData y b s v assemble) : Setoid p.ChargeRaw where
  r a b := ∀ q, (p.chargeEq q).r (p.chargeRead a q) (p.chargeRead b q)
  iseqv := ⟨fun a q => (p.chargeEq q).refl (p.chargeRead a q),
    fun h q => (p.chargeEq q).symm (h q),
    fun h k q => (p.chargeEq q).trans (h q) (k q)⟩

abbrev ChargeClass (p : ReductionData y b s v assemble) := Quotient (chargeSetoid p)

def chargeClass (p : ReductionData y b s v assemble) (c : p.ChargeRaw) : ChargeClass p :=
  Quotient.mk _ c

theorem charge_class_eq_iff (p : ReductionData y b s v assemble) (a b : p.ChargeRaw) :
    chargeClass p a = chargeClass p b ↔
      ∀ q, (p.chargeEq q).r (p.chargeRead a q) (p.chargeRead b q) := by
  constructor
  · intro h
    exact @Quotient.exact _ (chargeSetoid p) a b h
  · intro h
    exact @Quotient.sound _ (chargeSetoid p) a b h

structure ResidualDatum (p : ReductionData y b s v assemble) where
  carrier : y.roles.fieldCarrier y.target
  particle : y.roles.particle y.target
  quotient : y.roles.quotient y.target
  boundary : y.roles.boundary y.target
  classification : y.roles.classification y.target
  standing : y.roles.standing y.target
  representation : p.RepRaw
  charge : ChargeClass p
  transition : p.TransitionRaw
  transport : p.TransportRaw
  loop : p.LoopRaw
  deformation : p.DeformationRaw
  restoration : p.RestorationRaw

/-- The residual is COMPUTED from the actual same-source graph witness.
Unreduced components use their supplied source representatives; physical
standing is later normalized by the original residual probes. -/
def reducedDatum (p : ReductionData y b s v assemble) (o : Occurrence p) : ResidualDatum p :=
  let old := assemble o.input.1 o.input.2
  { carrier := old.fieldCarrier, particle := old.particle, quotient := old.quotient,
    boundary := old.boundary, classification := old.classification, standing := old.standing,
    representation := o.representation, charge := chargeClass p o.charge,
    transition := p.transition o.vacuum.context.profile o.input o.representation o.charge o.witness,
    transport := p.transport o.vacuum.context.profile o.input o.representation o.charge o.witness,
    loop := p.loop o.vacuum.context.profile o.input o.representation o.charge o.witness,
    deformation := p.deformation o.vacuum.context.profile o.input o.representation o.charge o.witness,
    restoration := p.restoration o.vacuum.context.profile o.input o.representation o.charge o.witness }

/-- Dependent image retains the actual Type-valued occurrence, not a chosen
representative of a quotient or only an existential proof of provenance. -/
abbrev ResidualImage (p : ReductionData y b s v assemble) :=
  Σ d : ResidualDatum p, {o : Occurrence p // reducedDatum p o = d}

def presentResidual (p : ReductionData y b s v assemble) (o : Occurrence p) : ResidualImage p :=
  ⟨reducedDatum p o, ⟨o,rfl⟩⟩

theorem residual_image_is_same_reduction (p : ReductionData y b s v assemble) (x : ResidualImage p) :
    reducedDatum p x.2.val = x.1 := x.2.property

theorem residual_particle_is_source_particle (p : ReductionData y b s v assemble) (o : Occurrence p) :
    (reducedDatum p o).particle = (assemble o.input.1 o.input.2).particle := rfl

theorem residual_boundary_is_source_boundary (p : ReductionData y b s v assemble) (o : Occurrence p) :
    (reducedDatum p o).boundary = (assemble o.input.1 o.input.2).boundary := rfl

/-- Full original residual closure from A6 and PSM1–5, fixed before Higgs/SM
labels. Its status/graph-valued answers retain the source domain/failure data.
BeforeDomain restricts genuine pre/post response comparison; no total pre-read
or equality between unrelated raw Rep/Charge types is required. -/
structure ResidualSchema (p : ReductionData y b s v assemble) where
  Query : LedgerRole → Type
  Answer : (r : LedgerRole) → Query r → Type
  answerEq : (r : LedgerRole) → (q : Query r) → Setoid (Answer r q)
  read : ResidualDatum p → (r : LedgerRole) → (q : Query r) → Answer r q
  BeforeDomain : Formation y → (r : LedgerRole) → Query r → Type
  beforeRead : (f : Formation y) → (r : LedgerRole) → (q : Query r) → BeforeDomain f r q → Answer r q

structure OrderWitness (p : ReductionData y b s v assemble) (w : ResidualSchema p) where
  occurrence : Occurrence p
  role : LedgerRole
  query : w.Query role
  beforeDomain : w.BeforeDomain occurrence.input role query
  changed : ¬ (w.answerEq role query).r
    (w.beforeRead occurrence.input role query beforeDomain)
    (w.read (reducedDatum p occurrence) role query)

structure LiftedAnomalyProbe (p : ReductionData y b s v assemble) where
  source : OriginalProbe y
  leftVacuum : VacuumPresentation v
  rightVacuum : VacuumPresentation v
  leftRepresentation : p.RepRaw
  leftCharge : p.ChargeRaw
  leftWitness : p.response leftVacuum.context.profile ⟨source.test,source.left⟩ leftRepresentation leftCharge
  rightRepresentation : p.RepRaw
  rightCharge : p.ChargeRaw
  rightWitness : p.response rightVacuum.context.profile ⟨source.test,source.right⟩ rightRepresentation rightCharge
  comparison : p.comparison leftVacuum rightVacuum source leftRepresentation leftCharge leftWitness
    rightRepresentation rightCharge rightWitness
  sameBranch : p.branchEq.r
    (p.branch leftVacuum.context.profile ⟨source.test,source.left⟩ leftRepresentation leftCharge leftWitness)
    (p.branch rightVacuum.context.profile ⟨source.test,source.right⟩ rightRepresentation rightCharge rightWitness)

def leftOccurrence {p : ReductionData y b s v assemble} (a : LiftedAnomalyProbe p) : Occurrence p :=
  ⟨a.leftVacuum,⟨a.source.test,a.source.left⟩,a.leftRepresentation,a.leftCharge,a.leftWitness⟩

def rightOccurrence {p : ReductionData y b s v assemble} (a : LiftedAnomalyProbe p) : Occurrence p :=
  ⟨a.rightVacuum,⟨a.source.test,a.source.right⟩,a.rightRepresentation,a.rightCharge,a.rightWitness⟩

/-- The ORIGINAL full family of unphysical source choices uses actual
source/graph witnesses and is independent of ResidualSchema/answer equality.
The source relation retains the same physical branch/guard via probe.sameBranch.
Neither its admission nor any source lift is selected by residual neutrality. -/
structure SourceChoiceChange (p : ReductionData y b s v assemble) where
  kind : SourceChoiceKind
  source : OriginalProbe y
  leftVacuum : VacuumPresentation v
  rightVacuum : VacuumPresentation v
  leftRepresentation : p.RepRaw
  leftCharge : p.ChargeRaw
  leftWitness : p.response leftVacuum.context.profile ⟨source.test,source.left⟩ leftRepresentation leftCharge
  rightRepresentation : p.RepRaw
  rightCharge : p.ChargeRaw
  rightWitness : p.response rightVacuum.context.profile ⟨source.test,source.right⟩ rightRepresentation rightCharge
  witness : p.originalChoice kind leftVacuum rightVacuum source
    leftRepresentation leftCharge leftWitness rightRepresentation rightCharge rightWitness

def SourceChoiceChange.probe {p : ReductionData y b s v assemble} (c : SourceChoiceChange p) :
    LiftedAnomalyProbe p :=
  { source := c.source, leftVacuum := c.leftVacuum, rightVacuum := c.rightVacuum,
    leftRepresentation := c.leftRepresentation, leftCharge := c.leftCharge, leftWitness := c.leftWitness,
    rightRepresentation := c.rightRepresentation, rightCharge := c.rightCharge, rightWitness := c.rightWitness,
    comparison := p.choiceComparison c.kind c.leftVacuum c.rightVacuum c.source
      c.leftRepresentation c.leftCharge c.leftWitness c.rightRepresentation c.rightCharge c.rightWitness c.witness,
    sameBranch := p.choiceBranch c.kind c.leftVacuum c.rightVacuum c.source
      c.leftRepresentation c.leftCharge c.leftWitness c.rightRepresentation c.rightCharge c.rightWitness c.witness }

def ResidualStanding (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (a b : ResidualDatum p) : Prop := originalStanding w.answerEq w.read a b

/-- Original A6 admission laws on ACTUAL operation values. This receives no
finished Res, NF, neutral residual certificate, mass or SR survivor. -/
structure ReductionLaws (p : ReductionData y b s v assemble) (w : ResidualSchema p) where
  detected : OrderWitness p w
  sameDomain : ∀ o : Occurrence p, o.input.2.load = y.baselineLoad ∧
    p.afterLoad o.vacuum.context.profile o.input o.representation o.charge o.witness = y.baselineLoad
  transitionCompatible : (o : Occurrence p) →
    p.TransitionSupported o.input o.representation o.charge (reducedDatum p o).transition
  transportCompatible : (o : Occurrence p) →
    p.TransportSupported o.input o.representation o.charge (reducedDatum p o).transport
  loopCompatible : (o : Occurrence p) →
    p.LoopSupported o.input o.representation o.charge (reducedDatum p o).loop
  chargeCompatible : (o : Occurrence p) → p.ChargeSupported o.input
    (assemble o.input.1 o.input.2).charge o.charge
  deformationCompatible : ∀ o : Occurrence p, p.deformationRelation
    (reducedDatum p o).deformation (v.profile y.target).deformation
  restorationCompatible : ∀ o : Occurrence p, p.restorationRelation
    (reducedDatum p o).restoration (v.profile y.target).restoration
  quotientStable : ∀ a : LiftedAnomalyProbe p,
    originalStanding (y.boundaryFamily.answerEq y.target) (y.boundaryFamily.read y.target)
      (assemble a.source.test a.source.left) (assemble a.source.test a.source.right) →
    ResidualStanding p w (reducedDatum p (leftOccurrence a)) (reducedDatum p (rightOccurrence a))

def NoHiddenGaugeChoice (p : ReductionData y b s v assemble) (w : ResidualSchema p) : Prop :=
  ∀ c : SourceChoiceChange p,
    originalStanding (y.boundaryFamily.answerEq y.target) (y.boundaryFamily.read y.target)
      (assemble c.probe.source.test c.probe.source.left)
      (assemble c.probe.source.test c.probe.source.right) →
    ResidualStanding p w (reducedDatum p (leftOccurrence c.probe))
      (reducedDatum p (rightOccurrence c.probe))

structure AdmissibleReduction (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    extends ReductionLaws p w where
  noHiddenGaugeChoice : NoHiddenGaugeChoice p w

def constructAdmissibleReduction (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (laws : ReductionLaws p w) : AdmissibleReduction p w :=
  { toReductionLaws := laws,
    noHiddenGaugeChoice := fun c h => laws.quotientStable c.probe h }

abbrev ResidualNormalForm (p : ReductionData y b s v assemble) (w : ResidualSchema p) :=
  StandingClass (sourceNormalizedRead w.answerEq (fun x : ResidualImage p => w.read x.1))

def normalizeResidual (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (x : ResidualImage p) : ResidualNormalForm p w :=
  standingClass (sourceNormalizedRead w.answerEq (fun x : ResidualImage p => w.read x.1)) x

theorem residual_normal_form_exact (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (a b : ResidualImage p) :
    normalizeResidual p w a = normalizeResidual p w b ↔ ResidualStanding p w a.1 b.1 :=
  (standing_class_eq_iff _ a b).trans (normalized_standing_iff_original _ _ a b)

def residualRead (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (r : LedgerRole) (q : w.Query r) : ResidualNormalForm p w → Quotient (w.answerEq r q) :=
  standingRead (sourceNormalizedRead w.answerEq (fun x : ResidualImage p => w.read x.1)) r q

theorem residual_readback (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (o : Occurrence p) (r : LedgerRole) (q : w.Query r) :
    residualRead p w r q (normalizeResidual p w (presentResidual p o)) =
      Quotient.mk (w.answerEq r q) (w.read (reducedDatum p o) r q) := rfl

theorem original_A5_derives_residual_anomaly_neutrality
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (admitted : AdmissibleReduction p w)
    (physicalAdmission : OriginalAssemblyStanding y assemble) (a : LiftedAnomalyProbe p) :
    normalizeResidual p w (presentResidual p (leftOccurrence a)) =
      normalizeResidual p w (presentResidual p (rightOccurrence a)) := by
  have sourceNeutral := bound_original_A5_neutrality y assemble physicalAdmission a.source
  have sourceStanding := (source_normalized_neutral_iff_original
    (y.boundaryFamily.answerEq y.target) (y.boundaryFamily.read y.target)
    assemble (interpretedOriginalProbe a.source)).mp sourceNeutral
  exact (residual_normal_form_exact p w _ _).mpr (admitted.quotientStable a sourceStanding)

theorem original_source_choices_add_no_residual_standing
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (admitted : AdmissibleReduction p w) (physicalAdmission : OriginalAssemblyStanding y assemble)
    (c : SourceChoiceChange p) :
    normalizeResidual p w (presentResidual p (leftOccurrence c.probe)) =
      normalizeResidual p w (presentResidual p (rightOccurrence c.probe)) :=
  original_A5_derives_residual_anomaly_neutrality p w admitted physicalAdmission c.probe

theorem residual_normal_form_inhabited
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (admitted : AdmissibleReduction p w) : Nonempty (ResidualNormalForm p w) :=
  ⟨normalizeResidual p w (presentResidual p admitted.detected.occurrence)⟩

theorem no_unwitnessed_residual_distinction
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (a b : ResidualImage p) (agree : ResidualStanding p w a.1 b.1) :
    normalizeResidual p w a = normalizeResidual p w b :=
  (residual_normal_form_exact p w a b).mpr agree

theorem no_coarser_witness_preserving_receiver
    (p : ReductionData y b s v assemble) (w : ResidualSchema p) {X : Type}
    (receive : ResidualImage p → X)
    (readX : X → (r : LedgerRole) → (q : w.Query r) → Quotient (w.answerEq r q))
    (readback : ∀ x r q, readX (receive x) r q = Quotient.mk (w.answerEq r q) (w.read x.1 r q))
    (a b : ResidualImage p) (same : receive a = receive b) :
    normalizeResidual p w a = normalizeResidual p w b := by
  apply (residual_normal_form_exact p w a b).mpr
  intro r q
  apply Quotient.exact
  exact (readback a r q).symm.trans ((congrArg (fun x => readX x r q) same).trans (readback b r q))

/-- The charge reader descends to the CONSTRUCTED residual charge quotient;
it does not select a raw charge representative. -/
def chargeReadClass (p : ReductionData y b s v assemble) (q : p.ChargeQuery) :
    ChargeClass p → Quotient (p.chargeEq q) :=
  Quotient.lift (fun c => Quotient.mk (p.chargeEq q) (p.chargeRead c q))
    (fun a b h => @Quotient.sound _ (p.chargeEq q) (p.chargeRead a q) (p.chargeRead b q) (h q))

/-- Original SAME-source PSM1–5/refinement carriers and active maps. Retained
is the ORIGINAL admitted refinement domain; failed/guarded source candidates
are not forced into it. No global coverage/nonemptiness gate is imposed. -/
structure OriginalRefinementData (p : ReductionData y b s v assemble) (w : ResidualSchema p) where
  Retained : ResidualImage p → Prop
  retainedChoiceInvariant : ∀ c : SourceChoiceChange p,
    Retained (presentResidual p (leftOccurrence c.probe)) ↔
      Retained (presentResidual p (rightOccurrence c.probe))
  LieNormal : Type
  LieProbe : Type
  LieAnswer : LieProbe → Type
  lieEq : (q : LieProbe) → Setoid (LieAnswer q)
  lieNormalize : (x : ResidualImage p) → Retained x → LieNormal
  sourceLieRead : ResidualDatum p → (q : LieProbe) → LieAnswer q
  normalLieRead : LieNormal → (q : LieProbe) → LieAnswer q
  lieReadback : ∀ (x : ResidualImage p) (h : Retained x) q,
    (lieEq q).r (normalLieRead (lieNormalize x h) q) (sourceLieRead x.1 q)
  lieWitnessFidelity : ∀ (x z : ResidualImage p), Retained x → Retained z →
    ResidualStanding p w x.1 z.1 → ∀ q, (lieEq q).r (sourceLieRead x.1 q) (sourceLieRead z.1 q)
  lieCondition : LieNormal → Prop
  lieLaw : ∀ x : ResidualImage p, (h : Retained x) → lieCondition (lieNormalize x h)
  SectorStatus : Type
  sectorStatus : (x : ResidualImage p) → Retained x → SectorStatus
  IncidenceWitness : ResidualDatum p → SectorStatus → Type
  sourceIncidence : (x : ResidualImage p) → (h : Retained x) → IncidenceWitness x.1 (sectorStatus x h)
  productCondition : SectorStatus → Prop
  productLaw : ∀ x : ResidualImage p, (h : Retained x) → productCondition (sectorStatus x h)
  RepNormal : Type
  RepProbe : Type
  RepAnswer : RepProbe → Type
  repEq : (q : RepProbe) → Setoid (RepAnswer q)
  repNormalEq : Setoid RepNormal
  normalizeRep : (x : ResidualImage p) → Retained x → RepNormal
  sourceRepRead : p.RepRaw → (q : RepProbe) → RepAnswer q
  normalRepRead : RepNormal → (q : RepProbe) → RepAnswer q
  repReadback : ∀ (x : ResidualImage p) (h : Retained x) q,
    (repEq q).r (normalRepRead (normalizeRep x h) q) (sourceRepRead x.1.representation q)
  repExact : ∀ (x z : ResidualImage p) (hx : Retained x) (hz : Retained z),
    repNormalEq.r (normalizeRep x hx) (normalizeRep z hz) ↔
      ∀ q, (repEq q).r (sourceRepRead x.1.representation q) (sourceRepRead z.1.representation q)
  repWitnessFidelity : ∀ (x z : ResidualImage p), Retained x → Retained z →
    ResidualStanding p w x.1 z.1 →
      ∀ q, (repEq q).r (sourceRepRead x.1.representation q) (sourceRepRead z.1.representation q)
  representationCondition : RepNormal → Prop
  representationLaw : ∀ (x : ResidualImage p) (h : Retained x),
    representationCondition (normalizeRep x h)
  ChargeNormal : Type
  chargeNormalEq : Setoid ChargeNormal
  normalizeCharge : (x : ResidualImage p) → Retained x → ChargeNormal
  normalChargeRead : ChargeNormal → (q : p.ChargeQuery) → Quotient (p.chargeEq q)
  chargeReadback : ∀ (x : ResidualImage p) (h : Retained x) q,
    normalChargeRead (normalizeCharge x h) q = chargeReadClass p q x.1.charge
  chargeExact : ∀ (x z : ResidualImage p) (hx : Retained x) (hz : Retained z),
    chargeNormalEq.r (normalizeCharge x hx) (normalizeCharge z hz) ↔ x.1.charge = z.1.charge
  chargeWitnessFidelity : ∀ (x z : ResidualImage p), Retained x → Retained z →
    ResidualStanding p w x.1 z.1 → ∀ q, chargeReadClass p q x.1.charge = chargeReadClass p q z.1.charge
  chargeCondition : ChargeNormal → Prop
  chargeLaw : ∀ x : ResidualImage p, (h : Retained x) → chargeCondition (normalizeCharge x h)
  admittedWitness : ResidualDatum p → (r : LedgerRole) → w.Query r → Prop
  vacuumSupported : VacuumFamily y b → ResidualDatum p → (r : LedgerRole) → w.Query r → Prop
  vacuumLaw : ∀ (x : ResidualImage p), Retained x → ∀ r q, admittedWitness x.1 r q →
    vacuumSupported v.profile x.1 r q
  atInterface : (Σ U : y.roles.Domain, Σ V : y.roles.Domain, y.a1.Interface U V) →
    (Σ r : LedgerRole, w.Query r) → Prop
  interfaceWitnesses : (Σ U : y.roles.Domain, Σ V : y.roles.Domain, y.a1.Interface U V) →
    List (Σ r : LedgerRole, w.Query r)
  finitePresentation : ∀ d q, atInterface d q → q ∈ interfaceWitnesses d
  AnomalyCoordinate : Type
  anomalyEq : Setoid AnomalyCoordinate
  zero : AnomalyCoordinate
  AnomalyDomain : LiftedAnomalyProbe p → Type
  anomalyCoordinate : (a : LiftedAnomalyProbe p) → AnomalyDomain a → AnomalyCoordinate
  anomalyRefinement : ∀ (a : LiftedAnomalyProbe p) (d : AnomalyDomain a),
    Retained (presentResidual p (leftOccurrence a)) →
    Retained (presentResidual p (rightOccurrence a)) →
    ResidualStanding p w (reducedDatum p (leftOccurrence a)) (reducedDatum p (rightOccurrence a)) →
    anomalyEq.r (anomalyCoordinate a d) zero

abbrev RefinedCandidate (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) := {x : ResidualImage p // ref.Retained x}

abbrev RefinedNormalForm (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) :=
  StandingClass (sourceNormalizedRead w.answerEq
    (fun x : RefinedCandidate p w ref => w.read x.val.1))

def normalizeRefined (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) (x : RefinedCandidate p w ref) : RefinedNormalForm p w ref :=
  standingClass (sourceNormalizedRead w.answerEq
    (fun x : RefinedCandidate p w ref => w.read x.val.1)) x

theorem refined_normal_form_exact (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) (a b : RefinedCandidate p w ref) :
    normalizeRefined p w ref a = normalizeRefined p w ref b ↔
    ResidualStanding p w a.val.1 b.val.1 :=
  (standing_class_eq_iff _ a b).trans (normalized_standing_iff_original _ _ a b)

structure RefinedAnomalyProbe (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) where
  source : LiftedAnomalyProbe p
  leftRetained : ref.Retained (presentResidual p (leftOccurrence source))
  rightRetained : ref.Retained (presentResidual p (rightOccurrence source))
  coordinateDomain : ref.AnomalyDomain source

theorem original_residual_PSM5_coordinates_neutral
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (admitted : AdmissibleReduction p w) (ref : OriginalRefinementData p w)
    (physicalAdmission : OriginalAssemblyStanding y assemble) (a : RefinedAnomalyProbe p w ref) :
    ref.anomalyEq.r (ref.anomalyCoordinate a.source a.coordinateDomain) ref.zero :=
  ref.anomalyRefinement a.source a.coordinateDomain a.leftRetained a.rightRetained
    ((residual_normal_form_exact p w _ _).mp
      (original_A5_derives_residual_anomaly_neutrality p w admitted physicalAdmission a.source))

theorem refined_original_choices_add_no_standing
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (admitted : AdmissibleReduction p w) (ref : OriginalRefinementData p w)
    (physicalAdmission : OriginalAssemblyStanding y assemble) (c : SourceChoiceChange p)
    (hl : ref.Retained (presentResidual p (leftOccurrence c.probe))) :
    normalizeRefined p w ref ⟨presentResidual p (leftOccurrence c.probe),hl⟩ =
      normalizeRefined p w ref ⟨presentResidual p (rightOccurrence c.probe),(ref.retainedChoiceInvariant c).mp hl⟩ :=
  (refined_normal_form_exact p w ref _ _).mpr
    ((residual_normal_form_exact p w _ _).mp
      (original_source_choices_add_no_residual_standing p w admitted physicalAdmission c))

theorem retained_refinement_has_a_normal_form
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) (x : RefinedCandidate p w ref) :
    Nonempty (RefinedNormalForm p w ref) := ⟨normalizeRefined p w ref x⟩

/-- SR6 residual INPUT-side projections, never a full survivor. Exact earlier
S2–S5/source/shared-ledger attachments and all their guards remain open. -/
def sr6Arena (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) := RefinedNormalForm p w ref

def sr6VacBase : VacuumFamily y b := v.profile

def sr6ResLedger (p : ReductionData y b s v assemble) := ResidualImage p

def sr6Reduction (p : ReductionData y b s v assemble) := p.response

theorem charge_class_separated_by_original_replies
    (p : ReductionData y b s v assemble) (a b : ChargeClass p)
    (h : ∀ q, chargeReadClass p q a = chargeReadClass p q b) : a = b := by
  refine Quotient.inductionOn₂ a b ?_ h
  intro x z agree
  apply @Quotient.sound _ (chargeSetoid p) x z
  intro q
  exact Quotient.exact (agree q)

theorem normalized_representation_respects_original
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) (a b : RefinedCandidate p w ref)
    (h : ResidualStanding p w a.val.1 b.val.1) :
    ref.repNormalEq.r (ref.normalizeRep a.val a.property) (ref.normalizeRep b.val b.property) :=
  (ref.repExact a.val b.val a.property b.property).mpr
    (ref.repWitnessFidelity a.val b.val a.property b.property h)

theorem normalized_charge_respects_original
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) (a b : RefinedCandidate p w ref)
    (h : ResidualStanding p w a.val.1 b.val.1) :
    ref.chargeNormalEq.r (ref.normalizeCharge a.val a.property) (ref.normalizeCharge b.val b.property) :=
  (ref.chargeExact a.val b.val a.property b.property).mpr
    (charge_class_separated_by_original_replies p _ _
      (ref.chargeWitnessFidelity a.val b.val a.property b.property h))

def sr6ResRepresentation (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) : RefinedNormalForm p w ref → Quotient ref.repNormalEq :=
  Quotient.lift (fun x : RefinedCandidate p w ref => Quotient.mk ref.repNormalEq (ref.normalizeRep x.val x.property))
    (fun a b h => @Quotient.sound _ ref.repNormalEq _ _
      (normalized_representation_respects_original p w ref a b
        ((normalized_standing_iff_original _ _ a b).mp h)))

def sr6ResCharge (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) : RefinedNormalForm p w ref → Quotient ref.chargeNormalEq :=
  Quotient.lift (fun x : RefinedCandidate p w ref => Quotient.mk ref.chargeNormalEq (ref.normalizeCharge x.val x.property))
    (fun a b h => @Quotient.sound _ ref.chargeNormalEq _ _
      (normalized_charge_respects_original p w ref a b
        ((normalized_standing_iff_original _ _ a b).mp h)))

theorem sr6ResAnomaly (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (admitted : AdmissibleReduction p w) (ref : OriginalRefinementData p w)
    (physicalAdmission : OriginalAssemblyStanding y assemble) (a : RefinedAnomalyProbe p w ref) :
    ref.anomalyEq.r (ref.anomalyCoordinate a.source a.coordinateDomain) ref.zero :=
  original_residual_PSM5_coordinates_neutral p w admitted ref physicalAdmission a

def sr6OrderWitness (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (admitted : AdmissibleReduction p w) : OrderWitness p w := admitted.detected

def sr6DeformationBaseline (p : ReductionData y b s v assemble)
    (w : ResidualSchema p) (admitted : AdmissibleReduction p w) (o : Occurrence p) :
    {z : p.DeformationRaw // p.deformationRelation z (v.profile y.target).deformation} :=
  ⟨(reducedDatum p o).deformation,admitted.deformationCompatible o⟩

theorem residual_restoration_baseline_retained (p : ReductionData y b s v assemble)
    (w : ResidualSchema p) (admitted : AdmissibleReduction p w) (o : Occurrence p) :
    p.restorationRelation (reducedDatum p o).restoration (v.profile y.target).restoration :=
  admitted.restorationCompatible o

theorem SR6_representation_port_retains_source_normal_form
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) (x : RefinedCandidate p w ref) :
    sr6ResRepresentation p w ref (normalizeRefined p w ref x) =
      Quotient.mk ref.repNormalEq (ref.normalizeRep x.val x.property) := rfl

theorem SR6_charge_port_retains_source_normalization
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) (x : RefinedCandidate p w ref) :
    sr6ResCharge p w ref (normalizeRefined p w ref x) =
      Quotient.mk ref.chargeNormalEq (ref.normalizeCharge x.val x.property) := rfl

end AASC.SMA6
