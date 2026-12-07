import SSMOriginalComponentRefinement

/-!
SR3 Defs6.1-6.2/8.1: the full declared source inventory and its carrier-use
restriction. The source owns the carrier, alpha, independent input reader,
partial operations and original declaration graphs BEFORE native qualification.
This file constructs the native retained-use/product-incidence fields and
derives the native Kprod coverage obligation from the ORIGINAL full-feature
Kprod premise. It does not define/prove the other fifteen SR3 predicates,
construct a complete S3 survivor, a canonical Book/Sol comparison, RSM/OY or N2.

The per-kind records below are RAW source declarations, not admissibility
certificates. Their source interpretation, completeness, authority and earlier
PSM qualification remain original conditional inputs. No field named Supports,
no arbitrary SR3 qualification family, no native coverage certificate and no
chosen product role is received.
-/
namespace AASC.SMOriginalSR3CarrierIncidence
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader
  AASC.SMContextAlgebraicReader
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}

/-- Actual original AlgRef carrier/realization and independent whole neutral
reader. The large package is external; its source AlgebraIndex remains Type0.
Reader preservation is PSM3 Th5.2, not obtained from a successful action. -/
structure CarrierData (p : Protocol R) where
  AlgebraIndex : Type
  V : AlgebraIndex → SourceSite (programme p) → Type
  alpha : (a : AlgebraIndex) → (site : SourceSite (programme p)) →
    R.E site.val.1 site.val.2 → V a site → Type
  WV : (a : AlgebraIndex) → (site : SourceSite (programme p)) →
    ClassifiedContext k site.val.1 site.val.2 → V a site →
    (r : LedgerRole) → (q : p.AD r) → Reply p r q
  CarrierAt : AlgebraIndex → SourceSite (programme p) → Type
  carrierUse : (a : AlgebraIndex) → (site : SourceSite (programme p)) →
    ClassifiedContext k site.val.1 site.val.2 →
    (e : R.E site.val.1 site.val.2) → (v : V a site) → alpha a site e v →
    CarrierAt a site → Type
  witnessLaw : ∀ a site ctx e v, alpha a site e v → ∀ r q,
    (replyEq p r q).r (read p ⟨site.val.1,site.val.2,ctx,e⟩ r q)
      (WV a site ctx v r q)

def nativeFamily {p : Protocol R} (c : CarrierData p) :
    NativeFamily (programme p) where
  Algebra := c.AlgebraIndex
  V := c.V
  alpha := c.alpha


/-- The ORIGINAL represented carrier-use fibre, before preparation or native
qualification. A successful application is not required. In particular original
status-only and pure carrier uses are retained. No formation preimage is chosen. -/
structure RepresentedUse {p : Protocol R} (c : CarrierData p) where
  algebra : c.AlgebraIndex
  site : SourceSite (programme p)
  context : ClassifiedContext k site.val.1 site.val.2
  original : R.E site.val.1 site.val.2
  realized : c.V algebra site
  realization : c.alpha algebra site original realized
  carrier : c.CarrierAt algebra site
  receipt : c.carrierUse algebra site context original realized realization carrier

def RepresentedUse.frame {p : Protocol R} {c : CarrierData p}
    (u : RepresentedUse c) : SourceFrame R :=
  ⟨u.site.val.1,u.site.val.2,u.context,u.original⟩

/-- The ORIGINAL A6 primitive response/effect/choice graphs, now on the
source's OWN represented carrier-use fibre. No finished reduction, normal form,
qualification, SR/SM survivor or output comparison is an input. -/
structure RawA6 {p : Protocol R} (c : CarrierData p) (b : BaselineTypes y)
    (s : VacuumSchema y b) (v : VacuumContext s)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target) where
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
  response : VacuumFamily y b → Formation y → (RepresentedUse c) → ChargeRaw → Type
  transition : (profile : VacuumFamily y b) → (f : Formation y) → (r : RepresentedUse c) → (c : ChargeRaw) →
    response profile f r c → TransitionRaw
  transport : (profile : VacuumFamily y b) → (f : Formation y) → (r : RepresentedUse c) → (c : ChargeRaw) →
    response profile f r c → TransportRaw
  loop : (profile : VacuumFamily y b) → (f : Formation y) → (r : RepresentedUse c) → (c : ChargeRaw) → response profile f r c → LoopRaw
  deformation : (profile : VacuumFamily y b) → (f : Formation y) → (r : RepresentedUse c) → (c : ChargeRaw) →
    response profile f r c → DeformationRaw
  restoration : (profile : VacuumFamily y b) → (f : Formation y) → (r : RepresentedUse c) → (c : ChargeRaw) →
    response profile f r c → RestorationRaw
  afterLoad : (profile : VacuumFamily y b) → (f : Formation y) → (r : RepresentedUse c) → (c : ChargeRaw) → response profile f r c →
    OriginalLoad y.Degree y.Bulk y.BoundaryLoad y.Counterterm y.Measure
  TransitionSupported : Formation y → (RepresentedUse c) → ChargeRaw → TransitionRaw → Type
  TransportSupported : Formation y → (RepresentedUse c) → ChargeRaw → TransportRaw → Type
  LoopSupported : Formation y → (RepresentedUse c) → ChargeRaw → LoopRaw → Type
  ChargeSupported : (f : Formation y) → y.roles.charge y.target → ChargeRaw → Type
  deformationRelation : DeformationRaw → b.Deformation y.target → Prop
  restorationRelation : RestorationRaw → b.Restoration y.target → Prop
  Branch : Type
  branchEq : Setoid Branch
  branch : (profile : VacuumFamily y b) → (f : Formation y) → (r : RepresentedUse c) → (c : ChargeRaw) →
    response profile f r c → Branch
  comparison : (lv rv : VacuumPresentation v) → (p : OriginalProbe y) →
    (lr : RepresentedUse c) → (lc : ChargeRaw) → response lv.context.profile ⟨p.test,p.left⟩ lr lc →
    (rr : RepresentedUse c) → (rc : ChargeRaw) → response rv.context.profile ⟨p.test,p.right⟩ rr rc → Type
  originalChoice : SourceChoiceKind → (lv rv : VacuumPresentation v) → (p : OriginalProbe y) →
    (lr : RepresentedUse c) → (lc : ChargeRaw) → response lv.context.profile ⟨p.test,p.left⟩ lr lc →
    (rr : RepresentedUse c) → (rc : ChargeRaw) → response rv.context.profile ⟨p.test,p.right⟩ rr rc → Type

  choiceComparison : ∀ (k : SourceChoiceKind) (lv rv : VacuumPresentation v) (p : OriginalProbe y)
    (lr : RepresentedUse c) (lc : ChargeRaw) (lw : response lv.context.profile ⟨p.test,p.left⟩ lr lc)
    (rr : RepresentedUse c) (rc : ChargeRaw) (rw : response rv.context.profile ⟨p.test,p.right⟩ rr rc),
    originalChoice k lv rv p lr lc lw rr rc rw → comparison lv rv p lr lc lw rr rc rw
  choiceBranch : ∀ (k : SourceChoiceKind) (lv rv : VacuumPresentation v) (p : OriginalProbe y)
    (lr : RepresentedUse c) (lc : ChargeRaw) (lw : response lv.context.profile ⟨p.test,p.left⟩ lr lc)
    (rr : RepresentedUse c) (rc : ChargeRaw) (rw : response rv.context.profile ⟨p.test,p.right⟩ rr rc),
    originalChoice k lv rv p lr lc lw rr rc rw → branchEq.r
      (branch lv.context.profile ⟨p.test,p.left⟩ lr lc lw)
      (branch rv.context.profile ⟨p.test,p.right⟩ rr rc rw)

def nativeReduction {p : Protocol R} {c : CarrierData p} {b : BaselineTypes y}
    {s : VacuumSchema y b} {v : VacuumContext s}
    {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
    (n : RawA6 c b s v assemble) : ReductionData y b s v assemble where
  RepRaw := RepresentedUse c
  ChargeRaw := n.ChargeRaw
  TransitionRaw := n.TransitionRaw
  TransportRaw := n.TransportRaw
  LoopRaw := n.LoopRaw
  DeformationRaw := n.DeformationRaw
  RestorationRaw := n.RestorationRaw
  ChargeQuery := n.ChargeQuery
  ChargeAnswer := n.ChargeAnswer
  chargeEq := n.chargeEq
  chargeRead := n.chargeRead
  response := n.response
  transition := n.transition
  transport := n.transport
  loop := n.loop
  deformation := n.deformation
  restoration := n.restoration
  afterLoad := n.afterLoad
  TransitionSupported := n.TransitionSupported
  TransportSupported := n.TransportSupported
  LoopSupported := n.LoopSupported
  ChargeSupported := n.ChargeSupported
  deformationRelation := n.deformationRelation
  restorationRelation := n.restorationRelation
  Branch := n.Branch
  branchEq := n.branchEq
  branch := n.branch
  comparison := n.comparison
  originalChoice := n.originalChoice
  choiceComparison := n.choiceComparison
  choiceBranch := n.choiceBranch

/-- Original source hypotheses at this SAME newly constructed A6 ledger.
Admission is derived from ReductionLaws by the accepted A6 construction. -/
structure SourceContext {p : Protocol R} (c : CarrierData p) where
  formation : Formation y
  baselineTypes : BaselineTypes y
  vacuumSchema : VacuumSchema y baselineTypes
  vacuum : VacuumContext vacuumSchema
  assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target
  raw : RawA6 c baselineTypes vacuumSchema vacuum assemble
  schema : ResidualSchema (nativeReduction raw)
  laws : ReductionLaws (nativeReduction raw) schema
  refinement : OriginalRefinementData (nativeReduction raw) schema
  actual : ReductionAt (nativeReduction raw) formation
  retained : refinement.Retained (presentResidual (nativeReduction raw) actual.occurrence)

def sourcePreparation {p : Protocol R} {c : CarrierData p}
    (g : SourceContext c) : OriginalPreparation y where
  formation := g.formation
  particles := k
  responses := responseFamily (programme p g.formation) (output p g.formation)
  baselineTypes := g.baselineTypes
  vacuumSchema := g.vacuumSchema
  vacuum := g.vacuum
  assemble := g.assemble
  reduction := nativeReduction g.raw
  schema := g.schema
  admitted := constructAdmissibleReduction (nativeReduction g.raw) g.schema g.laws
  refinement := g.refinement
  actual := g.actual
  retained := g.retained

theorem original_represented_uses_are_prequalification_data
    {p : Protocol R} {c : CarrierData p} (g : SourceContext c) :
    (sourcePreparation g).reduction.RepRaw = RepresentedUse c := rfl

theorem source_admission_is_constructed_from_original_laws
    {p : Protocol R} {c : CarrierData p} (g : SourceContext c) :
    (sourcePreparation g).admitted.toReductionLaws = g.laws := rfl

def source_occurrence_retains_its_actual_carrier_use
    {p : Protocol R} {c : CarrierData p} (g : SourceContext c)
    (o : Occurrence (sourcePreparation g).reduction) :
    c.carrierUse o.representation.algebra o.representation.site
      o.representation.context o.representation.original o.representation.realized
      o.representation.realization o.representation.carrier := o.representation.receipt


/-- Actual remaining original source tests, not arbitrary query labels.
Unused original tests may have empty operation licences. -/
def allOriginalTests (R : ResponseGraphs k) :
    AASC.SMOriginalComponentRefinement.OriginalOperands R where
  Sub := fun _ _ _ _ _ => PEmpty
  Chiral := fun _ _ _ _ _ => PEmpty
  Probe := R.OriginalTest
  subTest := fun _ _ _ _ _ h => nomatch h
  chiralTest := fun _ _ _ _ _ h => nomatch h
  probeTest := fun _ _ _ _ _ h => h

/-- The source's already licensed transition/transport/loop and component
payload on those LITERAL carrier projections. This is an upstream PSM3 input,
not construction of its physical existence or of a full SR3 survivor. -/
structure AlgRefInput (p : Protocol R) where
  carriers : CarrierData p
  actions : AASC.SMOriginalPSM3ActionBinding.RawActions p (nativeFamily carriers)
  actionLaws : AASC.SMOriginalPSM3ActionBinding.Admissible p
    (nativeFamily carriers) actions
  operands : AASC.SMOriginalComponentRefinement.OriginalOperands R
  components : AASC.SMOriginalComponentRefinement.RawComponents p
    (nativeFamily carriers) operands
  componentLaws : AASC.SMOriginalComponentRefinement.OriginalComponentLaws p
    (nativeFamily carriers) operands components
  extra : AASC.SMOriginalComponentRefinement.RawComponents p
    (nativeFamily carriers) (allOriginalTests R)
  extraLaws : AASC.SMOriginalComponentRefinement.OriginalComponentLaws p
    (nativeFamily carriers) (allOriginalTests R) extra

def refinement {p : Protocol R} (a : AlgRefInput p) :
    AASC.SMOriginalComponentRefinement.Refinement p where
  actions := ⟨nativeFamily a.carriers,a.actions,a.actionLaws⟩
  operands := a.operands
  components := a.components
  originalLaws := a.componentLaws


variable (p : Protocol R) (x : AlgRefInput p) (a : x.carriers.AlgebraIndex)

inductive OwnedUse (p : Protocol R) (x : AlgRefInput p) (input : SourceSite (programme p))
    (ctx : ClassifiedContext k input.val.1 input.val.2)
    (target : SourceSite (programme p)) where
  | action : AASC.SMOriginalPSM3ActionBinding.OriginalUse p input target → OwnedUse p x input ctx target
  | component : AASC.SMOriginalComponentRefinement.ComponentUse x.operands
      input.val.1 input.val.2 ctx target.val.1 target.val.2 → OwnedUse p x input ctx target
  | originalTest : R.OriginalTest input.val.1 input.val.2 ctx target.val.1 target.val.2 →
      OwnedUse p x input ctx target

def ownedCall {input target : SourceSite (programme p)}
    {ctx : ClassifiedContext k input.val.1 input.val.2}
    (u : OwnedUse p x input ctx target) :
    Call R.OriginalTest input.val.1 input.val.2 ctx target.val.1 target.val.2 :=
  match u with
  | .action z => AASC.SMOriginalPSM3ActionBinding.nativeCall p ctx z
  | .component z => AASC.SMOriginalComponentRefinement.nativeCall x.operands z
  | .originalTest z => .sourceTest z

def ownedOperation {input target : SourceSite (programme p)}
    {ctx : ClassifiedContext k input.val.1 input.val.2}
    (u : OwnedUse p x input ctx target)
    (outCtx : ClassifiedContext k target.val.1 target.val.2) :
    AASC.SMOriginalPSM3ActionBinding.RawOperation p (nativeFamily x.carriers) a input target :=
  match u with
  | .action z => x.actions.operation a input ctx target z outCtx
  | .component z => x.components.operation a input ctx target z outCtx
  | .originalTest z => x.extra.operation a input ctx target (.probe z) outCtx

/-- Raw, partial algebraic map. No scalar/field/Hilbert structure or total
operation availability is imposed. -/
structure PartialMap (X Y : Type) where
  Domain : X → Prop
  value : (x : X) → Domain x → Y

/-- A declaration has its neutral request and carrier/context operands before
any result or conventional label. Its WHOLE original native graph and status
are computed below from Protocol; no selected reply is supplied. -/
structure OperationDeclaration (p : Protocol R) (x : AlgRefInput p) (a : x.carriers.AlgebraIndex) where
  input : SourceSite (programme p)
  target : SourceSite (programme p)
  inputContext : ClassifiedContext k input.val.1 input.val.2
  outputContext : ClassifiedContext k target.val.1 target.val.2
  role : LedgerRole
  query : p.AD role
  use : OwnedUse p x input inputContext target

def OperationDeclaration.algebraic (o : OperationDeclaration p x a) :=
  ownedOperation p x a o.use o.outputContext


def applicationFrame {s : SourceFrame R} {r : LedgerRole} {q : p.AD r}
    (x : Application p s r q) : SourceFrame R :=
  ⟨p.target s r q x.domain,p.targetParticle s r q x.domain,
    x.result.context,x.result.response⟩

def OperationDeclaration.nativeGraph (o : OperationDeclaration p x a)
    (e : R.E o.input.val.1 o.input.val.2)
    (out : R.E o.target.val.1 o.target.val.2) : Type :=
  Σ app : Application p ⟨o.input.val.1,o.input.val.2,o.inputContext,e⟩ o.role o.query,
    PLift (HEq (p.call ⟨o.input.val.1,o.input.val.2,o.inputContext,e⟩
      o.role o.query app.domain) (ownedCall p x o.use)) ×
    PLift (applicationFrame p app =
      ⟨o.target.val.1,o.target.val.2,o.outputContext,out⟩)

def OperationDeclaration.nativeStatus (o : OperationDeclaration p x a)
    (e : R.E o.input.val.1 o.input.val.2) (status : p.Status o.role o.query) : Type :=
  p.StatusGraph ⟨o.input.val.1,o.input.val.2,o.inputContext,e⟩ o.role o.query status

structure SubcarrierDeclaration where
  operation : OperationDeclaration p x a
  member : (site : SourceSite (programme p)) → x.carriers.V a site → Prop

/-- Source joint recipe, retaining factors, actual native assembly relation,
one original request, and its partial algebraic assembly. The assembly graph
is an original source relation; it supplies neither a selector nor an output
alpha lift. A declaration may fail later source qualification. -/
structure JointDeclaration where
  Part : Type
  factorSite : Part → SourceSite (programme p)
  factorContext : (i : Part) →
    ClassifiedContext k (factorSite i).val.1 (factorSite i).val.2
  operation : OperationDeclaration p x a
  nativeAssembly : ((i : Part) → R.E (factorSite i).val.1 (factorSite i).val.2) →
    R.E operation.input.val.1 operation.input.val.2 → Type
  algebraicAssembly : PartialMap ((i : Part) → x.carriers.V a (factorSite i))
    (x.carriers.V a operation.input)

def JointDeclaration.nativeGraph (j : JointDeclaration p x a)
    (input : (i : j.Part) → R.E (j.factorSite i).val.1 (j.factorSite i).val.2)
    (out : R.E j.operation.target.val.1 j.operation.target.val.2) : Type :=
  Σ assembled : R.E j.operation.input.val.1 j.operation.input.val.2,
    j.nativeAssembly input assembled ×
      OperationDeclaration.nativeGraph p x a j.operation assembled out

structure SumDeclaration where
  joint : JointDeclaration p x a
  inclusion : (i : joint.Part) → PartialMap (x.carriers.V a (joint.factorSite i))
    (x.carriers.V a joint.operation.target)
  projection : (i : joint.Part) → PartialMap (x.carriers.V a joint.operation.target)
    (x.carriers.V a (joint.factorSite i))

/-- Original alternative presentation operands are retained, not certified
adequate or selected. Minimality/nonseparability is still an original tensor
qualification duty; this raw signature does not assert it. -/
structure TensorDeclaration where
  joint : JointDeclaration p x a
  IndependentPresentation : Type
  independent : IndependentPresentation → JointDeclaration p x a
  independentInput : (t : IndependentPresentation) →
    ((i : joint.Part) → R.E (joint.factorSite i).val.1 (joint.factorSite i).val.2) →
    ((i : (independent t).Part) →
      R.E ((independent t).factorSite i).val.1 ((independent t).factorSite i).val.2)
  SumPresentation : Type
  sumPresentation : SumPresentation → SumDeclaration p x a

structure DualDeclaration where
  operation : OperationDeclaration p x a
  left : SourceSite (programme p)
  right : SourceSite (programme p)
  PairingValue : Type
  pairing : PartialMap (x.carriers.V a left × x.carriers.V a right) PairingValue
  nativePairing : R.E left.val.1 left.val.2 → R.E right.val.1 right.val.2 →
    PairingValue → Type

/-- Arbitrary original branch set, not a forced two-branch or weak/chiral
assignment. Each branch retains its actual partial operation/probe. -/
structure AsymmetricDeclaration where
  Branch : Type
  parent : SourceSite (programme p)
  branchOperation : Branch → OperationDeclaration p x a
  sourceRestriction : (b : Branch) → PartialMap (x.carriers.V a parent)
    (x.carriers.V a (branchOperation b).input)

structure RealizedDirection (site : SourceSite (programme p)) where
  context : ClassifiedContext k site.val.1 site.val.2
  original : R.E site.val.1 site.val.2
  realized : x.carriers.V a site
  realization : x.carriers.alpha a site original realized

structure DimensionDeclaration where
  Direction : Type
  site : SourceSite (programme p)
  direction : Direction → RealizedDirection p x a site

structure MultiplicityDeclaration
    (CarrierAt : SourceSite (programme p) → Type) where
  Copy : Type
  carrier : Copy → Σ site : SourceSite (programme p), CarrierAt site




/-- An invocation on the literal source frame carried by the subject.
There is no independent subject plus a finished comparison map. -/
structure Invocation (u : RepresentedUse x.carriers) where
  target : SourceSite (programme p)
  outputContext : ClassifiedContext k target.val.1 target.val.2
  role : LedgerRole
  query : p.AD role
  use : OwnedUse p x u.site u.context target

def Invocation.operation {u : RepresentedUse x.carriers} (i : Invocation p x u) :
    OperationDeclaration p x u.algebra where
  input := u.site
  target := i.target
  inputContext := u.context
  outputContext := i.outputContext
  role := i.role
  query := i.query
  use := i.use

def Invocation.nativeGraph {u : RepresentedUse x.carriers} (i : Invocation p x u)
    (out : R.E i.target.val.1 i.target.val.2) :=
  OperationDeclaration.nativeGraph p x u.algebra (Invocation.operation p x i) u.original out

variable (g : SourceContext x.carriers)

abbrev SourceChargeSite :=
  (responseSource (programme p g.formation) (output p g.formation)).chargeSite

/-- All original C_y operands, on the SAME source charge site. They retain
raw charge witnesses; coordinate values are computed below, never supplied
as an unproved matching equation. No ratio/lattice readiness is invented. -/
inductive ChargeOperand (C : AbelianRefinement (SourceChargeSite p x g)) where
  | response (raw : (SourceChargeSite p x g).Raw)
      (witness : C.AbResp (AASC.SMChargeAttachment.chargeClass _ raw)) : ChargeOperand C
  | ratio (left right : (SourceChargeSite p x g).Raw)
      (witness : C.Ratio (AASC.SMChargeAttachment.chargeClass _ left)
        (AASC.SMChargeAttachment.chargeClass _ right)) : ChargeOperand C
  | normalization (raw : (SourceChargeSite p x g).Raw)
      (left right : C.NormalizationDescription)
      (witness : C.normalizationSkin left right) : ChargeOperand C
  | lattice (raw : (SourceChargeSite p x g).Raw) (entry : C.Lambda.Entry)
      (member : C.Lambda.member entry (AASC.SMChargeAttachment.chargeClass _ raw))
      (ready : C.Lambda.ready entry) : ChargeOperand C
  | neutral (raw : (SourceChargeSite p x g).Raw)
      (witness : C.Neutral (AASC.SMChargeAttachment.chargeClass _ raw)) : ChargeOperand C
  | conjugate (left right : (SourceChargeSite p x g).Raw)
      (witness : C.ConjCh (AASC.SMChargeAttachment.chargeClass _ left)
        (AASC.SMChargeAttachment.chargeClass _ right)) : ChargeOperand C
  | periodic (raw : (SourceChargeSite p x g).Raw)
      (witness : C.U1Like (AASC.SMChargeAttachment.chargeClass _ raw)) : ChargeOperand C

variable {C : AbelianRefinement (SourceChargeSite p x g)}

def ChargeOperand.primary (u : ChargeOperand p x g C) : (SourceChargeSite p x g).Raw :=
  match u with
  | .response raw _ => raw
  | .ratio left _ _ => left
  | .normalization raw _ _ _ => raw
  | .lattice raw _ _ _ => raw
  | .neutral raw _ => raw
  | .conjugate left _ _ => left
  | .periodic raw _ => raw

def chargeFrame (raw : (SourceChargeSite p x g).Raw) : SourceFrame R :=
  inputFrame R raw.1 raw.2

def chargeSite (raw : (SourceChargeSite p x g).Raw) : SourceSite (programme p) :=
  embedSite (programme p) g.formation
    (AASC.SMOriginalAlgebraImage.inputSite (programme p g.formation) raw.1)

def coordinateValue (u : ChargeOperand p x g C) :=
  C.Q.Q (AASC.SMChargeAttachment.chargeClass _ (ChargeOperand.primary p x g u))

structure ChargeDeclaration (p : Protocol R) (x : AlgRefInput p)
    (g : SourceContext x.carriers) (a : x.carriers.AlgebraIndex) (C : AbelianRefinement (SourceChargeSite p x g)) where
  operand : ChargeOperand p x g C
  target : SourceSite (programme p)
  outputContext : ClassifiedContext k target.val.1 target.val.2
  role : LedgerRole
  query : p.AD role
  use : OwnedUse p x (chargeSite p x g (ChargeOperand.primary p x g operand))
    (chargeFrame p x g (ChargeOperand.primary p x g operand)).context target

def ChargeDeclaration.operation (u : ChargeDeclaration p x g a C) :
    OperationDeclaration p x a where
  input := chargeSite p x g (ChargeOperand.primary p x g u.operand)
  target := u.target
  inputContext := (chargeFrame p x g (ChargeOperand.primary p x g u.operand)).context
  outputContext := u.outputContext
  role := u.role
  query := u.query
  use := u.use

def ChargeDeclaration.nativeGraph (u : ChargeDeclaration p x g a C)
    (out : R.E u.target.val.1 u.target.val.2) :=
  OperationDeclaration.nativeGraph p x a (ChargeDeclaration.operation p x a g u)
    (ChargeOperand.primary p x g u.operand).2 out

/-- A comparison on one ORIGINAL probe. The lifted probe is constructed
from its actual original raw response/comparison/branch receipts. -/
structure NativeComparisonAt (probe : OriginalProbe y) where
  leftVacuum : VacuumPresentation g.vacuum
  rightVacuum : VacuumPresentation g.vacuum
  left : RepresentedUse x.carriers
  leftCharge : g.raw.ChargeRaw
  leftResponse : g.raw.response leftVacuum.context.profile ⟨probe.test,probe.left⟩ left leftCharge
  right : RepresentedUse x.carriers
  rightCharge : g.raw.ChargeRaw
  rightResponse : g.raw.response rightVacuum.context.profile ⟨probe.test,probe.right⟩ right rightCharge
  comparison : g.raw.comparison leftVacuum rightVacuum probe
    left leftCharge leftResponse right rightCharge rightResponse
  branch : g.raw.branchEq.r
    (g.raw.branch leftVacuum.context.profile ⟨probe.test,probe.left⟩ left leftCharge leftResponse)
    (g.raw.branch rightVacuum.context.profile ⟨probe.test,probe.right⟩ right rightCharge rightResponse)

def NativeComparisonAt.lifted {probe : OriginalProbe y} (u : NativeComparisonAt p x g probe) :
    LiftedAnomalyProbe (nativeReduction g.raw) where
  source := probe
  leftVacuum := u.leftVacuum
  rightVacuum := u.rightVacuum
  leftRepresentation := u.left
  leftCharge := u.leftCharge
  leftWitness := u.leftResponse
  rightRepresentation := u.right
  rightCharge := u.rightCharge
  rightWitness := u.rightResponse
  comparison := u.comparison
  sameBranch := u.branch

/-- Actual channel generator operands, including representation and charge
incidence. Original generated channels and mixed arities are received at the
original PSM5 boundary; none is inferred from a label or a numerical trace. -/
structure AnomalyContribution (C : AbelianRefinement (SourceChargeSite p x g)) where
  represented : RepresentedUse x.carriers
  charge : ChargeOperand p x g C
  sourceOperation : Invocation p x represented

structure OriginalZSchema (C : AbelianRefinement (SourceChargeSite p x g)) (Z : Type) where
  Channel : Z → Type
  Slot : (z : Z) → Channel z → Type
  contribution : (z : Z) → (ch : Channel z) → Slot z ch → AnomalyContribution p x g C
  originalProbe : (z : Z) → Channel z → OriginalProbe y
  ObstructionClass : Type
  obstructionEq : Setoid ObstructionClass
  obstruction : (z : Z) → Channel z → ObstructionClass
  neutral : (z : Z) → Channel z → ObstructionClass

structure AnomalyDeclaration {Z : Type} (C : AbelianRefinement (SourceChargeSite p x g))
    (schema : OriginalZSchema p x g C Z) (z : Z) where
  channel : schema.Channel z
  nativeComparison : NativeComparisonAt p x g (schema.originalProbe z channel)

/-- Guard subjects come FROM actual A6 occurrence/choice representations.
Raw stand-alone probes, vacuum labels and selector tags are insufficient. -/
structure ResidualDeclaration where
  occurrence : Occurrence (nativeReduction g.raw)
  invocation : Invocation p x occurrence.representation

structure VacuumDeclaration where
  change : SourceChoiceChange (nativeReduction g.raw)
  leftInvocation : Invocation p x change.leftRepresentation
  rightInvocation : Invocation p x change.rightRepresentation

structure DeformationDeclaration where
  probe : OriginalProbe y
  comparison : NativeComparisonAt p x g probe
  leftInvocation : Invocation p x comparison.left
  rightInvocation : Invocation p x comparison.right

structure ParameterDeclaration where
  change : SourceChoiceChange (nativeReduction g.raw)
  leftInvocation : Invocation p x change.leftRepresentation
  rightInvocation : Invocation p x change.rightRepresentation

structure Declarations {Z : Type} (C : AbelianRefinement (SourceChargeSite p x g))
    (schema : OriginalZSchema p x g C Z) (z : Z) where
  Action : Type
  action : Action → OperationDeclaration p x a
  Sub : Type
  sub : Sub → SubcarrierDeclaration p x a
  Sum : Type
  sum : Sum → SumDeclaration p x a
  Tensor : Type
  tensor : Tensor → TensorDeclaration p x a
  Dual : Type
  dual : Dual → DualDeclaration p x a
  Asymmetric : Type
  asymmetric : Asymmetric → AsymmetricDeclaration p x a
  Dimension : Type
  dimension : Dimension → DimensionDeclaration p x a
  Multiplicity : Type
  multiplicity : Multiplicity → MultiplicityDeclaration p
    (x.carriers.CarrierAt a)
  Charge : Type
  charge : Charge → ChargeDeclaration p x g a C
  Anomaly : Type
  anomaly : Anomaly → AnomalyDeclaration p x g C schema z
  Residual : Type
  residual : Residual → ResidualDeclaration p x g
  Vacuum : Type
  vacuum : Vacuum → VacuumDeclaration p x g
  Deformation : Type
  deformation : Deformation → DeformationDeclaration p x g
  Parameter : Type
  parameter : Parameter → ParameterDeclaration p x g

inductive Feature {Z : Type} {C : AbelianRefinement (SourceChargeSite p x g)}
    {schema : OriginalZSchema p x g C Z} {z : Z}
    (t : Declarations p x a g C schema z) where
  | carrier (site : SourceSite (programme p)) (code : x.carriers.CarrierAt a site)
  | action (code : t.Action)
  | subcarrier (code : t.Sub)
  | directSum (code : t.Sum)
  | tensor (code : t.Tensor)
  | dual (code : t.Dual)
  | asymmetric (code : t.Asymmetric)
  | dimension (code : t.Dimension)
  | multiplicity (code : t.Multiplicity)
  | charge (code : t.Charge)
  | anomaly (code : t.Anomaly)
  | residual (code : t.Residual)
  | vacuum (code : t.Vacuum)
  | deformation (code : t.Deformation)
  | parameter (code : t.Parameter)

def inputReader (i : ParticleIndex k g.formation) :
    OriginalReader p (nativeFamily x.carriers) a
      (embedSite (programme p) g.formation
        (AASC.SMOriginalAlgebraImage.inputSite (programme p g.formation) i)) (actualOrigin i) where
  read := x.carriers.WV a _ (actualOrigin i)
  preserves := x.carriers.witnessLaw a
    (embedSite (programme p) g.formation
      (AASC.SMOriginalAlgebraImage.inputSite (programme p g.formation) i)) (actualOrigin i)

def localCarrier : LocalAlgRef (programme p g.formation) (output p g.formation) :=
  localView (nativeFamily x.carriers) g.formation (output p g.formation)
    (readerAt p (nativeFamily x.carriers) g.formation (fun a i => inputReader p x a g i))

/-- Only the unchanged earlier PSM2/PSM3/PSM4 interfaces are received.
Native retained-use and product incidence are CONSTRUCTED below. -/
structure EarlierInputs where
  SectorLedger : Type
  ProductStatus : SectorLedger → Type
  CoupledLedger : SectorLedger → Type
  ProductRole : (s : SectorLedger) → ProductStatus s → CoupledLedger s → Type
  algebraQualified : x.carriers.AlgebraIndex → Prop
  repLedger : x.carriers.AlgebraIndex → y.roles.representation y.target
  repLedgerSource : ∀ a, repLedger a = y.anchors.representation
  chLedger : x.carriers.AlgebraIndex → y.roles.charge y.target
  chLedgerSource : ∀ a, chLedger a = y.anchors.charge
  chargeQualified : AbelianRefinement (SourceChargeSite p x g) → Prop
  DefBase : Type

def Response (a : x.carriers.AlgebraIndex) :=
  NativeResponse (responseSource (programme p g.formation) (output p g.formation))
    (fun i => x.carriers.V a (embedSite (programme p) g.formation
      (AASC.SMOriginalAlgebraImage.inputSite (programme p g.formation) i)))
    (fun i e v => x.carriers.alpha a (embedSite (programme p) g.formation
      (AASC.SMOriginalAlgebraImage.inputSite (programme p g.formation) i)) e v)

structure CarrierUse (a : x.carriers.AlgebraIndex) (z : Response p x g a) where
  carrier : x.carriers.CarrierAt a (embedSite (programme p) g.formation
    (AASC.SMOriginalAlgebraImage.inputSite (programme p g.formation) z.index))
  incidence : x.carriers.carrierUse a
    (embedSite (programme p) g.formation
      (AASC.SMOriginalAlgebraImage.inputSite (programme p g.formation) z.index)) (actualOrigin z.index)
    z.original z.realized z.realization carrier

def representedUse {a : x.carriers.AlgebraIndex} {z : Response p x g a}
    (u : CarrierUse p x g a z) : RepresentedUse x.carriers where
  algebra := a
  site := embedSite (programme p) g.formation
    (AASC.SMOriginalAlgebraImage.inputSite (programme p g.formation) z.index)
  context := actualOrigin z.index
  original := z.original
  realized := z.realized
  realization := z.realization
  carrier := u.carrier
  receipt := u.incidence

structure FullSource {Z : Type} (C : AbelianRefinement (SourceChargeSite p x g))
    {F : OriginalResidualCarriers (sourcePreparation g) Z}
    (full : OriginalFullV (sourcePreparation g) Z F) where
  earlier : EarlierInputs p x g
  anomalySchema : OriginalZSchema p x g C Z
  declarations : (a : x.carriers.AlgebraIndex) →
    Declarations p x a g C anomalySchema full.sourceZ
  ProductIncident : (s : earlier.SectorLedger) → (prod : earlier.ProductStatus s) →
    (coupled : earlier.CoupledLedger s) → (a : x.carriers.AlgebraIndex) →
    Feature p x a g (declarations a) → earlier.ProductRole s prod coupled → Type

variable {p x g a} {Z : Type} {C : AbelianRefinement (SourceChargeSite p x g)}
  {F : OriginalResidualCarriers (sourcePreparation g) Z}
  {full : OriginalFullV (sourcePreparation g) Z F} (s : FullSource p x g C full)

def carrierFeature {a : x.carriers.AlgebraIndex} {z : Response p x g a}
    (u : CarrierUse p x g a z) : Feature p x a g (s.declarations a) :=
  .carrier _ u.carrier

def otherInputs : OtherInputs (localCarrier p x g) where
  SectorLedger := s.earlier.SectorLedger
  ProductStatus := s.earlier.ProductStatus
  CoupledLedger := s.earlier.CoupledLedger
  ProductRole := s.earlier.ProductRole
  algebraQualified := s.earlier.algebraQualified
  retainedResponse := fun a z => Nonempty (CarrierUse p x g a z)
  repLedger := s.earlier.repLedger
  repLedgerSource := s.earlier.repLedgerSource
  chLedger := s.earlier.chLedger
  chLedgerSource := s.earlier.chLedgerSource
  productIncidence := fun sector prod coupled a z role =>
    Σ u : CarrierUse p x g a z,
      s.ProductIncident sector prod coupled a (carrierFeature s u) role
  chargeQualified := s.earlier.chargeQualified
  DefBase := s.earlier.DefBase

def sourceModules : SourceModules y :=
  modules full (moduleInputs (localCarrier p x g) (otherInputs s))

def FullKprod (sector : s.earlier.SectorLedger)
    (prod : s.earlier.ProductStatus sector) (coupled : s.earlier.CoupledLedger sector)
    (a : x.carriers.AlgebraIndex) : Prop :=
  ∀ f : Feature p x a g (s.declarations a),
    Nonempty (Σ role : s.earlier.ProductRole sector prod coupled,
      s.ProductIncident sector prod coupled a f role)

theorem native_retention_is_original_carrier_use_fibre
    (a : x.carriers.AlgebraIndex) (z : Response p x g a) :
    (sourceModules s).retainedResponse a z ↔ Nonempty (CarrierUse p x g a z) := Iff.rfl

theorem native_carrier_is_literal
    (a : x.carriers.AlgebraIndex) (i : ParticleIndex k g.formation) :
    (sourceModules s).V a i = x.carriers.V a (embedSite (programme p) g.formation
      (AASC.SMOriginalAlgebraImage.inputSite (programme p g.formation) i)) := rfl

theorem native_alpha_is_literal (a : x.carriers.AlgebraIndex)
    (i : ParticleIndex k g.formation) (e : NativeE R i) (v : (sourceModules s).V a i) :
    (sourceModules s).alpha a i e v = x.carriers.alpha a
      (embedSite (programme p) g.formation
        (AASC.SMOriginalAlgebraImage.inputSite (programme p g.formation) i)) e v := rfl

theorem original_full_Kprod_derives_native_coverage
    (sector : s.earlier.SectorLedger) (prod : s.earlier.ProductStatus sector)
    (coupled : s.earlier.CoupledLedger sector) (a : x.carriers.AlgebraIndex)
    (original : FullKprod s sector prod coupled a) (z : (sourceModules s).Response a)
    (retained : (sourceModules s).retainedResponse a z) :
    Nonempty (Σ role : (sourceModules s).ProductRole sector prod coupled,
      (sourceModules s).productIncidence sector prod coupled a z role) := by
  obtain ⟨u⟩ := retained
  obtain ⟨⟨role,h⟩⟩ := original (carrierFeature s u)
  exact ⟨⟨role,⟨u,h⟩⟩⟩

def SourceRoleUse (sector : s.earlier.SectorLedger) (prod : s.earlier.ProductStatus sector)
    (coupled : s.earlier.CoupledLedger sector) (a : x.carriers.AlgebraIndex)
    (z : Response p x g a) :=
  Σ role : s.earlier.ProductRole sector prod coupled,
    Σ u : CarrierUse p x g a z, s.ProductIncident sector prod coupled a (carrierFeature s u) role

def nativeRoleUse {sector : s.earlier.SectorLedger} {prod : s.earlier.ProductStatus sector}
    {coupled : s.earlier.CoupledLedger sector} {a : x.carriers.AlgebraIndex}
    {z : Response p x g a} (u : SourceRoleUse s sector prod coupled a z) :
    Σ role : (sourceModules s).ProductRole sector prod coupled,
      (sourceModules s).productIncidence sector prod coupled a z role := u

theorem native_role_receiving_retains_actual_incidence
    {sector : s.earlier.SectorLedger} {prod : s.earlier.ProductStatus sector}
    {coupled : s.earlier.CoupledLedger sector} {a : x.carriers.AlgebraIndex}
    {z : Response p x g a} (u : SourceRoleUse s sector prod coupled a z) :
    (nativeRoleUse s u).2 = u.2 := rfl

theorem original_Kprod_supplies_nonempty_actual_role_fibre
    (sector : s.earlier.SectorLedger) (prod : s.earlier.ProductStatus sector)
    (coupled : s.earlier.CoupledLedger sector) (a : x.carriers.AlgebraIndex)
    (original : FullKprod s sector prod coupled a) (z : Response p x g a)
    (u : CarrierUse p x g a z) : Nonempty (SourceRoleUse s sector prod coupled a z) := by
  obtain ⟨⟨role,h⟩⟩ := original (carrierFeature s u)
  exact ⟨⟨role,⟨u,h⟩⟩⟩

end AASC.SMOriginalSR3CarrierIncidence
