import SSMOriginalBridgeWitnessReduction
import SSMOriginalChargeAttachment

/-! Original N2/I6: source-native deformation binding, before the remaining
order/bridge/RSM/OY joins. SR1 Defs4.1/4.3/4.5, MGN1 Defs3.3/3.6-3.10.
The source has actual typed primitive witness graphs BEFORE MGN formation.
The A6 constructor is an already supplied source operation, not a new MGN
witness slot. Its value is computed from the actual response receipt.
Original source interpretation, completeness and admission remain inputs.
No SR7 producer, full bridge, full endpoint coverage, Eq6 or ROOT is claimed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASC.SMOriginalNativeSourceBinding
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
open AASC.SMOriginalBridgeWitnessReduction

variable {I : Type} {D : I} {y : OriginalYD I D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}

/-- The whole original PSM1 operand and its native source interface. This
retains actual operations and their partial receipts; it does not prove Lie
qualification or replace the operand with a chosen Standard-Model group. -/
structure PSM1Operand (y : OriginalYD I D) where
  Whole : Type
  value : Whole
  Representative : Whole → y.roles.Domain → Type
  presentation : (U : y.roles.Domain) → Representative value U → y.a1.Presentation U
  Arrow : {U V : y.roles.Domain} → Representative value U → Representative value V → Type
  sourceArrow : {U V : y.roles.Domain} → {a : Representative value U} →
    {c : Representative value V} → Arrow a c →
      A1SourceArrow y.a1 U V (presentation U a) (presentation V c)
  IdentityDomain : {U : y.roles.Domain} → Representative value U → Type
  identity : {U : y.roles.Domain} → (a : Representative value U) → IdentityDomain a → Arrow a a
  InverseDomain : {U V : y.roles.Domain} → {a : Representative value U} →
    {c : Representative value V} → Arrow a c → Type
  inverse : {U V : y.roles.Domain} → {a : Representative value U} →
    {c : Representative value V} → (g : Arrow a c) → InverseDomain g → Arrow c a
  ComposeDomain : {U V Z : y.roles.Domain} → {a : Representative value U} →
    {c : Representative value V} → {e : Representative value Z} → Arrow a c → Arrow c e → Type
  compose : {U V Z : y.roles.Domain} → {a : Representative value U} →
    {c : Representative value V} → {e : Representative value Z} →
    (g : Arrow a c) → (h : Arrow c e) → ComposeDomain g h → Arrow a e

structure SourcePayload (m : SourceModules y) where
  lie : PSM1Operand y
  product : ProductData m

inductive WitnessRole where
  | boundary | quotient | transport | loop | field | particle
  | representation | charge | anomaly | vacuum | residual | deformation

structure NativeAnomalyWitness (y : OriginalYD I D)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target) where
  probe : OriginalProbe y
  neutral : originalStanding (y.boundaryFamily.answerEq y.target)
    (y.boundaryFamily.read y.target)
    (assemble probe.test probe.left) (assemble probe.test probe.right)

variable (m : SourceModules y) (p : ReductionData y b vs v assemble)
  (rs : ResidualSchema p)

def WitnessReply : WitnessRole → Type
  | .boundary => y.roles.boundary y.target
  | .quotient => y.roles.quotient y.target
  | .transport => y.roles.transport y.target
  | .loop => y.roles.loop y.target
  | .field => y.roles.fieldCarrier y.target
  | .particle => y.roles.particle y.target
  | .representation => y.roles.representation y.target
  | .charge => y.roles.charge y.target
  | .anomaly => NativeAnomalyWitness y assemble
  | .vacuum => VacuumPresentation v
  | .residual => ResidualImage p
  | .deformation => {z : p.DeformationRaw // p.deformationRelation z (v.profile y.target).deformation}

/-- Primitive original source operations, fixed before MGN protocols and
quotients. All requests have their actual same-y formation and retain native
license, domain, status and reply. Authority is not inferred from this type. -/
structure WitnessGraph (p : ReductionData y b vs v assemble) (k : WitnessRole) where
  Request : Formation y → Type
  Licensed : (f : Formation y) → Request f → Prop
  Domain : (f : Formation y) → Request f → Type
  Status : (f : Formation y) → Request f → Type
  status : (f : Formation y) → (q : Request f) → Status f q
  reply : (f : Formation y) → (q : Request f) → Domain f q → WitnessReply p k

variable {p}

structure SourceWitness {k : WitnessRole} (g : WitnessGraph p k) where
  formation : Formation y
  request : g.Request formation
  licence : g.Licensed formation request
  receipt : g.Domain formation request

structure SourceCandidate (m : SourceModules y) (p : ReductionData y b vs v assemble)
    (rs : ResidualSchema p) where
  payload : SourcePayload m
  native : (k : WitnessRole) → WitnessGraph p k
  originalA6 : AdmissibleReduction p rs

variable {m rs} (s : SourceCandidate m p rs)

def productProjection := s.payload.product
def representationProjection := projectRepresentation m s.payload.product
def chargeProjection : ChargeData m :=
  let r := representationProjection s
  ⟨r,retainedChargeCoordinates m.chargeSite r.C.val,r.ChWit,
    r.C.val.U1Like,r.C.val.Ratio,r.C.val.Lambda,r.Z,r.V,r.DefBase⟩
def anomalyProjection := s.payload.product.Z
def vacuumProjection : VacuumContext vs := match s with
  | ⟨_,_,_⟩ => v
def residualProjection := s.payload.product.V
def deformationProjection := s.payload.product.DefBase

/-- The source's inherited deformation fibre retains BOTH its full native
source calls and its actual A6 primitive calls. This is installed at source
declaration, before any MGN presentation; it asserts no coverage of all fibres
by A6 and does not select a witness from an uninhabited graph. -/
abbrev Wdef := Sum (SourceWitness (s.native .deformation)) (Occurrence p)

def witnessFibre : WitnessRole → Type
  | .deformation => Wdef s
  | k => SourceWitness (s.native k)

def actualA6Witness (o : Occurrence p) : Wdef s := .inr o

def deformationValue : Wdef s → p.DeformationRaw
  | .inl w => ((s.native .deformation).reply w.formation w.request w.receipt).val
  | .inr o => (reducedDatum p o).deformation

theorem actual_A6_deformation_computed (o : Occurrence p) :
    deformationValue s (actualA6Witness s o) = (reducedDatum p o).deformation := rfl

theorem inherited_deformation_baseline (w : Wdef s) :
    p.deformationRelation (deformationValue s w) (v.profile y.target).deformation := by
  cases w with
  | inl w => exact ((s.native .deformation).reply w.formation w.request w.receipt).property
  | inr o => exact s.originalA6.deformationCompatible o

/-- Complete original partial protocol data. No finite test basis, numeric
readout, failure classifier, or freely supplied standing setoid is used. -/
structure SourceProtocol (Raw : Type) where
  Request : Type
  Status : Request → Type
  Reply : Request → Type
  replyEq : (q : Request) → Setoid (Reply q)
  Licensed : Raw → Request → Prop
  Domain : Raw → Request → Type
  status : (x : Raw) → (q : Request) → Status q
  reply : (x : Raw) → (q : Request) → Domain x q → Reply q
  ledger : Raw → LedgerProbe → Prop

def protocolRecord {Raw : Type} (P : SourceProtocol Raw) (x : Raw) (q : P.Request) :
    ProtocolRecord (P.Status q) (Quotient (P.replyEq q)) := by
  classical
  exact if P.Licensed x q then
    .licensed (Nonempty (P.Domain x q)) (P.status x q)
      (fun a => ∃ receipt : P.Domain x q, Quotient.mk (P.replyEq q) (P.reply x q receipt) = a)
  else .unlicensed

def protocolSignature {Raw : Type} (P : SourceProtocol Raw) (x : Raw) :=
  (protocolRecord P x, P.ledger x)

/-- Original formation as a partial source operation at the inherited Wdef.
Its Type-valued receipt retains the original RawWit information. A coordinate
does not supply that receipt or create a witness. -/
structure DeformationFormation (s : SourceCandidate m p rs) where
  Delta : Type
  Licensed : Wdef s → Prop
  Domain : Wdef s → Type
  Status : Wdef s → Type
  status : (w : Wdef s) → Status w
  form : (w : Wdef s) → Domain w → Delta

variable {s}

structure FormationReceipt (f : DeformationFormation s) (w : Wdef s) where
  licence : f.Licensed w
  domain : f.Domain w

abbrev FormedRaw (f : DeformationFormation s) := (w : Wdef s) × FormationReceipt f w

def formedCoordinate (f : DeformationFormation s) (x : FormedRaw f) : f.Delta :=
  f.form x.1 x.2.domain

def formedRefinement (f : DeformationFormation s) (x : FormedRaw f) : Wdef s := x.1

structure DeformationInput (s : SourceCandidate m p rs) where
  formation : DeformationFormation s
  protocol : SourceProtocol (FormedRaw formation)
  condition : DeformationClause → FormedRaw formation → Prop

variable (d : DeformationInput s)

abbrev SourceAdmitted := {x : FormedRaw d.formation // ∀ c, d.condition c x}

def sourceStanding : Setoid (SourceAdmitted d) where
  r x z := protocolSignature d.protocol x.val = protocolSignature d.protocol z.val
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

abbrev SourceDeformationClass := Quotient (sourceStanding d)

def sourceDeformationClass (x : SourceAdmitted d) : SourceDeformationClass d := Quotient.mk _ x

abbrev ActualFormation := (o : Occurrence p) × FormationReceipt d.formation (actualA6Witness s o)

def actualFormedRaw (x : ActualFormation d) : FormedRaw d.formation :=
  ⟨actualA6Witness s x.1,x.2⟩

structure SourceRefinement (s : SourceCandidate m p rs) (o : Occurrence p) where
  witness : Wdef s
  isThisActualCall : witness = actualA6Witness s o

/-- An actual source-bound instance of676's deformation family. Its carrier,
source occurrence and inherited slot are COMPUTED, not free fields. FULL
original endpoint protocols and separate six admissions are pulled back.
Formation/A6 partial receipts remain in every raw point. -/
def nativeDeformationFamily : NativeFamily p DeformationClause where
  Raw := ActualFormation d
  rawOccurrence := fun x => x.1
  InheritedSlot := SourceRefinement s
  refine := fun x => ⟨actualA6Witness s x.1,rfl⟩
  condition := fun c x => d.condition c (actualFormedRaw d x)
  Request := d.protocol.Request
  Status := d.protocol.Status
  Reply := d.protocol.Reply
  replyEq := d.protocol.replyEq
  Licensed := fun x => d.protocol.Licensed (actualFormedRaw d x)
  Domain := fun x => d.protocol.Domain (actualFormedRaw d x)
  status := fun x => d.protocol.status (actualFormedRaw d x)
  reply := fun x => d.protocol.reply (actualFormedRaw d x)
  rawLedger := fun x => d.protocol.ledger (actualFormedRaw d x)

def intoOriginalPresentation (x : Admitted (nativeDeformationFamily d)) : SourceAdmitted d :=
  ⟨actualFormedRaw d x.val,x.property⟩

theorem actual_formation_receipt_retained (x : ActualFormation d) :
    (actualFormedRaw d x).2 = x.2 := rfl

theorem refinement_is_original_source_call (x : Admitted (nativeDeformationFamily d)) :
    ((nativeDeformationFamily d).refine x.val).witness =
      formedRefinement d.formation (intoOriginalPresentation d x).val := rfl

theorem coordinate_is_actual_source_formation (x : ActualFormation d) :
    formedCoordinate d.formation (actualFormedRaw d x) =
      d.formation.form (actualA6Witness s x.1) x.2.domain := rfl

theorem received_deformation_is_actual_A6 (x : Admitted (nativeDeformationFamily d)) :
    deformationValue s (formedRefinement d.formation (intoOriginalPresentation d x).val) =
      (reducedDatum p x.val.1).deformation := rfl

theorem all_original_protocol_records_retained (x : Admitted (nativeDeformationFamily d))
    (q : d.protocol.Request) :
    record (nativeDeformationFamily d) x q =
      protocolRecord d.protocol (intoOriginalPresentation d x).val q := rfl

theorem complete_original_signature_retained (x : Admitted (nativeDeformationFamily d)) :
    signature (nativeDeformationFamily d) x =
      protocolSignature d.protocol (intoOriginalPresentation d x).val := rfl

def intoOriginalQuotient : EndpointClass (nativeDeformationFamily d) → SourceDeformationClass d :=
  Quotient.lift (fun x => sourceDeformationClass d (intoOriginalPresentation d x))
    (fun x z h => Quotient.sound (by
      change protocolSignature d.protocol (intoOriginalPresentation d x).val =
        protocolSignature d.protocol (intoOriginalPresentation d z).val
      exact h))

theorem original_quotient_readback (x : Admitted (nativeDeformationFamily d)) :
    intoOriginalQuotient d (endpointClass (nativeDeformationFamily d) x) =
      sourceDeformationClass d (intoOriginalPresentation d x) := rfl

theorem original_quotient_map_injective : Function.Injective (intoOriginalQuotient d) := by
  intro x z
  induction x using Quotient.inductionOn with
  | _ a =>
    induction z using Quotient.inductionOn with
    | _ c =>
      intro h
      have hs := @Quotient.exact _ (sourceStanding d) _ _ h
      exact Quotient.sound hs

theorem original_quotient_image_exact (c : SourceDeformationClass d) :
    (∃ n : EndpointClass (nativeDeformationFamily d), intoOriginalQuotient d n = c) ↔
      ∃ x : Admitted (nativeDeformationFamily d),
        sourceDeformationClass d (intoOriginalPresentation d x) = c := by
  constructor
  · rintro ⟨n,hn⟩
    induction n using Quotient.inductionOn with
    | _ x => exact ⟨x,hn⟩
  · rintro ⟨x,hx⟩
    exact ⟨endpointClass (nativeDeformationFamily d) x,hx⟩

theorem actual_bound_endpoint_keeps_baseline (x : Admitted (nativeDeformationFamily d)) :
    p.deformationRelation
      (deformationValue s (formedRefinement d.formation (intoOriginalPresentation d x).val))
      (v.profile y.target).deformation := s.originalA6.deformationCompatible x.val.1


section SameSourcePoint
variable {m : SourceModules y} {g : OriginalQualifications m}
  (q : RepresentationPoint m g)

/-- Actual original E/V/alpha and product-incidence receipts of this ONE
qualified source point. Formation scope remains an original partial input. -/
structure SourceRepresentation (q : RepresentationPoint m g) where
  formation : Formation y
  use : RepresentationUse q

def sourceScopedResponse
    (Scope : Formation y → RepresentationUse q → Type)
    (nativeResponse : VacuumFamily y b → SourceRepresentation q → m.chargeSite.Raw → Type)
    (profile : VacuumFamily y b) (f : Formation y)
    (r : SourceRepresentation q) (c : m.chargeSite.Raw) : Type :=
  PLift (f = r.formation) × Scope r.formation r.use ×
    PLift (chargeClass m.chargeSite c = responseChargeClass q r.use.response) ×
    nativeResponse profile r c

structure SourceA6Inputs (q : RepresentationPoint m g) (b : BaselineTypes y)
    (s : VacuumSchema y b) (v : VacuumContext s)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target) where
  TransitionRaw : Type
  TransportRaw : Type
  LoopRaw : Type
  DeformationRaw : Type
  RestorationRaw : Type
  Scope : Formation y → RepresentationUse q → Type
  nativeResponse : VacuumFamily y b → SourceRepresentation q → m.chargeSite.Raw → Type
  transition : (profile : VacuumFamily y b) → (f : Formation y) → (r : SourceRepresentation q) → (c : m.chargeSite.Raw) →
    sourceScopedResponse q Scope nativeResponse profile f r c → TransitionRaw
  transport : (profile : VacuumFamily y b) → (f : Formation y) → (r : SourceRepresentation q) → (c : m.chargeSite.Raw) →
    sourceScopedResponse q Scope nativeResponse profile f r c → TransportRaw
  loop : (profile : VacuumFamily y b) → (f : Formation y) → (r : SourceRepresentation q) → (c : m.chargeSite.Raw) → sourceScopedResponse q Scope nativeResponse profile f r c → LoopRaw
  deformation : (profile : VacuumFamily y b) → (f : Formation y) → (r : SourceRepresentation q) → (c : m.chargeSite.Raw) →
    sourceScopedResponse q Scope nativeResponse profile f r c → DeformationRaw
  restoration : (profile : VacuumFamily y b) → (f : Formation y) → (r : SourceRepresentation q) → (c : m.chargeSite.Raw) →
    sourceScopedResponse q Scope nativeResponse profile f r c → RestorationRaw
  afterLoad : (profile : VacuumFamily y b) → (f : Formation y) → (r : SourceRepresentation q) → (c : m.chargeSite.Raw) → sourceScopedResponse q Scope nativeResponse profile f r c →
    OriginalLoad y.Degree y.Bulk y.BoundaryLoad y.Counterterm y.Measure
  TransitionSupported : Formation y → SourceRepresentation q → m.chargeSite.Raw → TransitionRaw → Type
  TransportSupported : Formation y → SourceRepresentation q → m.chargeSite.Raw → TransportRaw → Type
  LoopSupported : Formation y → SourceRepresentation q → m.chargeSite.Raw → LoopRaw → Type
  ChargeSupported : (f : Formation y) → y.roles.charge y.target → m.chargeSite.Raw → Type
  deformationRelation : DeformationRaw → b.Deformation y.target → Prop
  restorationRelation : RestorationRaw → b.Restoration y.target → Prop
  Branch : Type
  branchEq : Setoid Branch
  branch : (profile : VacuumFamily y b) → (f : Formation y) → (r : SourceRepresentation q) → (c : m.chargeSite.Raw) →
    sourceScopedResponse q Scope nativeResponse profile f r c → Branch
  comparison : (lv rv : VacuumPresentation v) → (p : OriginalProbe y) →
    (lr : SourceRepresentation q) → (lc : m.chargeSite.Raw) → sourceScopedResponse q Scope nativeResponse lv.context.profile ⟨p.test,p.left⟩ lr lc →
    (rr : SourceRepresentation q) → (rc : m.chargeSite.Raw) → sourceScopedResponse q Scope nativeResponse rv.context.profile ⟨p.test,p.right⟩ rr rc → Type
  originalChoice : SourceChoiceKind → (lv rv : VacuumPresentation v) → (p : OriginalProbe y) →
    (lr : SourceRepresentation q) → (lc : m.chargeSite.Raw) → sourceScopedResponse q Scope nativeResponse lv.context.profile ⟨p.test,p.left⟩ lr lc →
    (rr : SourceRepresentation q) → (rc : m.chargeSite.Raw) → sourceScopedResponse q Scope nativeResponse rv.context.profile ⟨p.test,p.right⟩ rr rc → Type

  choiceComparison : ∀ (k : SourceChoiceKind) (lv rv : VacuumPresentation v) (p : OriginalProbe y)
    (lr : SourceRepresentation q) (lc : m.chargeSite.Raw) (lw : sourceScopedResponse q Scope nativeResponse lv.context.profile ⟨p.test,p.left⟩ lr lc)
    (rr : SourceRepresentation q) (rc : m.chargeSite.Raw) (rw : sourceScopedResponse q Scope nativeResponse rv.context.profile ⟨p.test,p.right⟩ rr rc),
    originalChoice k lv rv p lr lc lw rr rc rw → comparison lv rv p lr lc lw rr rc rw
  choiceBranch : ∀ (k : SourceChoiceKind) (lv rv : VacuumPresentation v) (p : OriginalProbe y)
    (lr : SourceRepresentation q) (lc : m.chargeSite.Raw) (lw : sourceScopedResponse q Scope nativeResponse lv.context.profile ⟨p.test,p.left⟩ lr lc)
    (rr : SourceRepresentation q) (rc : m.chargeSite.Raw) (rw : sourceScopedResponse q Scope nativeResponse rv.context.profile ⟨p.test,p.right⟩ rr rc),
    originalChoice k lv rv p lr lc lw rr rc rw → branchEq.r
      (branch lv.context.profile ⟨p.test,p.left⟩ lr lc lw)
      (branch rv.context.profile ⟨p.test,p.right⟩ rr rc rw)

def sourceReduction (n : SourceA6Inputs q b vs v assemble) : ReductionData y b vs v assemble where
  RepRaw := SourceRepresentation q
  ChargeRaw := m.chargeSite.Raw
  TransitionRaw := n.TransitionRaw
  TransportRaw := n.TransportRaw
  LoopRaw := n.LoopRaw
  DeformationRaw := n.DeformationRaw
  RestorationRaw := n.RestorationRaw
  ChargeQuery := (r : LedgerRole) × m.chargeSite.Query r
  ChargeAnswer := fun a => m.chargeSite.Answer a.1 a.2
  chargeEq := fun a => m.chargeSite.answerEq a.1 a.2
  chargeRead := fun c a => m.chargeSite.rawRead c a.1 a.2
  response := sourceScopedResponse q n.Scope n.nativeResponse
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

def receiveSource (n : SourceA6Inputs q b vs v assemble)
    (rs : ResidualSchema (sourceReduction q n)) (lie : PSM1Operand y)
    (graphs : (k : WitnessRole) → WitnessGraph (sourceReduction q n) k)
    (originalA6 : ReductionLaws (sourceReduction q n) rs) :
    SourceCandidate m (sourceReduction q n) rs where
  payload := ⟨lie,q.parent.val⟩
  native := graphs
  originalA6 := constructAdmissibleReduction (sourceReduction q n) rs originalA6

variable (n : SourceA6Inputs q b vs v assemble)

theorem source_occurrence_keeps_exact_formation (o : Occurrence (sourceReduction q n)) :
    o.input = o.representation.formation := o.witness.1.down

theorem source_occurrence_keeps_original_scope (o : Occurrence (sourceReduction q n)) :
    Nonempty (n.Scope o.representation.formation o.representation.use) := ⟨o.witness.2.1⟩

theorem source_charge_reader_is_original (c : (sourceReduction q n).ChargeRaw)
    (r : LedgerRole) (a : m.chargeSite.Query r) :
    (sourceReduction q n).chargeRead c ⟨r,a⟩ = m.chargeSite.rawRead c r a := rfl

theorem source_native_deformation_is_actual_operation (o : Occurrence (sourceReduction q n)) :
    (reducedDatum (sourceReduction q n) o).deformation =
      n.deformation o.vacuum.context.profile o.input o.representation o.charge o.witness := rfl

theorem received_product_is_same_source
    (rs : ResidualSchema (sourceReduction q n)) (lie : PSM1Operand y)
    (graphs : (k : WitnessRole) → WitnessGraph (sourceReduction q n) k)
    (laws : ReductionLaws (sourceReduction q n) rs) :
    productProjection (receiveSource q n rs lie graphs laws) = q.parent.val := rfl

theorem received_representation_is_same_source
    (rs : ResidualSchema (sourceReduction q n)) (lie : PSM1Operand y)
    (graphs : (k : WitnessRole) → WitnessGraph (sourceReduction q n) k)
    (laws : ReductionLaws (sourceReduction q n) rs) :
    representationProjection (receiveSource q n rs lie graphs laws) = representationData q := rfl

theorem received_full_source_values_retained
    (rs : ResidualSchema (sourceReduction q n)) (lie : PSM1Operand y)
    (graphs : (k : WitnessRole) → WitnessGraph (sourceReduction q n) k)
    (laws : ReductionLaws (sourceReduction q n) rs) :
    anomalyProjection (receiveSource q n rs lie graphs laws) = q.parent.val.Z ∧
    residualProjection (receiveSource q n rs lie graphs laws) = q.parent.val.V ∧
    deformationProjection (receiveSource q n rs lie graphs laws) = q.parent.val.DefBase :=
  ⟨rfl,rfl,rfl⟩

/-- Actual A4/PSM3 source-charge incidence, before any SR4/SM coordinate.
It is part of the original physical application fibre, never inferred from
sharing a y or from an independently successful reply. -/
theorem source_occurrence_has_actual_charge_incidence
    (o : Occurrence (sourceReduction q n)) :
    chargeClass m.chargeSite o.charge =
      responseChargeClass q o.representation.use.response := o.witness.2.2.1.down

theorem source_occurrence_charge_reply_keeps_original_E
    (o : Occurrence (sourceReduction q n)) (r : LedgerRole) (a : m.chargeSite.Query r) :
    (m.chargeSite.answerEq r a).r
      ((sourceReduction q n).chargeRead o.charge ⟨r,a⟩)
      (m.chargeSite.rawRead (m.responseCharge q.parent.val.A.val o.representation.use.response) r a) :=
  (source_charge_class_exact m.chargeSite _ _).mp
    (source_occurrence_has_actual_charge_incidence q n o) r a

theorem source_occurrence_charge_reply_keeps_realized_V
    (o : Occurrence (sourceReduction q n)) (r : LedgerRole) (a : m.chargeSite.Query r) :
    (m.chargeSite.answerEq r a).r
      ((sourceReduction q n).chargeRead o.charge ⟨r,a⟩)
      (m.responseChargeRead q.parent.val.A.val o.representation.use.response r a) :=
  (m.chargeSite.answerEq r a).trans
    (source_occurrence_charge_reply_keeps_original_E q n o r a)
    (m.responseChargeReadback q.parent.val.A.val o.representation.use.response r a)

end SameSourcePoint

end AASC.SMOriginalNativeSourceBinding
