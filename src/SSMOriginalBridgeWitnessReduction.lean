import SSMA6Residual

/-! Original I6 / MGN3 conditional witness reduction, MGN1 3.7--3.13,
MGN2 3--6, MGN3 3.1--3.7, 6.1--7.3 and 18.1.
Native families are ORIGINAL source-owned primitive input data on ONE fixed
A6 reduction, not an assertion that arbitrary data have physical authority.
The complete licensed native observation family is fixed BEFORE mediation.
The bridge quotient restricts that inherited family; it is not freely chosen
as an endpoint-value kernel. No Fock chart, finished bridge, SigmaSM, total
mediation, numerical rank, source existence or final comparison is assumed.
All Type-valued operation/witness receipts remain in Call below.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASC.SMOriginalBridgeWitnessReduction
open AASC.SMA5 AASC.SMA6

variable {I : Type} {D : I} {y : OriginalYD I D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  (p : ReductionData y b vs v assemble) (rs : ResidualSchema p)

/-- Original individual native ledger predicates. Their truth is not inferred
from source type membership or from a successful numerical response. -/
inductive LedgerProbe where
  | product | representation | charge | anomaly | vacuum | residual
  | deformationBaseline | boundedContinuation | scaleTransport | noSelector
  | noGaugeArtifact | noDownstreamImport

/-- A complete licensed native protocol family at the declared original
module boundary. Requests, exact statuses, domain receipts and full reply
classes are retained. No unavailable-operation failure classifier is added.
InheritedSlot is the actual earlier native witness slot, not a new independent
MGN witness family. occurrence records its same-source A6 receiving map. -/
inductive DeformationClause where
  | operationalWitness | quotientStable | bounded | inheritedLedger | vacuum | noSelector

inductive OrderClause where
  | inheritedLedger | deformationFilter | vacuumMediated | boundaryDetectable
  | quotientStable | residual | deformation | anomaly | representationCharge
  | scaleTransport | noSelector

inductive BridgeClause where
  | order | deformation | witness | vacuum | residual | anomaly | representationCharge
  | baseline | bounded | scale | quotientStable | noSelector | noGaugeArtifact | noDownstreamImport

structure NativeFamily (Clause : Type) where
  Raw : Type
  rawOccurrence : Raw → Occurrence p
  InheritedSlot : Occurrence p → Type
  refine : (x : Raw) → InheritedSlot (rawOccurrence x)
  condition : Clause → Raw → Prop
  Request : Type
  Status : Request → Type
  Reply : Request → Type
  replyEq : (q : Request) → Setoid (Reply q)
  Licensed : Raw → Request → Prop
  Domain : Raw → Request → Type
  status : (x : Raw) → (q : Request) → Status q
  reply : (x : Raw) → (q : Request) → Domain x q → Reply q
  rawLedger : Raw → LedgerProbe → Prop

/-- Unlicensed requests have no observed status/reply. This is NOT a failure
classifier. For licensed requests the exact native undefined/success status,
domain and entire reply-class graph are observed. -/
inductive ProtocolRecord (Status ReplyClass : Type) where
  | unlicensed
  | licensed (domain : Prop) (status : Status) (replies : ReplyClass → Prop)

variable {p rs} {Clause : Type}

/-- Original individual admission conditions, evaluated before the quotient.
This does not derive original qualification/positive existence for arbitrary
input data, nor introduce a finished canonical bridge certificate. -/
abbrev Admitted (F : NativeFamily p Clause) := {x : F.Raw // ∀ c, F.condition c x}

def NativeFamily.occurrence (F : NativeFamily p Clause) (x : Admitted F) : Occurrence p :=
  F.rawOccurrence x.val

def NativeFamily.ledger (F : NativeFamily p Clause) (x : Admitted F) : LedgerProbe → Prop :=
  F.rawLedger x.val

def record (F : NativeFamily p Clause) (x : Admitted F) (q : F.Request) :
    ProtocolRecord (F.Status q) (Quotient (F.replyEq q)) :=
  by
    classical
    exact if F.Licensed x.val q then
      .licensed (Nonempty (F.Domain x.val q)) (F.status x.val q)
        (fun a => ∃ receipt : F.Domain x.val q,
          Quotient.mk (F.replyEq q) (F.reply x.val q receipt) = a)
    else .unlicensed

abbrev Signature (F : NativeFamily p Clause) :=
  ((q : F.Request) → ProtocolRecord (F.Status q) (Quotient (F.replyEq q))) ×
    (LedgerProbe → Prop)

def signature (F : NativeFamily p Clause) (x : Admitted F) : Signature F :=
  ⟨record F x, F.ledger x⟩

/-- MGN1's complete-protocol equivalence, fixed independently of the bridge. -/
def inheritedStanding (F : NativeFamily p Clause) : Setoid (Admitted F) where
  r x z := signature F x = signature F z
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

abbrev EndpointClass (F : NativeFamily p Clause) := Quotient (inheritedStanding F)

def endpointClass (F : NativeFamily p Clause) (x : Admitted F) : EndpointClass F :=
  Quotient.mk _ x

theorem endpoint_class_exact (F : NativeFamily p Clause) (x z : Admitted F) :
    endpointClass F x = endpointClass F z ↔ signature F x = signature F z := by
  constructor
  · intro h
    exact @Quotient.exact _ (inheritedStanding F) x z h
  · intro h
    exact @Quotient.sound _ (inheritedStanding F) x z h

def classSignature (F : NativeFamily p Clause) : EndpointClass F → Signature F :=
  Quotient.lift (signature F) (fun _ _ h => h)

theorem class_signature_readback (F : NativeFamily p Clause) (x : Admitted F) :
    classSignature F (endpointClass F x) = signature F x := rfl

theorem class_signature_injective (F : NativeFamily p Clause) : Function.Injective (classSignature F) := by
  intro x z
  induction x using Quotient.inductionOn with
  | _ a =>
    induction z using Quotient.inductionOn with
    | _ c =>
      intro h
      exact Quotient.sound h

/-- ORIGINAL primitive native maps/laws, on one source and one A6 reduction.
The endpoint families are complete original MGN1/2 families, not arbitrary
chosen probes. The whole family is the inherited source family restricted to
bridge presentations. No finality, bridge classification or reduced-map
identity is received. `execute` is an actual partial native reduction; all
its domain receipts survive, including nonunique receipts. `operationStable`
is its original raw protocol/ledger covariance law, not a betaRed equation.
-/
structure NativeMaps (p : ReductionData y b vs v assemble) (rs : ResidualSchema p) where
  order : NativeFamily p OrderClause
  deformation : NativeFamily p DeformationClause
  whole : NativeFamily p BridgeClause
  Domain : Admitted order → Type
  execute : (o : Admitted order) → Domain o → Admitted deformation
  source : (o : Admitted order) → Domain o → Admitted whole
  orderDetection : (o : Admitted order) → Domain o → OrderWitness p rs
  detectionOccurrence : ∀ o h, (orderDetection o h).occurrence = order.occurrence o
  deformationOccurrence : ∀ o h, deformation.occurrence (execute o h) = order.occurrence o
  sourceOccurrence : ∀ o h, whole.occurrence (source o h) = order.occurrence o
  domainStable : ∀ o c, signature order o = signature order c →
    (Nonempty (Domain o) ↔ Nonempty (Domain c))
  operationStable : ∀ o c, signature order o = signature order c →
    ∀ (h : Domain o) (k : Domain c),
      signature deformation (execute o h) = signature deformation (execute c k)
  orderProjectionStable : ∀ o c (h : Domain o) (k : Domain c),
    signature whole (source o h) = signature whole (source c k) →
      signature order o = signature order c
  deformationProjectionStable : ∀ o c (h : Domain o) (k : Domain c),
    signature whole (source o h) = signature whole (source c k) →
      signature deformation (execute o h) = signature deformation (execute c k)
  product : ∀ o h, whole.ledger (source o h) .product
  representation : ∀ o h, whole.ledger (source o h) .representation
  charge : ∀ o h, whole.ledger (source o h) .charge
  anomaly : ∀ o h, whole.ledger (source o h) .anomaly
  vacuum : ∀ o h, whole.ledger (source o h) .vacuum
  residual : ∀ o h, whole.ledger (source o h) .residual
  baseline : ∀ o h, whole.ledger (source o h) .deformationBaseline
  bounded : ∀ o h, whole.ledger (source o h) .boundedContinuation
  scale : ∀ o h, whole.ledger (source o h) .scaleTransport
  noSelector : ∀ o h, whole.ledger (source o h) .noSelector
  noGaugeArtifact : ∀ o h, whole.ledger (source o h) .noGaugeArtifact
  noDownstreamImport : ∀ o h, whole.ledger (source o h) .noDownstreamImport

variable (m : NativeMaps p rs)

/-- Actual native calls retain every original Type-valued operation receipt. -/
abbrev Call := (o : Admitted m.order) × m.Domain o

def callSource (a : Call m) : Admitted m.whole := m.source a.1 a.2

def bridgeStanding : Setoid (Call m) where
  r a c := (inheritedStanding m.whole).r (callSource m a) (callSource m c)
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

abbrev BridgeClass := Quotient (bridgeStanding m)

def bridgeClass (a : Call m) : BridgeClass m := Quotient.mk _ a

theorem bridge_class_inherited (a c : Call m) :
    bridgeClass m a = bridgeClass m c ↔
      signature m.whole (callSource m a) = signature m.whole (callSource m c) := by
  constructor
  · intro h
    exact @Quotient.exact _ (bridgeStanding m) a c h
  · intro h
    exact @Quotient.sound _ (bridgeStanding m) a c h

def bridgeSignature : BridgeClass m → Signature m.whole :=
  Quotient.lift (fun a => signature m.whole (callSource m a)) (fun _ _ h => h)

def orderClass : BridgeClass m → EndpointClass m.order :=
  Quotient.lift (fun a => endpointClass m.order a.1)
    (fun a c h => Quotient.sound (m.orderProjectionStable a.1 c.1 a.2 c.2 h))

def deformationClass : BridgeClass m → EndpointClass m.deformation :=
  Quotient.lift (fun a => endpointClass m.deformation (m.execute a.1 a.2))
    (fun a c h => Quotient.sound (m.deformationProjectionStable a.1 c.1 a.2 c.2 h))

theorem bridge_signature_readback (a : Call m) :
    bridgeSignature m (bridgeClass m a) = signature m.whole (callSource m a) := rfl

theorem endpoint_readback (a : Call m) :
    orderClass m (bridgeClass m a) = endpointClass m.order a.1 ∧
    deformationClass m (bridgeClass m a) = endpointClass m.deformation (m.execute a.1 a.2) :=
  ⟨rfl, rfl⟩

/-- The supported quotient graph keeps its actual native call witness. -/
def Mediation (o : EndpointClass m.order) (d : EndpointClass m.deformation) : Prop :=
  ∃ a : Call m, endpointClass m.order a.1 = o ∧
    endpointClass m.deformation (m.execute a.1 a.2) = d

theorem mediation_witness_retained (a : Call m) :
    Mediation m (endpointClass m.order a.1)
      (endpointClass m.deformation (m.execute a.1 a.2)) := ⟨a, rfl, rfl⟩

theorem mediation_functional {o : EndpointClass m.order} {d e : EndpointClass m.deformation}
    (hd : Mediation m o d) (he : Mediation m o e) : d = e := by
  rcases hd with ⟨a, ha, hd⟩
  rcases he with ⟨c, hc, he⟩
  have sourceEq : signature m.order a.1 = signature m.order c.1 :=
    (endpoint_class_exact m.order a.1 c.1).mp (ha.trans hc.symm)
  have outputEq := m.operationStable a.1 c.1 sourceEq a.2 c.2
  exact hd.symm.trans (((endpoint_class_exact m.deformation _ _).mpr outputEq).trans he)

abbrev SupportedOrder := {o : EndpointClass m.order // ∃ d, Mediation m o d}

def reducedMediation (o : SupportedOrder m) : EndpointClass m.deformation :=
  Classical.choose o.property

theorem reduced_mediation_graph (o : SupportedOrder m) :
    Mediation m o.val (reducedMediation m o) := Classical.choose_spec o.property

theorem reduced_mediation_exact (o : SupportedOrder m) (d : EndpointClass m.deformation) :
    reducedMediation m o = d ↔ Mediation m o.val d := by
  constructor
  · intro h
    rw [← h]
    exact reduced_mediation_graph m o
  · intro h
    exact mediation_functional m (reduced_mediation_graph m o) h

theorem supported_domain_exact (o : Admitted m.order) :
    (∃ d, Mediation m (endpointClass m.order o) d) ↔ Nonempty (m.Domain o) := by
  constructor
  · rintro ⟨_, a, ha, _⟩
    have h := (endpoint_class_exact m.order a.1 o).mp ha
    exact (m.domainStable a.1 o h).mp ⟨a.2⟩
  · rintro ⟨receipt⟩
    exact ⟨_, mediation_witness_retained m ⟨o, receipt⟩⟩

def supportedCall (a : Call m) : SupportedOrder m :=
  ⟨endpointClass m.order a.1, _, mediation_witness_retained m a⟩

theorem actual_call_reduced_readback (a : Call m) :
    reducedMediation m (supportedCall m a) =
      endpointClass m.deformation (m.execute a.1 a.2) :=
  (reduced_mediation_exact m (supportedCall m a) _).mpr (mediation_witness_retained m a)

theorem independent_receipts_same_quotient (o : Admitted m.order) (h k : m.Domain o) :
    endpointClass m.deformation (m.execute o h) =
      endpointClass m.deformation (m.execute o k) :=
  (endpoint_class_exact m.deformation _ _).mpr (m.operationStable o o rfl h k)

theorem same_reduction_occurrence (a : Call m) :
    (m.orderDetection a.1 a.2).occurrence = m.order.occurrence a.1 ∧
    m.deformation.occurrence (m.execute a.1 a.2) = m.order.occurrence a.1 ∧
    m.whole.occurrence (callSource m a) = m.order.occurrence a.1 :=
  ⟨m.detectionOccurrence a.1 a.2, m.deformationOccurrence a.1 a.2,
    m.sourceOccurrence a.1 a.2⟩

theorem original_deformation_baseline (admitted : AdmissibleReduction p rs) (a : Call m) :
    p.deformationRelation
      (reducedDatum p (m.deformation.occurrence (m.execute a.1 a.2))).deformation
      (v.profile y.target).deformation :=
  admitted.deformationCompatible _

theorem positive_witness_constructs_bridge (a : Call m) : Nonempty (BridgeClass m) :=
  ⟨bridgeClass m a⟩

end AASC.SMOriginalBridgeWitnessReduction
