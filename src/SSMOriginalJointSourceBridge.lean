import SSMOriginalNativeSourceBinding

/-! Original R0I6/N2 full source bridge reception. MGN2 Definitions3.3--3.4,
5.1 and15.1--15.3; MGN3 Definitions3.1--3.7,6.1--7.1 and Theorems7.3/18.1;
CSP-R2.5/3.2. Full original source protocols and primitive source laws are
received at their original conditional boundaries. The canonical quotient,
endpoint maps and supported mediation below are constructed, not supplied.
No universal A6-occurrence map or changed-response probe is required. The
accepted676/677 changed/attained branches retain their existing scopes.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASC.SMOriginalJointSourceBridge
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
  AASC.SMOriginalBridgeWitnessReduction AASC.SMOriginalNativeSourceBinding

abbrev ProtocolSignature {X : Type} (P : SourceProtocol X) :=
  ((q : P.Request) → ProtocolRecord (P.Status q) (Quotient (P.replyEq q))) ×
    (LedgerProbe → Prop)

def pullbackProtocol {X Y : Type} (P : SourceProtocol X) (f : Y → X) :
    SourceProtocol Y where
  Request := P.Request
  Status := P.Status
  Reply := P.Reply
  replyEq := P.replyEq
  Licensed := fun y => P.Licensed (f y)
  Domain := fun y => P.Domain (f y)
  status := fun y => P.status (f y)
  reply := fun y => P.reply (f y)
  ledger := fun y => P.ledger (f y)

theorem pullback_signature {X Y : Type} (P : SourceProtocol X) (f : Y → X) (y : Y) :
    protocolSignature (pullbackProtocol P f) y = protocolSignature P (f y) := rfl

/-- Original query restriction: joint queries are the actual receiving uses;
status and reply readers go BACK to the endpoint. Domain receipts need not
be unique or inverse. Both witnessed directions retain the entire reply graph.
These are primitive source readback laws, not finished signature equations.
The ledger laws are asserted only on the actual carrier Y of this restriction.
-/
structure ProtocolRestriction {X Y : Type} (P : SourceProtocol X)
    (Q : SourceProtocol Y) (f : Y → X) where
  query : P.Request → Q.Request
  statusRead : (q : P.Request) → Q.Status (query q) → P.Status q
  replyRead : (q : P.Request) → Q.Reply (query q) → P.Reply q
  replyRespects : ∀ q a b, (Q.replyEq (query q)).r a b →
    (P.replyEq q).r (replyRead q a) (replyRead q b)
  licence : ∀ y q, Q.Licensed y (query q) ↔ P.Licensed (f y) q
  forwardDomain : (y : Y) → (q : P.Request) →
    P.Licensed (f y) q → P.Domain (f y) q → Q.Domain y (query q)
  backwardDomain : (y : Y) → (q : P.Request) →
    Q.Licensed y (query q) → Q.Domain y (query q) → P.Domain (f y) q
  statusReadback : ∀ y q, Q.Licensed y (query q) → statusRead q (Q.status y (query q)) = P.status (f y) q
  forwardReply : ∀ y q (licensed : P.Licensed (f y) q) (h : P.Domain (f y) q), (P.replyEq q).r
    (replyRead q (Q.reply y (query q) (forwardDomain y q licensed h))) (P.reply (f y) q h)
  backwardReply : ∀ y q (licensed : Q.Licensed y (query q)) (h : Q.Domain y (query q)), (P.replyEq q).r
    (replyRead q (Q.reply y (query q) h)) (P.reply (f y) q (backwardDomain y q licensed h))
  ledgerReadback : ∀ y k, Q.ledger y k ↔ P.ledger (f y) k

namespace ProtocolRestriction
variable {X Y : Type} {P : SourceProtocol X} {Q : SourceProtocol Y} {f : Y → X}
  (r : ProtocolRestriction P Q f)

def replyClass (q : P.Request) : Quotient (Q.replyEq (r.query q)) → Quotient (P.replyEq q) :=
  Quotient.lift (fun a => Quotient.mk _ (r.replyRead q a))
    (fun _ _ h => Quotient.sound (r.replyRespects q _ _ h))

theorem reply_class_readback (q : P.Request) (a : Q.Reply (r.query q)) :
    r.replyClass q (Quotient.mk _ a) = Quotient.mk _ (r.replyRead q a) := rfl

def observation (q : P.Request) :
    ProtocolRecord (Q.Status (r.query q)) (Quotient (Q.replyEq (r.query q))) →
      ProtocolRecord (P.Status q) (Quotient (P.replyEq q))
  | .unlicensed => .unlicensed
  | .licensed domain status replies =>
      .licensed domain (r.statusRead q status)
        (fun a => ∃ b, replies b ∧ r.replyClass q b = a)

theorem original_record_readback (y : Y) (q : P.Request) :
    r.observation q (protocolRecord Q y (r.query q)) = protocolRecord P (f y) q := by
  classical
  by_cases hq : Q.Licensed y (r.query q)
  · have hp := (r.licence y q).mp hq
    simp only [protocolRecord,if_pos hq,if_pos hp,observation]
    have domainEq : Nonempty (Q.Domain y (r.query q)) = Nonempty (P.Domain (f y) q) :=
      propext ⟨fun ⟨h⟩ => ⟨r.backwardDomain y q hq h⟩,
        fun ⟨h⟩ => ⟨r.forwardDomain y q hp h⟩⟩
    have repliesEq :
        (fun a => ∃ b, (∃ h : Q.Domain y (r.query q),
          Quotient.mk (Q.replyEq (r.query q)) (Q.reply y (r.query q) h) = b) ∧
            r.replyClass q b = a) =
        (fun a => ∃ h : P.Domain (f y) q, Quotient.mk (P.replyEq q) (P.reply (f y) q h) = a) := by
      funext a
      apply propext
      constructor
      · rintro ⟨b,⟨h,hb⟩,ha⟩
        have hm : Quotient.mk (P.replyEq q) (r.replyRead q (Q.reply y (r.query q) h)) = a := by
          simpa only [← hb,reply_class_readback] using ha
        exact ⟨r.backwardDomain y q hq h,(Quotient.sound (r.backwardReply y q hq h)).symm.trans hm⟩
      · rintro ⟨h,ha⟩
        refine ⟨Quotient.mk _ (Q.reply y (r.query q) (r.forwardDomain y q hp h)),
          ⟨r.forwardDomain y q hp h,rfl⟩,?_⟩
        exact (Quotient.sound (r.forwardReply y q hp h)).trans ha
    rw [domainEq,r.statusReadback y q hq,repliesEq]
  · have hp : ¬ P.Licensed (f y) q := fun hp => hq ((r.licence y q).mpr hp)
    simp only [protocolRecord,if_neg hq,if_neg hp,observation]

def projectSignature (s : ProtocolSignature Q) : ProtocolSignature P :=
  ⟨fun q => r.observation q (s.1 (r.query q)),s.2⟩

theorem original_signature_readback (y : Y) :
    r.projectSignature (protocolSignature Q y) = protocolSignature P (f y) := by
  apply Prod.ext
  · funext q
    exact r.original_record_readback y q
  · funext k
    exact propext (r.ledgerReadback y k)

theorem complete_comparison_restricts (r : ProtocolRestriction P Q f) (y z : Y)
    (h : protocolSignature Q y = protocolSignature Q z) :
    protocolSignature P (f y) = protocolSignature P (f z) := by
  have h' := congrArg r.projectSignature h
  rw [r.original_signature_readback y,r.original_signature_readback z] at h'
  exact h'
end ProtocolRestriction

/-- Raw, componentwise original protocol agreement. This is not equality of a
chosen output or a completed quotient map. Licence/domain/status/reply graphs
and every inherited ledger predicate remain separate. Unlicensed entries do
not acquire a manufactured failure diagnostic.
-/
structure ProtocolAgreement {X : Type} (P : SourceProtocol X) (x z : X) : Prop where
  licence : ∀ q, P.Licensed x q ↔ P.Licensed z q
  domain : ∀ q, P.Licensed x q → (Nonempty (P.Domain x q) ↔ Nonempty (P.Domain z q))
  status : ∀ q, P.Licensed x q → P.status x q = P.status z q
  replies : ∀ q, P.Licensed x q → ∀ a : Quotient (P.replyEq q),
    (∃ h : P.Domain x q, Quotient.mk _ (P.reply x q h) = a) ↔
      (∃ h : P.Domain z q, Quotient.mk _ (P.reply z q h) = a)
  ledger : ∀ k, P.ledger x k ↔ P.ledger z k

theorem protocol_agreement_signature {X : Type} (P : SourceProtocol X) (x z : X)
    (h : ProtocolAgreement P x z) : protocolSignature P x = protocolSignature P z := by
  classical
  apply Prod.ext
  · funext q
    change protocolRecord P x q = protocolRecord P z q
    by_cases hx : P.Licensed x q
    · have hz := (h.licence q).mp hx
      simp only [protocolRecord,if_pos hx,if_pos hz]
      have hd := propext (h.domain q hx)
      have hr := funext (fun a => propext (h.replies q hx a))
      rw [hd,h.status q hx,hr]
    · have hz : ¬ P.Licensed z q := fun hz => hx ((h.licence q).mpr hz)
      simp only [protocolRecord,if_neg hx,if_neg hz]
  · funext k
    exact propext (h.ledger k)

variable {I : Type} {D : I} {y : OriginalYD I D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  {m : SourceModules y} {p : ReductionData y b vs v assemble} {rs : ResidualSchema p}
  {s : SourceCandidate m p rs} (d : DeformationInput s)

inductive OrderInterface where
  | product | representation | chargeRatio | anomaly | residualVacuum
  | deformation | boundedContinuation | scaleTransport | sameDomain

/-- Original R0I6 second input, AFTER the full deformation quotient is defined.
Word is the original full source witness carrier; it is neither all A6 calls
nor the changed-query subset. The original nine typed witness interfaces and
eleven candidate conditions retain their source interpretation as inputs.
-/
structure OriginalOrderInput (d : DeformationInput s) where
  Word : Type
  Theta : Type
  skin : Setoid Theta
  extraction : Word → Quotient skin
  Interface : OrderInterface → Word → Type
  interfaceReceipt : (w : Word) → (i : OrderInterface) → Interface i w
  deformationCompatibility : Word → SourceAdmitted d → Type
  Envelope : Word → Type
  protocol : SourceProtocol Word
  condition : OrderClause → Word → Prop

variable {d} (o : OriginalOrderInput d)
abbrev OrderAdmitted := {w : o.Word // ∀ c, o.condition c w}
def orderProtocol := pullbackProtocol o.protocol (fun w : OrderAdmitted o => w.val)
def orderStanding : Setoid (OrderAdmitted o) where
  r a c := protocolSignature (orderProtocol o) a = protocolSignature (orderProtocol o) c
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩
abbrev OrderClass := Quotient (orderStanding o)
def orderClass (w : OrderAdmitted o) : OrderClass o := Quotient.mk _ w

theorem order_class_exact (a c : OrderAdmitted o) :
    orderClass o a = orderClass o c ↔
      protocolSignature (orderProtocol o) a = protocolSignature (orderProtocol o) c :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

def fullDeformationProtocol :=
  pullbackProtocol d.protocol (fun w : SourceAdmitted d => w.val)

/-- Original R0I6 third input at ONE fixed source and ONE bridge candidate.
The original raw bridge relation and actual mediation receipts are not a
finished canonical carrier or betaRed. Every endpoint is actually admitted;
no raw witness is selected from an endpoint quotient.
-/
structure OriginalBridgeInput (o : OriginalOrderInput d) where
  Wbr : Type
  word : Wbr → OrderAdmitted o
  deformation : Wbr → SourceAdmitted d
  SameReduction : OrderAdmitted o → SourceAdmitted d → Type
  receipt : (w : Wbr) → SameReduction (word w) (deformation w)
  betaCandidate : OrderClass o → SourceDeformationClass d → Prop
  rawIncidence : ∀ w, betaCandidate (orderClass o (word w))
    (sourceDeformationClass d (deformation w))
  protocol : SourceProtocol Wbr
  condition : BridgeClause → Wbr → Prop

variable {o} (a : OriginalBridgeInput o)
abbrev BridgeAdmitted := {w : a.Wbr // ∀ c, a.condition c w}
def bridgeProtocol := pullbackProtocol a.protocol (fun w : BridgeAdmitted a => w.val)
def wordPoint (w : BridgeAdmitted a) : OrderAdmitted o := a.word w.val
def deformationPoint (w : BridgeAdmitted a) : SourceAdmitted d := a.deformation w.val

/-- Original admitted endpoint-query restrictions in the COMPLETE original
joint protocol. No extra observer or equality of endpoint pairs defines the
whole bridge equivalence. Completeness/source authority remain original
interpretation hypotheses of these actual protocols, not record membership.
-/
structure OriginalQueryRestrictions (a : OriginalBridgeInput o) where
  order : ProtocolRestriction (orderProtocol o) (bridgeProtocol a) (wordPoint a)
  deformation : ProtocolRestriction (fullDeformationProtocol (d := d))
    (bridgeProtocol a) (deformationPoint a)

variable (r : OriginalQueryRestrictions a)
def bridgeStanding : Setoid (BridgeAdmitted a) where
  r x z := protocolSignature (bridgeProtocol a) x = protocolSignature (bridgeProtocol a) z
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩
abbrev BridgeClass := Quotient (bridgeStanding a)
def bridgeClass (w : BridgeAdmitted a) : BridgeClass a := Quotient.mk _ w
def bridgeSignature : BridgeClass a → ProtocolSignature (bridgeProtocol a) :=
  Quotient.lift (protocolSignature (bridgeProtocol a)) (fun _ _ h => h)

theorem bridge_class_exact (x z : BridgeAdmitted a) :
    bridgeClass a x = bridgeClass a z ↔
      protocolSignature (bridgeProtocol a) x = protocolSignature (bridgeProtocol a) z :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem bridge_signature_readback (w : BridgeAdmitted a) :
    bridgeSignature a (bridgeClass a w) = protocolSignature (bridgeProtocol a) w := rfl

theorem complete_bridge_signature_injective : Function.Injective (bridgeSignature a) := by
  intro x z
  induction x using Quotient.inductionOn with
  | _ x =>
    induction z using Quotient.inductionOn with
    | _ z =>
      intro h
      exact Quotient.sound h

def orderProjection : BridgeClass a → OrderClass o :=
  Quotient.lift (fun w => orderClass o (wordPoint a w))
    (fun x z h => Quotient.sound (r.order.complete_comparison_restricts x z h))

def deformationProjection : BridgeClass a → SourceDeformationClass d :=
  Quotient.lift (fun w => sourceDeformationClass d (deformationPoint a w))
    (fun x z h => Quotient.sound (r.deformation.complete_comparison_restricts x z h))

theorem endpoint_projection_readback (w : BridgeAdmitted a) :
    orderProjection a r (bridgeClass a w) = orderClass o (a.word w.val) ∧
    deformationProjection a r (bridgeClass a w) = sourceDeformationClass d (a.deformation w.val) :=
  ⟨rfl,rfl⟩

theorem original_joint_receipt_retained (w : BridgeAdmitted a) :
    Nonempty (a.SameReduction (wordPoint a w) (deformationPoint a w)) := ⟨a.receipt w.val⟩

/-- The actual witnessed graph, filtered by the original individual conditions.
No candidate edge without an admitted joint witness is silently retained. -/
def ReducedRelation (x : OrderClass o) (z : SourceDeformationClass d) : Prop :=
  ∃ w : BridgeAdmitted a, orderClass o (wordPoint a w) = x ∧
    sourceDeformationClass d (deformationPoint a w) = z

theorem actual_joint_witness_in_reduced_relation (w : BridgeAdmitted a) :
    ReducedRelation a (orderClass o (wordPoint a w))
      (sourceDeformationClass d (deformationPoint a w)) := ⟨w,rfl,rfl⟩

theorem reduced_relation_has_original_raw_incidence
    (x : OrderClass o) (z : SourceDeformationClass d) (h : ReducedRelation a x z) :
    a.betaCandidate x z := by
  obtain ⟨w,hx,hz⟩ := h
  rw [← hx,← hz]
  exact a.rawIncidence w.val

theorem reduced_relation_is_joint_image (x : OrderClass o) (z : SourceDeformationClass d) :
    ReducedRelation a x z ↔
      ∃ w : BridgeClass a, orderProjection a r w = x ∧ deformationProjection a r w = z := by
  constructor
  · rintro ⟨w,hx,hz⟩
    exact ⟨bridgeClass a w,hx,hz⟩
  · rintro ⟨w,hw⟩
    induction w using Quotient.inductionOn with
    | _ w => exact ⟨w,hw⟩

/-- Original per-receipt native quotient discipline of THIS fixed operation.
This physical source law is received, not inferred from graph covariance or
the name quotientStable. Only the assembled quotient descent is derived.
-/
structure SourceOperationUniqueness (a : OriginalBridgeInput o) : Prop where
  unique : ∀ x z : BridgeAdmitted a,
    protocolSignature (orderProtocol o) (wordPoint a x) =
      protocolSignature (orderProtocol o) (wordPoint a z) →
    ProtocolAgreement d.protocol (deformationPoint a x).val (deformationPoint a z).val

variable (laws : SourceOperationUniqueness a)
theorem reduced_relation_functional (laws : SourceOperationUniqueness a) {x : OrderClass o} {z t : SourceDeformationClass d}
    (hz : ReducedRelation a x z) (ht : ReducedRelation a x t) : z = t := by
  obtain ⟨w,hw,hz⟩ := hz
  obtain ⟨u,hu,ht⟩ := ht
  have hi := (order_class_exact o _ _).mp (hw.trans hu.symm)
  have hs := protocol_agreement_signature d.protocol _ _ (laws.unique w u hi)
  exact hz.symm.trans ((Quotient.sound hs).trans ht)

abbrev SupportedOrder := {x : OrderClass o // ∃ z, ReducedRelation a x z}
def reducedMediation (_laws : SourceOperationUniqueness a) (x : SupportedOrder a) :
    SourceDeformationClass d := Classical.choose x.property

theorem reduced_mediation_graph (x : SupportedOrder a) :
    ReducedRelation a x.val (reducedMediation a laws x) := Classical.choose_spec x.property

theorem reduced_mediation_exact (x : SupportedOrder a) (z : SourceDeformationClass d) :
    reducedMediation a laws x = z ↔ ReducedRelation a x.val z := by
  constructor
  · intro h
    rw [← h]
    exact reduced_mediation_graph a laws x
  · intro h
    exact reduced_relation_functional a laws (reduced_mediation_graph a laws x) h

def supportedOrder (w : BridgeAdmitted a) : SupportedOrder a :=
  ⟨orderClass o (wordPoint a w),_,actual_joint_witness_in_reduced_relation a w⟩

theorem actual_source_reduced_readback (w : BridgeAdmitted a) :
    reducedMediation a laws (supportedOrder a w) =
      sourceDeformationClass d (deformationPoint a w) :=
  (reduced_mediation_exact a laws (supportedOrder a w) _).mpr
    (actual_joint_witness_in_reduced_relation a w)

theorem unique_quotient_output_only (laws : SourceOperationUniqueness a) (w u : BridgeAdmitted a)
    (h : orderClass o (wordPoint a w) = orderClass o (wordPoint a u)) :
    sourceDeformationClass d (deformationPoint a w) =
      sourceDeformationClass d (deformationPoint a u) :=
  reduced_relation_functional a laws
    (actual_joint_witness_in_reduced_relation a w)
    (by rw [h]; exact actual_joint_witness_in_reduced_relation a u)

theorem actual_joint_witness_constructs_carrier (w : BridgeAdmitted a) : Nonempty (BridgeClass a) :=
  ⟨bridgeClass a w⟩

/-- Optional accepted677 branch. The premise is the original RAW source
formation incidence of this supplied use, not a quotient-matching assumption.
No theorem says every original joint witness has this attained A6 form. -/
theorem attained_A6_deformation_readback (w : BridgeAdmitted a)
    (x : Admitted (nativeDeformationFamily d))
    (incidence : a.deformation w.val = intoOriginalPresentation d x) :
    deformationProjection a r (bridgeClass a w) =
      intoOriginalQuotient d (endpointClass (nativeDeformationFamily d) x) := by
  change sourceDeformationClass d (a.deformation w.val) = _
  rw [incidence]
  rfl

end AASC.SMOriginalJointSourceBridge
