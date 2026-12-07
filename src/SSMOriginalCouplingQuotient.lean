import SSMOriginalCouplingBinding

/-! Frozen N2, V3 S1.3--5. MGN4 Defs3.2--3.4,5.1--5.3,6.1--6.2,
Th7.1: original coupling-response comparison is received under its original
primitive per-query preservation laws. We derive its map to the SAME full
canonical bridge and inherited order/deformation endpoints. No completed
bridge equality, signature equality, scalar substitute, artificial joint
kernel, raw bridge selector or positive occupancy is received. These laws
retain original physical/source authority as conditional inputs;723 alone
does not derive them. This is not a completeness theorem for full SigY,
RealY, four current restrictions, Eq6, N2 or Stage5A.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASC.SMOriginalCouplingQuotient
open AASC.SMOriginalCouplingBinding
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
  AASC.SMOriginalBridgeWitnessReduction AASC.SMOriginalNativeSourceBinding
  AASC.SMOriginalJointSourceBridge AASC.SMOriginalNeutralSourceInputs
  AASC.SMOriginalNeutralInventory AASC.SMOriginalNeutralCanonicalCore
  AASC.SMOriginalNeutralContextTransport AASC.SMOriginalNeutralReceipt
  AASC.SMOriginalNeutralField
  AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.ActualGauge
  AASCKleinGordon.StructuralSM.GradedGauge AASCKleinGordon.StructuralSM.GenerationPacket
  AASCKleinGordon.StructuralSM.InvariantTrilinears

variable {U : Type} {D : U} {y : OriginalYD U D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  {m : SourceModules y} {red : ReductionData y b vs v assemble} {rs : ResidualSchema red}
  {src : SourceCandidate m red rs} {d : DeformationInput src}
  {o : OriginalOrderInput d} {a : OriginalBridgeInput o}
  {owner : y.a1.Presentation y.target} {entry : SourceEntry y owner}
  {I : Type} [Fintype I] [DecidableEq I]
  {z : EdgePhases I} {p : OriginalFamilyParameters}


/-- Literal components of an existing original protocol record; no diagnostic
is inferred from an unlicensed request. -/
def recordLicensed {S R : Type} : ProtocolRecord S R → Prop
  | .unlicensed => False
  | .licensed _ _ _ => True

def recordDomain {S R : Type} : ProtocolRecord S R → Prop
  | .unlicensed => False
  | .licensed domain _ _ => domain

def recordStatus {S R : Type} : ProtocolRecord S R → Option S
  | .unlicensed => none
  | .licensed _ status _ => some status

def recordReplies {S R : Type} : ProtocolRecord S R → R → Prop
  | .unlicensed => fun _ => False
  | .licensed _ _ replies => replies

/-- Equality is derived from original licence, domain, status and BOTH actual
reply-occurrence directions. No whole-record equality is a field. -/
theorem original_record_ext {S R : Type} (x y : ProtocolRecord S R)
    (licence : recordLicensed x ↔ recordLicensed y)
    (domain : recordLicensed x → (recordDomain x ↔ recordDomain y))
    (status : recordLicensed x → recordStatus x = recordStatus y)
    (forward : recordLicensed x → ∀ r, recordReplies x r → recordReplies y r)
    (backward : recordLicensed x → ∀ r, recordReplies y r → recordReplies x r) : x = y := by
  cases x with
  | unlicensed =>
    cases y with
    | unlicensed => rfl
    | licensed d s r => exact False.elim (licence.mpr True.intro)
  | licensed dx sx rx =>
    cases y with
    | unlicensed => exact False.elim (licence.mp True.intro)
    | licensed dy sy ry =>
      have hd : dx = dy := propext (domain True.intro)
      have hs : sx = sy := Option.some.inj (status True.intro)
      have hr : rx = ry := funext (fun r => propext
        ⟨forward True.intro r,backward True.intro r⟩)
      cases hd
      cases hs
      cases hr
      rfl

variable {formed : entry.CopyDomain I z p}
  (c : OriginalCouplingInput a entry z p formed)

def originalBridgeRecord (w : CouplingWitness c) (q : (bridgeProtocol a).Request) :=
  (bridgeSignature a (bridgePoint c w)).1 q

/-- Def3.2 supplies original coupling-response equivalence. Defs3.3--3.4
require quotient-stability of its original complete observations. These are
primitive original source laws, not derived authority or assumed final maps.
The independent all-slot protocol remains in c even when WY is empty.
-/
structure OriginalComparisonLaws where
  standing : Setoid (CouplingWitness c)
  coupling : ∀ x y, standing.r x y → ProtocolAgreement c.protocol x y
  slot : ∀ x y, standing.r x y → ProtocolAgreement c.slotProtocol x.1 y.1
  bridgeLicence : ∀ x y, standing.r x y → ∀ q,
    recordLicensed (originalBridgeRecord c x q) ↔ recordLicensed (originalBridgeRecord c y q)
  bridgeDomain : ∀ x y, standing.r x y → ∀ q,
    recordLicensed (originalBridgeRecord c x q) →
      (recordDomain (originalBridgeRecord c x q) ↔ recordDomain (originalBridgeRecord c y q))
  bridgeStatus : ∀ x y, standing.r x y → ∀ q,
    recordLicensed (originalBridgeRecord c x q) →
      recordStatus (originalBridgeRecord c x q) = recordStatus (originalBridgeRecord c y q)
  bridgeForwardReply : ∀ x y, standing.r x y → ∀ q,
    recordLicensed (originalBridgeRecord c x q) → ∀ r,
      recordReplies (originalBridgeRecord c x q) r → recordReplies (originalBridgeRecord c y q) r
  bridgeBackwardReply : ∀ x y, standing.r x y → ∀ q,
    recordLicensed (originalBridgeRecord c x q) → ∀ r,
      recordReplies (originalBridgeRecord c y q) r → recordReplies (originalBridgeRecord c x q) r
  bridgeLedger : ∀ x y, standing.r x y → ∀ k,
    (bridgeSignature a (bridgePoint c x)).2 k ↔ (bridgeSignature a (bridgePoint c y)).2 k

variable (laws : OriginalComparisonLaws c)

abbrev CouplingClass := Quotient laws.standing

def couplingClass (w : CouplingWitness c) : CouplingClass c laws := Quotient.mk _ w

theorem original_class_exact (x y : CouplingWitness c) :
    couplingClass c laws x = couplingClass c laws y ↔ laws.standing.r x y :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem complete_bridge_record_preserved (x y : CouplingWitness c)
    (h : laws.standing.r x y) (q : (bridgeProtocol a).Request) :
    originalBridgeRecord c x q = originalBridgeRecord c y q :=
  original_record_ext _ _ (laws.bridgeLicence x y h q)
    (laws.bridgeDomain x y h q) (laws.bridgeStatus x y h q)
    (laws.bridgeForwardReply x y h q) (laws.bridgeBackwardReply x y h q)

theorem complete_bridge_signature_preserved (x y : CouplingWitness c)
    (h : laws.standing.r x y) :
    bridgeSignature a (bridgePoint c x) = bridgeSignature a (bridgePoint c y) := by
  apply Prod.ext
  · funext q
    exact complete_bridge_record_preserved c laws x y h q
  · funext k
    exact propext (laws.bridgeLedger x y h k)

theorem actual_bridge_preserved (x y : CouplingWitness c)
    (h : laws.standing.r x y) : bridgePoint c x = bridgePoint c y :=
  complete_bridge_signature_injective a (complete_bridge_signature_preserved c laws x y h)

/-- The original quotient maps to the ACTUAL723 bridge, without selecting any
raw bridge representative. No converse/injectivity into the bridge is claimed. -/
def bridgeOnClass : CouplingClass c laws → BridgeClass a :=
  Quotient.lift (bridgePoint c) (fun x y h => actual_bridge_preserved c laws x y h)

def signatureOnClass :=
  Quotient.lift (originalSignature c)
    (fun x y h => protocol_agreement_signature c.protocol x y (laws.coupling x y h))

def slotOnClass :=
  Quotient.lift (slotSignature c ∘ Sigma.fst)
    (fun x y h => protocol_agreement_signature c.slotProtocol x.1 y.1 (laws.slot x y h))

/-- Full slot records remain available independently of quotient occupancy. -/
def completeSlotAtlas := slotSignature c

def orderOnClass (r : OriginalQueryRestrictions a) : CouplingClass c laws → OrderClass o :=
  orderProjection a r ∘ bridgeOnClass c laws

def deformationOnClass (r : OriginalQueryRestrictions a) :
    CouplingClass c laws → SourceDeformationClass d :=
  AASC.SMOriginalJointSourceBridge.deformationProjection a r ∘ bridgeOnClass c laws

theorem bridge_quotient_readback (w : CouplingWitness c) :
    bridgeOnClass c laws (couplingClass c laws w) = bridgePoint c w := rfl

theorem original_signature_quotient_readback (w : CouplingWitness c) :
    signatureOnClass c laws (couplingClass c laws w) = originalSignature c w := rfl

theorem original_slot_quotient_readback (w : CouplingWitness c) :
    slotOnClass c laws (couplingClass c laws w) = slotSignature c w.1 := rfl

theorem complete_slot_atlas_retained (k : c.Slot) :
    completeSlotAtlas c k = protocolSignature c.slotProtocol k := rfl

theorem inherited_endpoint_readback (r : OriginalQueryRestrictions a) (w : CouplingWitness c) :
    orderOnClass c laws r (couplingClass c laws w) = orderPoint c r w ∧
    deformationOnClass c laws r (couplingClass c laws w) =
      AASC.SMOriginalCouplingBinding.deformationPoint c r w := ⟨rfl,rfl⟩

theorem quotient_keeps_same_joint_reduction (r : OriginalQueryRestrictions a)
    (w : CouplingClass c laws) :
    ReducedRelation a (orderOnClass c laws r w) (deformationOnClass c laws r w) := by
  induction w using Quotient.inductionOn with
  | _ w => exact same_bridge_reduced_incidence c r w

theorem quotient_bridge_image_exact (b : BridgeClass a) :
    (∃ q : CouplingClass c laws, bridgeOnClass c laws q = b) ↔
      ∃ w : CouplingWitness c, bridgePoint c w = b := by
  constructor
  · rintro ⟨q,hq⟩
    induction q using Quotient.inductionOn with
    | _ w => exact ⟨w,hq⟩
  · rintro ⟨w,hw⟩
    exact ⟨couplingClass c laws w,hw⟩

end AASC.SMOriginalCouplingQuotient
