import SSMOriginalMixedKernel180
import SSMOriginalCouplingQuotient

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace AASC.SMOriginalJointInventory181
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
open AASC.SMOriginalBridgeWitnessReduction AASC.SMOriginalNativeSourceBinding
open AASC.SMOriginalJointSourceBridge AASC.SMOriginalNeutralSourceInputs
open AASC.SMOriginalNeutralInventory AASC.SMOriginalNeutralCanonicalCore
open AASC.SMOriginalNeutralContextTransport AASC.SMOriginalNeutralReceipt
open AASC.SMOriginalNeutralField
open AASC.SMOriginalCouplingBinding AASC.SMOriginalCouplingQuotient
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.ActualGauge
open AASCKleinGordon.StructuralSM.GradedGauge AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.InvariantTrilinears

variable {U : Type} {D : U} {y : OriginalYD U D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  {m : SourceModules y} {red : ReductionData y b vs v assemble} {rs : ResidualSchema red}
  {src : SourceCandidate m red rs} {d : DeformationInput src}
  {o : OriginalOrderInput d} {a : OriginalBridgeInput o}
  {owner : y.a1.Presentation y.target} {entry : SourceEntry y owner}
  {I : Type} [Fintype I] [DecidableEq I]
  {z : EdgePhases I} {p : OriginalFamilyParameters} {formed : entry.CopyDomain I z p}
  (c : OriginalCouplingInput a entry z p formed)
  (r : OriginalQueryRestrictions a)

/-- Open an attained bridge class only into a proposition. Its original
    order and deformation legs come from one admitted raw joint witness. -/
theorem bridge_has_exact_typed_legs (B : BridgeClass a) :
    ∃ t : BridgeAdmitted a,
      bridgeClass a t = B ∧
      Nonempty (a.SameReduction (wordPoint a t) (AASC.SMOriginalJointSourceBridge.deformationPoint a t)) ∧
      (∀ i : OrderInterface, Nonempty (o.Interface i (wordPoint a t).val)) ∧
      orderProjection a r B = orderClass o (wordPoint a t) ∧
      deformationProjection a r B = sourceDeformationClass d (AASC.SMOriginalJointSourceBridge.deformationPoint a t) ∧
      bridgeSignature a B = protocolSignature (bridgeProtocol a) t := by
  refine Quotient.inductionOn B ?_
  intro t
  exact ⟨t,rfl,⟨a.receipt t.val⟩,fun i => ⟨o.interfaceReceipt (wordPoint a t).val i⟩,rfl,rfl,rfl⟩

/-- The original charged application ties both actual sibling ports and its
    original permission to the same formed entry as the coupling witness.
    The quotient bridge retains its full signature and one joint reduction. -/
theorem joint_entry_inventory (laws : OriginalComparisonLaws c)
    (w : CouplingWitness c) (use : ApplicationReceipt c w) :
    let B := bridgeOnClass c laws (couplingClass c laws w)
    let ev := evaluated c w use
    (ev.2.1 = use.2 ∧ ev.2.2 = c.incidence w.1 w.2) ∧
    nativeOperation z p (arguments c w use) = .ok (contractionValue z p (invocation c w use)) ∧
    (AASC.SMOriginalPolynomialRoles.assemble (leftPorts c w use) =
        fieldCoordinates z p (invocation c w use).left ∧
      AASC.SMOriginalPolynomialRoles.assemble (rightPorts c w use) =
        fieldCoordinates z p (invocation c w use).right) ∧
    (signatureOnClass c laws (couplingClass c laws w) = originalSignature c w ∧
      slotOnClass c laws (couplingClass c laws w) = slotSignature c w.1) ∧
    ReducedRelation a (orderOnClass c laws r (couplingClass c laws w))
      (deformationOnClass c laws r (couplingClass c laws w)) ∧
    ∃ t : BridgeAdmitted a,
      bridgeClass a t = B ∧
      Nonempty (a.SameReduction (wordPoint a t) (AASC.SMOriginalJointSourceBridge.deformationPoint a t)) ∧
      (∀ i : OrderInterface, Nonempty (o.Interface i (wordPoint a t).val)) ∧
      orderOnClass c laws r (couplingClass c laws w) = orderClass o (wordPoint a t) ∧
      deformationOnClass c laws r (couplingClass c laws w) =
        sourceDeformationClass d (AASC.SMOriginalJointSourceBridge.deformationPoint a t) ∧
      bridgeSignature a B = protocolSignature (bridgeProtocol a) t := by
  intro B ev
  exact ⟨original_receipts_retained c w use, literal_operation_application c w use,
    both_operands_reconstruct c w use,
    ⟨original_signature_quotient_readback c laws w,original_slot_quotient_readback c laws w⟩,
    quotient_keeps_same_joint_reduction c laws r _,
    bridge_has_exact_typed_legs r B⟩

/-- When the source retains the actual raw joint occurrence, retain its
    Type-valued reduction and interface receipts without choosing a lift
    from quotient equality. -/
def rawJointInventory (t : BridgeAdmitted a) :
    a.SameReduction (wordPoint a t) (AASC.SMOriginalJointSourceBridge.deformationPoint a t) ×
      ((i : OrderInterface) → o.Interface i (wordPoint a t).val) :=
  ⟨a.receipt t.val, o.interfaceReceipt (wordPoint a t).val⟩

end AASC.SMOriginalJointInventory181


#check AASC.SMOriginalJointInventory181.bridge_has_exact_typed_legs
#print axioms AASC.SMOriginalJointInventory181.bridge_has_exact_typed_legs
#check AASC.SMOriginalJointInventory181.joint_entry_inventory
#print axioms AASC.SMOriginalJointInventory181.joint_entry_inventory
#check AASC.SMOriginalJointInventory181.rawJointInventory
#print axioms AASC.SMOriginalJointInventory181.rawJointInventory
