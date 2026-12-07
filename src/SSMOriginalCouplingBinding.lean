import SSMOriginalPolynomialRoles
import SSMOriginalJointSourceBridge

/-! Frozen N2, V3 S1.3--5. Original CSP-S Def5.7/Prop5.8 and MGN4
Defs3.2--3.3/5.1--5.3/6.1--6.2/Th7.1. This receives an original coupling
witness/slot graph at the SAME original source and full canonical bridge.
Its represented incidence is indexed by the EXISTING native contraction
operation, before arguments. No free operation callback or value-matching
law is supplied. Actual partial applications land in693 ChargedDomain;
licences and evaluated records are then constructed from693/669.
The retained source qualifications/joint receipts are conditional inputs;
these types do not manufacture their original physical interpretation.
Empty witness/application fibres and every supplied status remain intact.
No neutral Dirac vertex, universal availability, full RealY, full OY/N2,
new physical admission or ancestral Eq6 is claimed by this bounded receiver.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASC.SMOriginalCouplingBinding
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
  {o : OriginalOrderInput d} (a : OriginalBridgeInput o)
  {owner : y.a1.Presentation y.target} (entry : SourceEntry y owner)
  {I : Type} [Fintype I] [DecidableEq I]
  (z : EdgePhases I) (p : OriginalFamilyParameters)

/-- The literal represented operation exists before an application argument.
This mathematical native law by itself grants no standing-coupling authority. -/
def nativeOperation : SourceArgs z p .contraction → Except FamilyFailure ℂ :=
  sourceResult z p .contraction

/-- Original admitted witnesses at ONE original formed source context. Incidence
is a SINGLE original joint receipt for the full bridge, actual source ledgers,
this owner's finite-copy/role context and the literal native operation.
No value equality, finished current cell or source comparison is an input.
The full slot protocol is independent of witness/application occupancy.
-/
structure OriginalCouplingInput (formed : entry.CopyDomain I z p) where
  Slot : Type
  slotProtocol : SourceProtocol Slot
  WY : Slot → Type
  protocol : SourceProtocol ((k : Slot) × WY k)
  bridge : (k : Slot) → WY k → BridgeClass a
  Incidence : (k : Slot) → WY k → entry.CopyDomain I z p →
    (native : TypeRoleDatum I) → actualRoleLicence entry.inherited native →
    BridgeClass a → ProductData m → RepresentationData m → ChargeData m →
    m.Anomaly → m.Residual →
    (SourceArgs z p .contraction → Except FamilyFailure ℂ) → Type
  incidence : ∀ k w, Incidence k w formed
    (typeRoleDatum z p (permissions entry.inherited z p)
      (primitiveLicence entry.inherited z p) (entry.chargedRequest I z p)
      (entry.extraRequest I z p))
    (receivedRoleLicence entry z p formed) (bridge k w)
    (AASC.SMOriginalNativeSourceBinding.productProjection src)
    (AASC.SMOriginalNativeSourceBinding.representationProjection src)
    (AASC.SMOriginalNativeSourceBinding.chargeProjection src)
    (AASC.SMOriginalNativeSourceBinding.anomalyProjection src)
    (AASC.SMOriginalNativeSourceBinding.residualProjection src) (nativeOperation z p)
  Application : (k : Slot) → WY k → entry.ChargedDomain I z p → Type

variable {a entry z p} {formed : entry.CopyDomain I z p}
  (c : OriginalCouplingInput a entry z p formed)

abbrev CouplingWitness := (k : c.Slot) × c.WY k

/-- Availability is the original witness image, not a classifier of status. -/
def WitnessedSlot (k : c.Slot) : Prop := Nonempty (c.WY k)

def bridgePoint (w : CouplingWitness c) : BridgeClass a := c.bridge w.1 w.2

def orderPoint (r : OriginalQueryRestrictions a) (w : CouplingWitness c) : OrderClass o :=
  orderProjection a r (bridgePoint c w)

def deformationPoint (r : OriginalQueryRestrictions a) (w : CouplingWitness c) :
    SourceDeformationClass d :=
  AASC.SMOriginalJointSourceBridge.deformationProjection a r (bridgePoint c w)

theorem same_bridge_reduced_incidence (r : OriginalQueryRestrictions a)
    (w : CouplingWitness c) :
    ReducedRelation a (orderPoint c r w) (deformationPoint c r w) :=
  (reduced_relation_is_joint_image a r _ _).mpr ⟨bridgePoint c w,rfl,rfl⟩

/-- The original complete protocol is retained; a scalar observation does not
replace its quotient, domains, statuses, reply graphs or inherited ledger. -/
def originalSignature (w : CouplingWitness c) := protocolSignature c.protocol w

/-- A native request and its original graph receipt, not a total selector. -/
abbrev ApplicationReceipt (w : CouplingWitness c) :=
  (q : entry.ChargedDomain I z p) × c.Application w.1 w.2 q

def invocation (w : CouplingWitness c) (q : ApplicationReceipt c w) :
    ContractionInput z p := entry.chargedRequest I z p q.1

def arguments (w : CouplingWitness c) (q : ApplicationReceipt c w) :
    SourceArgs z p .contraction := chargedArguments z p (invocation c w q)

def permission (w : CouplingWitness c) (q : ApplicationReceipt c w) :
    entry.inherited.useLic I z p (.charged (invocation c w q)) :=
  entry.chargedFormation I z p formed q.1

/-- The computed event and BOTH original receipt fibres stay together. -/
def evaluated (w : CouplingWitness c) (q : ApplicationReceipt c w) :=
  (evaluateContraction z p
    (Permit := fun call => entry.inherited.useLic I z p (.charged call))
    (invocation c w q) (permission c w q), q.2, c.incidence w.1 w.2)

theorem original_receipts_retained (w : CouplingWitness c) (q : ApplicationReceipt c w) :
    (evaluated c w q).2.1 = q.2 ∧
      (evaluated c w q).2.2 = c.incidence w.1 w.2 := ⟨rfl,rfl⟩

theorem application_computes (w : CouplingWitness c) (q : ApplicationReceipt c w) :
    (evaluated c w q).1.value =
      fullFamilyContraction I (chargedParameters z) (invocation c w q).higgs
        (fieldCoordinates z p (invocation c w q).left)
        (fieldCoordinates z p (invocation c w q).right) := rfl

theorem literal_operation_application (w : CouplingWitness c)
    (q : ApplicationReceipt c w) :
    nativeOperation z p (arguments c w q) = .ok (contractionValue z p (invocation c w q)) :=
  required_charged_native_binding z p (invocation c w q)

def leftPorts (w : CouplingWitness c) (q : ApplicationReceipt c w) :=
  AASC.SMOriginalPolynomialRoles.canonicalRootPorts z p (invocation c w q).left

def rightPorts (w : CouplingWitness c) (q : ApplicationReceipt c w) :=
  AASC.SMOriginalPolynomialRoles.canonicalRootPorts z p (invocation c w q).right

theorem both_operands_reconstruct (w : CouplingWitness c)
    (q : ApplicationReceipt c w) :
    AASC.SMOriginalPolynomialRoles.assemble (leftPorts c w q) =
        fieldCoordinates z p (invocation c w q).left ∧
      AASC.SMOriginalPolynomialRoles.assemble (rightPorts c w q) =
        fieldCoordinates z p (invocation c w q).right :=
  ⟨AASC.SMOriginalPolynomialRoles.assemble_ports _,
    AASC.SMOriginalPolynomialRoles.assemble_ports _⟩

theorem evaluated_from_complete_ports (w : CouplingWitness c) (q : ApplicationReceipt c w) :
    (evaluated c w q).1.value =
      fullFamilyContraction I (chargedParameters z) (invocation c w q).higgs
        (AASC.SMOriginalPolynomialRoles.assemble (leftPorts c w q))
        (AASC.SMOriginalPolynomialRoles.assemble (rightPorts c w q)) := by
  rw [(both_operands_reconstruct c w q).1,(both_operands_reconstruct c w q).2]
  rfl

/-- The COMPLETE original slot protocol remains queryable even when WY is
empty: licences, partial domains, statuses, reply graphs and ledger survive.
No classifier derives a failure or an absent neutral vertex from emptiness. -/
def slotSignature (k : c.Slot) := protocolSignature c.slotProtocol k

end AASC.SMOriginalCouplingBinding
