import SSMOriginalJointInventory181
import SSMOriginalRootedChain

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace AASC.SMOriginalClassReceipt182
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
open AASC.SMOriginalBridgeWitnessReduction AASC.SMOriginalNativeSourceBinding
open AASC.SMOriginalJointSourceBridge AASC.SMOriginalNeutralSourceInputs
open AASC.SMOriginalNeutralInventory AASC.SMOriginalNeutralCanonicalCore
open AASC.SMOriginalNeutralContextTransport AASC.SMOriginalNeutralReceipt
open AASC.SMOriginalNeutralField AASC.SMOriginalJointInventory181
open AASC.SMOriginalCouplingBinding AASC.SMOriginalCouplingQuotient
open AASC.SMOriginalRootedChain AASC.SMOriginalRootedRestrictions AASC.SMOriginalOldNativeIncidence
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
  {F : OldFixedTarget} {T : Type}

variable (old : CompleteSource (a := a) (entry := entry) (z := z) (p := p) (formed := formed))
  (rows : OriginalBetaPayload (a := a) (F := F) (T := T) (I := I) (y := y))
  (ports : OriginalSourceComparisonPorts old rows)

-- The supported order is formed from the issued class, without selecting a raw witness.
def issuedSupportedOrder (laws : OriginalComparisonLaws old.coupling)
    (w : CouplingWitness old.coupling) : SupportedOrder a :=
  ⟨orderOnClass old.coupling laws old.queryRestrictions (couplingClass old.coupling laws w), _,
    quotient_keeps_same_joint_reduction old.coupling laws old.queryRestrictions _⟩

/-- The complete original rooted comparison receives the 724 bridge observations and
    reduction of the same issued coupling occurrence. Keep its actual application
    and joint incidence outside the quotient. -/
theorem rooted_issued_bridge_readback (laws : OriginalComparisonLaws old.coupling)
    (w : CouplingWitness old.coupling) (q : ApplicationReceipt old.coupling w) :
    let C := couplingClass old.coupling laws w
    let B := bridgeOnClass old.coupling laws C
    let L := (oldRead old rows ports).bridge
    let ev := evaluated old.coupling w q
    (ev.2.1 = q.2 ∧ ev.2.2 = old.coupling.incidence w.1 w.2) ∧
    L.1 B = bridgeSignature a (bridgePoint old.coupling w) ∧
    L.2.1 B = orderPoint old.coupling old.queryRestrictions w ∧
    L.2.2.1 B = AASC.SMOriginalCouplingBinding.deformationPoint old.coupling old.queryRestrictions w ∧
    L.2.2.2.1 (L.2.1 B) (L.2.2.1 B) ∧
    L.2.2.2.2 (issuedSupportedOrder old laws w) = L.2.2.1 B := by
  intro C B L ev
  have graph := quotient_keeps_same_joint_reduction old.coupling laws old.queryRestrictions C
  refine ⟨original_receipts_retained old.coupling w q,?_,rfl,rfl,graph,?_⟩
  · change decodedBridgeSignature old rows ports B = bridgeSignature a (bridgePoint old.coupling w)
    rw [decoded_bridge_law_readback old rows ports]
    rfl
  · exact (reduced_mediation_exact a old.mediationLaw _ _).mpr graph

/-- Exact boundary for recovering the raw origin of a receipt from the
    observed bridge class alone. This is local to the indicated fibre. -/
theorem raw_origin_recovery_iff (B : BridgeClass a) :
    (∃ actual : BridgeAdmitted a, bridgeClass a actual = B ∧
      ∀ t : BridgeAdmitted a, bridgeClass a t = B → actual.val = t.val) ↔
    (∀ t u : BridgeAdmitted a, bridgeClass a t = B → bridgeClass a u = B → t.val = u.val) := by
  constructor
  · rintro ⟨actual,_,recover⟩ t u ht hu
    exact (recover t ht).symm.trans (recover u hu)
  · intro coherent
    induction B using Quotient.inductionOn with
    | _ t => exact ⟨t,rfl,fun u hu => coherent t u rfl hu⟩

end AASC.SMOriginalClassReceipt182


#check AASC.SMOriginalClassReceipt182.issuedSupportedOrder
#print axioms AASC.SMOriginalClassReceipt182.issuedSupportedOrder
#check AASC.SMOriginalClassReceipt182.rooted_issued_bridge_readback
#print axioms AASC.SMOriginalClassReceipt182.rooted_issued_bridge_readback
#check AASC.SMOriginalClassReceipt182.raw_origin_recovery_iff
#print axioms AASC.SMOriginalClassReceipt182.raw_origin_recovery_iff
