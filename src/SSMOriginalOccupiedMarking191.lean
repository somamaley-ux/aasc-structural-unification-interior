import SSMOriginalHiggsOrbit188
import SSMOriginalMarkedRoleIncidence

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASC.SMOriginalOccupiedMarking191
open AASC.SMOriginalCouplingQuotient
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



open AASCKleinGordon.StructuralSM.ActualLawReception
open AASC.SMOriginalMarkedRoleIncidence

variable {formed : entry.CopyDomain I z p} {E : ℝ}

local notation "Roots" => OccN entry z p formed E

theorem occupied_markings_have_unique_relabeling (m n : Roots ≃ I) :
    ∃! σ : Equiv.Perm I, m.trans σ = n := by
  refine ⟨m.symm.trans n, ?_, ?_⟩
  · ext r
    simp
  · intro σ h
    apply Equiv.ext
    intro i
    have hAt := congrArg (fun e : Roots ≃ I => e (m.symm i)) h
    simpa using hAt

variable (c : OriginalCouplingInput a entry z p formed) (s : OriginalRoleInput c)

/-- Keep the original graph and leg, and change only their marked address. -/
def occupiedRoleRemark (m n : Roots ≃ I) (kind : MatterKind) (r : Roots) :
    RoleFibre c s m kind r ≃ RoleFibre c s n kind (n.symm (m r)) where
  toFun x := ⟨x.1, ⟨x.2.val, x.2.property.1,
    x.2.property.2.trans (n.apply_symm_apply _).symm⟩⟩
  invFun x := ⟨x.1, ⟨x.2.val, x.2.property.1,
    x.2.property.2.trans (n.apply_symm_apply _)⟩⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; cases x; rfl

theorem occupied_remark_retains_graph_leg_and_slot (m n : Roots ≃ I)
    (kind : MatterKind) (r : Roots) (x : RoleFibre c s m kind r) :
    let target := occupiedRoleRemark c s m n kind r x
    target.1 = x.1 ∧ target.2.val = x.2.val ∧
    protocolSignature (AASC.SMOriginalMarkedRoleIncidence.slotProtocol c s n kind (n.symm (m r))) target =
      protocolSignature (AASC.SMOriginalMarkedRoleIncidence.slotProtocol c s m kind r) x := by
  exact ⟨rfl, rfl, rfl⟩

theorem occupied_remark_retains_status_and_domain (m n : Roots ≃ I)
    (kind : MatterKind) (r : Roots) (q : s.operatorStatus.Request) :
    (markedStatus c s n).Domain (n.symm (m r), kind) q =
      (markedStatus c s m).Domain (r, kind) q ∧
    protocolSignature (markedStatus c s n) (n.symm (m r), kind) =
      protocolSignature (markedStatus c s m) (r, kind) := by
  rw [original_status_domain_retained, original_status_domain_retained,
    complete_original_status_readback, complete_original_status_readback, n.apply_symm_apply]
  exact ⟨rfl, rfl⟩

end AASC.SMOriginalOccupiedMarking191

#check AASC.SMOriginalOccupiedMarking191.occupied_markings_have_unique_relabeling
#print axioms AASC.SMOriginalOccupiedMarking191.occupied_markings_have_unique_relabeling
#check AASC.SMOriginalOccupiedMarking191.occupiedRoleRemark
#print axioms AASC.SMOriginalOccupiedMarking191.occupiedRoleRemark
#check AASC.SMOriginalOccupiedMarking191.occupied_remark_retains_graph_leg_and_slot
#print axioms AASC.SMOriginalOccupiedMarking191.occupied_remark_retains_graph_leg_and_slot
#check AASC.SMOriginalOccupiedMarking191.occupied_remark_retains_status_and_domain
#print axioms AASC.SMOriginalOccupiedMarking191.occupied_remark_retains_status_and_domain
