import SSMOriginalBoundaryLabels217

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalRoleReplay218

open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
open AASC.SMOriginalBridgeWitnessReduction AASC.SMOriginalNativeSourceBinding
open AASC.SMOriginalJointSourceBridge AASC.SMOriginalNeutralSourceInputs
open AASC.SMOriginalCouplingBinding AASC.SMOriginalMarkedRoleIncidence
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.ActualLawReception

/-- The original predicate and Type-valued receipt are kept together at the
same request. A status disposition supplies neither of them. -/
abbrev AdmittedRequest {Raw : Type} (P : SourceProtocol Raw) (x : Raw) :=
  (q : P.Request) × PLift (P.Licensed x q) × P.Domain x q

def replay {Raw : Type} (P : SourceProtocol Raw) (x : Raw) (q : AdmittedRequest P x) :
    (req : P.Request) × P.Status req × P.Reply req :=
  ⟨q.1, P.status x q.1, P.reply x q.1 q.2.2⟩

private theorem replayAlongAddress {Raw : Type} (P : SourceProtocol Raw) {x y : Raw}
    (h : x = y) (q : AdmittedRequest P x) :
    replay P y (Equiv.cast (congrArg (AdmittedRequest P) h) q) = replay P x q := by
  cases h
  rfl

variable {U : Type} {D : U} {y : OriginalYD U D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  {m : SourceModules y} {red : ReductionData y b vs v assemble} {rs : ResidualSchema red}
  {src : SourceCandidate m red rs} {d : DeformationInput src}
  {o : OriginalOrderInput d} {a : OriginalBridgeInput o}
  {owner : y.a1.Presentation y.target} {entry : SourceEntry y owner}
  {I T V : Type} [Fintype I] [DecidableEq I]
  {z : EdgePhases I} {p : OriginalFamilyParameters} {formed : entry.CopyDomain I z p}
  (c : OriginalCouplingInput a entry z p formed) (s : OriginalRoleInput c)

private def roleRemark (mark : T ≃ I) (newMark : V ≃ I) (kind : MatterKind) (i : T) :
    RoleFibre c s mark kind i ≃ RoleFibre c s newMark kind (newMark.symm (mark i)) where
  toFun r := ⟨r.1, r.2.val, r.2.property.1,
    r.2.property.2.trans (newMark.apply_symm_apply (mark i)).symm⟩
  invFun r := ⟨r.1, r.2.val, r.2.property.1,
    r.2.property.2.trans (newMark.apply_symm_apply (mark i))⟩
  left_inv r := by rcases r with ⟨g, n, h⟩; rfl
  right_inv r := by rcases r with ⟨g, n, h⟩; rfl

/-- Relabel both the retained leg occurrence and the entire original request
fibre. The original slot map only reads the unchanged source graph. -/
def remarkedRoleRequests (mark : T ≃ I) (newMark : V ≃ I) (kind : MatterKind) (i : T) :
    ((r : RoleFibre c s mark kind i) × AdmittedRequest (slotProtocol c s mark kind i) r) ≃
    ((r : RoleFibre c s newMark kind (newMark.symm (mark i))) ×
      AdmittedRequest (slotProtocol c s newMark kind (newMark.symm (mark i))) r) where
  toFun x := ⟨roleRemark c s mark newMark kind i x.1, x.2⟩
  invFun x := ⟨(roleRemark c s mark newMark kind i).symm x.1, x.2⟩
  left_inv x := by rcases x with ⟨⟨g, n, h⟩, q⟩; rfl
  right_inv x := by rcases x with ⟨⟨g, n, h⟩, q⟩; rfl

theorem remarked_role_exact_raw_replay (mark : T ≃ I) (newMark : V ≃ I)
    (kind : MatterKind) (i : T)
    (input : (r : RoleFibre c s mark kind i) × AdmittedRequest (slotProtocol c s mark kind i) r) :
    let moved := remarkedRoleRequests c s mark newMark kind i input
    moved.1.1 = input.1.1 ∧
    HEq moved.1.2.val input.1.2.val ∧
    HEq moved.2 input.2 ∧
    replay (slotProtocol c s newMark kind (newMark.symm (mark i))) moved.1 moved.2 =
      replay c.slotProtocol (s.slot input.1.1) input.2 :=
  ⟨rfl, HEq.rfl, HEq.rfl, rfl⟩

/-- The independent operator-status request is transported on its own source
cell, including its original licence and domain receipt. -/
def remarkedStatusRequests (mark : T ≃ I) (newMark : V ≃ I) (kind : MatterKind) (i : T) :
    AdmittedRequest (markedStatus c s mark) (i, kind) ≃
      AdmittedRequest (markedStatus c s newMark) (newMark.symm (mark i), kind) :=
  Equiv.cast (congrArg (AdmittedRequest s.operatorStatus)
    (congrArg (Prod.mk kind) (newMark.apply_symm_apply (mark i)).symm))

theorem remarked_status_exact_raw_replay (mark : T ≃ I) (newMark : V ≃ I)
    (kind : MatterKind) (i : T) (input : AdmittedRequest (markedStatus c s mark) (i, kind)) :
    replay (markedStatus c s newMark) (newMark.symm (mark i), kind)
        (remarkedStatusRequests c s mark newMark kind i input) =
      replay s.operatorStatus (kind, mark i) input :=
  replayAlongAddress s.operatorStatus
    (congrArg (Prod.mk kind) (newMark.apply_symm_apply (mark i)).symm) input

theorem marked_status_exact_dispositions (mark : T ≃ I) (kind : MatterKind) (i : T)
    (q : s.operatorStatus.Request) :
    let P := markedStatus c s mark
    let x := (i, kind)
    (P.Licensed x q ↔ s.operatorStatus.Licensed (kind, mark i) q) ∧
    ((P.Licensed x q ∧ ¬ Nonempty (P.Domain x q)) ↔
      (s.operatorStatus.Licensed (kind, mark i) q ∧
        ¬ Nonempty (s.operatorStatus.Domain (kind, mark i) q))) ∧
    (Nonempty (PLift (P.Licensed x q) × P.Domain x q) ↔
      Nonempty (PLift (s.operatorStatus.Licensed (kind, mark i) q) ×
        s.operatorStatus.Domain (kind, mark i) q)) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

end AASC.SMOriginalRoleReplay218

#check AASC.SMOriginalRoleReplay218.replay
#print axioms AASC.SMOriginalRoleReplay218.replay
#check AASC.SMOriginalRoleReplay218.remarkedRoleRequests
#print axioms AASC.SMOriginalRoleReplay218.remarkedRoleRequests
#check AASC.SMOriginalRoleReplay218.remarked_role_exact_raw_replay
#print axioms AASC.SMOriginalRoleReplay218.remarked_role_exact_raw_replay
#check AASC.SMOriginalRoleReplay218.remarkedStatusRequests
#print axioms AASC.SMOriginalRoleReplay218.remarkedStatusRequests
#check AASC.SMOriginalRoleReplay218.remarked_status_exact_raw_replay
#print axioms AASC.SMOriginalRoleReplay218.remarked_status_exact_raw_replay
#check AASC.SMOriginalRoleReplay218.marked_status_exact_dispositions
#print axioms AASC.SMOriginalRoleReplay218.marked_status_exact_dispositions
