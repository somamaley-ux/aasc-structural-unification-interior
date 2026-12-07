import SSMOriginalTriangleLabels216

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalBoundaryLabels217

open AASCKleinGordon.StructuralSM.GenerationPacket
open AASC.SMA5 AASC.SMOriginalNeutralSourceInputs AASC.SMOriginalNeutralReceipt
open AASC.SMOriginalNeutralMixedHistory AASC.SMOriginalNeutralContextTransport
open AASC.SMOriginalNeutralBoundaryUse AASC.SMOriginalNeutralBoundaryRecord
open AASC.SMOriginalNeutralCanonicalCore AASC.SMOriginalNeutralField
open AASC.SMOriginalNetworkCoverage AASC.SMOriginalBoundaryProgram212
open AASC.SMOriginalTriangleLabels216

variable {I T : Type} [Fintype I] [DecidableEq I]
variable (z : EdgePhases I) (p : OriginalFamilyParameters)
variable {U : Type} {D : U} {y : OriginalYD U D} {owner : y.a1.Presentation y.target}
variable {entry : SourceEntry y owner} {formed : entry.CopyDomain I z p} {E : ℝ}

local notation "A" => permissions entry.inherited z p
local notation "Roots" => AASC.SMOriginalNeutralSourceInputs.OccN entry z p formed E
variable (receipt : Receipt entry z p formed E) (mark : AASC.SMOriginalNeutralSourceInputs.OccN entry z p formed E ≃ T)
variable (bnd : AASC.SMOriginalNeutralReceipt.CommonBoundary z p
  (AASC.SMOriginalNeutralSourceInputs.permissions entry.inherited z p) receipt.assignment E)

def assignmentMark : receipt.assignment.Carrier ≃ T :=
  (Equiv.ofBijective
    (fun i : receipt.assignment.Carrier => (⟨receipt.assignment.assign i,
      receipt_occupies_every_candidate entry z p receipt (receipt.assignment.assign i)⟩ : Roots))
    ⟨by
       intro i j h
       exact receipt.assignment.injective (congrArg Subtype.val h),
     by
       intro r
       obtain ⟨i, h⟩ := eligible_covers_source z p receipt.assignment r.val
       exact ⟨i, Subtype.ext h⟩⟩).trans mark

def labelledBoundary (prepare detect : T) :
    Σ q : BoundaryInput (canonicalSource z p), (A).boundary q :=
  let i := (assignmentMark z p receipt mark).symm prepare
  let j := (assignmentMark z p receipt mark).symm detect
  ⟨assignedBoundary z p receipt.assignment i j bnd.length E, bnd.permission i j⟩

theorem labelled_boundary_recovers_original_call (i j : receipt.assignment.Carrier) :
    labelledBoundary z p receipt mark bnd
      (assignmentMark z p receipt mark i) (assignmentMark z p receipt mark j) =
      ⟨assignedBoundary z p receipt.assignment i j bnd.length E, bnd.permission i j⟩ := by
  let request (pair : receipt.assignment.Carrier × receipt.assignment.Carrier) :
      Σ q : BoundaryInput (canonicalSource z p), (A).boundary q :=
    ⟨assignedBoundary z p receipt.assignment pair.1 pair.2 bnd.length E, bnd.permission pair.1 pair.2⟩
  let m := assignmentMark z p receipt mark
  change request (m.symm (m i), m.symm (m j)) = request (i, j)
  exact congrArg request (Prod.ext (m.symm_apply_apply i) (m.symm_apply_apply j))

def labelledBoundaryAuthority (prepare detect : T) :
    programAuthority (sourceInventory z p)
      (sourcePermission z p A (primitiveLicence entry.inherited z p))
      (boundaryProgram z p (labelledBoundary z p receipt mark bnd prepare detect).1) () :=
  boundaryProgramAuthority z p A (primitiveLicence entry.inherited z p)
    (labelledBoundary z p receipt mark bnd prepare detect).1
    (labelledBoundary z p receipt mark bnd prepare detect).2

def labelledBoundaryReplay (prepare detect : T) (later : List (NativeCall z p A)) :
    History z p A :=
  let input := labelledBoundary z p receipt mark bnd prepare detect
  later.foldl (fun h call => History.append h call)
    (History.append receipt.prior (NativeCall.boundary input.1 input.2))

theorem labelled_boundary_full_readback (prepare detect : T) (later : List (NativeCall z p A)) :
    let input := labelledBoundary z p receipt mark bnd prepare detect
    let history := labelledBoundaryReplay z p receipt mark bnd prepare detect later
    let marked := markedEntries z p A (historyMark z p receipt mark) history
    evaluateProgram (sourceInventory z p) (out := SourceSort.family)
      (boundaryProgram z p input.1) () = .inr (.scalar (fieldBoundaryTrace z p input.1)) ∧
    marked.map Prod.fst = entries z p A history ∧
    markedFirstFailureFrom 0 marked = firstFailureFrom z p A 0 (entries z p A history) := by
  dsimp only
  let input := labelledBoundary z p receipt mark bnd prepare detect
  have energy : 0 < input.1.energy := bnd.positiveEnergy
  refine ⟨?_, marked_history_retains_full_source z p A (historyMark z p receipt mark) _,
    marked_history_failure_exact z p A (historyMark z p receipt mark) _⟩
  change evaluateProgram (sourceInventory z p) (out := SourceSort.family)
    (boundaryProgram z p input.1) () = .inr (.scalar (fieldBoundaryTrace z p input.1))
  rw [boundary_program_matches_source_record z p A (matrixProjection z p A receipt.prior)
      input.1 input.2, native_record_actual_status, original_B_from_actual_field z p input.1 energy]

theorem labelled_boundary_replay_original (i j : receipt.assignment.Carrier)
    (later : List (NativeCall z p A)) :
    labelledBoundaryReplay z p receipt mark bnd
      (assignmentMark z p receipt mark i) (assignmentMark z p receipt mark j) later =
    later.foldl (fun h call => History.append h call)
      (History.append receipt.prior (NativeCall.boundary
        (assignedBoundary z p receipt.assignment i j bnd.length E) (bnd.permission i j))) := by
  unfold labelledBoundaryReplay
  rw [labelled_boundary_recovers_original_call]

end AASC.SMOriginalBoundaryLabels217

#check AASC.SMOriginalBoundaryLabels217.assignmentMark
#print axioms AASC.SMOriginalBoundaryLabels217.assignmentMark
#check AASC.SMOriginalBoundaryLabels217.labelledBoundary
#print axioms AASC.SMOriginalBoundaryLabels217.labelledBoundary
#check AASC.SMOriginalBoundaryLabels217.labelled_boundary_recovers_original_call
#print axioms AASC.SMOriginalBoundaryLabels217.labelled_boundary_recovers_original_call
#check AASC.SMOriginalBoundaryLabels217.labelledBoundaryAuthority
#print axioms AASC.SMOriginalBoundaryLabels217.labelledBoundaryAuthority
#check AASC.SMOriginalBoundaryLabels217.labelledBoundaryReplay
#print axioms AASC.SMOriginalBoundaryLabels217.labelledBoundaryReplay
#check AASC.SMOriginalBoundaryLabels217.labelled_boundary_full_readback
#print axioms AASC.SMOriginalBoundaryLabels217.labelled_boundary_full_readback
#check AASC.SMOriginalBoundaryLabels217.labelled_boundary_replay_original
#print axioms AASC.SMOriginalBoundaryLabels217.labelled_boundary_replay_original
