import SSMOriginalLoopOrientation215

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalTriangleLabels216

open AASCKleinGordon.StructuralSM.GenerationPacket AASCKleinGordon.StructuralSM.PreformedLaw
open AASC.SMOriginalNetworkCoverage AASC.SMOriginalNeutralContextTransport
open AASC.SMOriginalNeutralMixedHistory AASC.SMOriginalNeutralSourceInputs
open AASC.SMOriginalLicensedLoop214 AASC.SMOriginalLoopOrientation215 AASC.SMA5

variable {I T : Type} [Fintype I] [DecidableEq I]
variable (z : EdgePhases I) (p : OriginalFamilyParameters)
variable {U : Type} {D : U} {y : OriginalYD U D} {owner : y.a1.Presentation y.target}
variable {entry : SourceEntry y owner} {formed : entry.CopyDomain I z p} {E : ℝ}

local notation "Triangle" => OccupiedTriangle z p (entry := entry) (formed := formed) (E := E)
local notation "Roots" => OccN entry z p formed E
local notation "A" => permissions entry.inherited z p

def retainedRootLabel (mark : Roots ≃ T) (slot : Fin 3) (q : Triangle) : T :=
  ![mark q.anchor, mark q.second, mark q.third] slot

theorem full_root_labels_identify_original_triangle (mark : Roots ≃ T) {q r : Triangle}
    (labels : ∀ slot, retainedRootLabel z p mark slot q = retainedRootLabel z p mark slot r) :
    q = r := by
  have a : q.anchor = r.anchor := mark.injective (labels 0)
  have b : q.second = r.second := mark.injective (labels 1)
  have c : q.third = r.third := mark.injective (labels 2)
  cases q
  cases r
  cases a
  cases b
  cases c
  rfl

def issuedContinuation (receipt : Receipt entry z p formed E) (q : Triangle)
    (later : List (NativeCall z p A)) : History z p A :=
  later.foldl (fun h call => .append h call)
    (.append receipt.prior (issuedLoopCall z p entry formed q.anchor.val q.second.val q.third.val
      q.anchorSecond q.secondThird q.thirdAnchor))

def historyMark (receipt : Receipt entry z p formed E) (mark : Roots ≃ T) : T ≃ I :=
  mark.symm.trans (occupationEquiv entry z p receipt).symm

def wholeMarkedTriangleReply (receipt : Receipt entry z p formed E) (mark : Roots ≃ T)
    (q : Triangle) :
    ProgramResult (sourceInventory z p) .family ×
      (List (NativeCall z p A) → List (Event z p A × EventReadout T)) :=
  (triangleReply z p q, fun later =>
    markedEntries z p A (historyMark z p receipt mark) (issuedContinuation z p receipt q later))

theorem original_continuation_reply_readback
    (receipt : Receipt entry z p formed E) (mark : Roots ≃ T) (q : Triangle)
    (later : List (NativeCall z p A)) :
    let h := issuedContinuation z p receipt q later
    let output := wholeMarkedTriangleReply z p receipt mark q
    output.1 = .inr (.scalar (AASC.SMOriginalNeutralComparison.loopValue z p
      q.anchor.val q.second.val q.third.val)) ∧
    (output.2 later).map Prod.fst = entries z p A h ∧
    markedFirstFailureFrom 0 (output.2 later) = firstFailureFrom z p A 0 (entries z p A h) :=
  ⟨loop_program_value z p _ _ _,
    marked_history_retains_full_source z p A (historyMark z p receipt mark) _,
    marked_history_failure_exact z p A (historyMark z p receipt mark) _⟩

theorem original_triangle_label_packet_suffices
    (receipt : Receipt entry z p formed E) (mark : Roots ≃ T) :
    Determines (wholeMarkedTriangleReply z p receipt mark) (retainedRootLabel z p mark) Finset.univ := by
  intro q r h
  exact congrArg (wholeMarkedTriangleReply z p receipt mark)
    (full_root_labels_identify_original_triangle z p mark (fun slot => h slot (Finset.mem_univ _)))

/-- Finite inclusion-minimal reconstruction on the attained labels. Each
deletion witness is a pair of actual issued continuations on this same fibre. -/
theorem original_triangle_has_minimal_label_packet
    (receipt : Receipt entry z p formed E) (mark : Roots ≃ T) :
    let reply := wholeMarkedTriangleReply z p receipt mark
    let label := retainedRootLabel z p mark
    ∃ kept : Finset (Fin 3),
      (∃ reconstruct : Set.range (retainedData label kept) → _,
        ∀ q, reconstruct ⟨retainedData label kept q, Set.mem_range_self q⟩ = reply q) ∧
      (∀ smaller : Finset (Fin 3), smaller ⊂ kept → ¬ Determines reply label smaller) ∧
      ∀ slot ∈ kept, ∃ q r : Triangle,
        (∀ j ∈ kept.erase slot, label j q = label j r) ∧ reply q ≠ reply r := by
  dsimp only
  let reply := wholeMarkedTriangleReply z p receipt mark
  let label := retainedRootLabel z p mark
  obtain ⟨kept, hkept, hminimal⟩ :=
    exists_finite_deletion_minimal_packet reply label
      (original_triangle_label_packet_suffices z p receipt mark)
  have factor := (determines_iff_kernel reply label kept).mp hkept
  exact ⟨kept, (image_factorization_iff _ reply).mpr factor, hminimal,
    minimal_packet_each_retained_field_separates reply label kept hminimal⟩

end AASC.SMOriginalTriangleLabels216

#check AASC.SMOriginalTriangleLabels216.retainedRootLabel
#print axioms AASC.SMOriginalTriangleLabels216.retainedRootLabel
#check AASC.SMOriginalTriangleLabels216.full_root_labels_identify_original_triangle
#print axioms AASC.SMOriginalTriangleLabels216.full_root_labels_identify_original_triangle
#check AASC.SMOriginalTriangleLabels216.issuedContinuation
#print axioms AASC.SMOriginalTriangleLabels216.issuedContinuation
#check AASC.SMOriginalTriangleLabels216.wholeMarkedTriangleReply
#print axioms AASC.SMOriginalTriangleLabels216.wholeMarkedTriangleReply
#check AASC.SMOriginalTriangleLabels216.original_continuation_reply_readback
#print axioms AASC.SMOriginalTriangleLabels216.original_continuation_reply_readback
#check AASC.SMOriginalTriangleLabels216.original_triangle_label_packet_suffices
#print axioms AASC.SMOriginalTriangleLabels216.original_triangle_label_packet_suffices
#check AASC.SMOriginalTriangleLabels216.original_triangle_has_minimal_label_packet
#print axioms AASC.SMOriginalTriangleLabels216.original_triangle_has_minimal_label_packet
