import SSMOriginalTetrahedralFormation229

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalSharedFacePair230

open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.AnonymousNeutral
open AASC.SMA5 AASC.SMOriginalNeutralSourceInputs AASC.SMOriginalNeutralSourceRoot
open AASC.SMOriginalNeutralReceipt AASC.SMOriginalNeutralComparison AASC.SMOriginalNeutralCanonicalCore
open AASC.SMOriginalNeutralMixedHistory

variable {U : Type} {D : U} {y : OriginalYD U D} {owner : y.a1.Presentation y.target}
variable {I : Type} [Fintype I] [DecidableEq I]
variable (z : EdgePhases I) (p : OriginalFamilyParameters) (entry : SourceEntry y owner)
variable {formed : entry.CopyDomain I z p} {E : ℝ}

/-- The original distinct-root matrix grant supplies this exact pair call. -/
def issuedOccupiedPair (receipt : Receipt entry z p formed E) (i j : I) (distinct : i ≠ j) :
    NativeCall z p (permissions entry.inherited z p) :=
  let roots := occupationEquiv entry z p receipt
  let r := (roots i).val
  let s := (roots j).val
  let apart : r ≠ s := (canonicalCandidateEquiv z p).injective.ne distinct
  .matrix (pairQuestion z p r s) (entry.matrixFormation I z p formed (.pair r s apart))

theorem occupied_pair_exact_original_extension
    (receipt : Receipt entry z p formed E) (i j : I) (distinct : i ≠ j) :
    let roots := occupationEquiv entry z p receipt
    let r := (roots i).val
    let s := (roots j).val
    let apart : r ≠ s := (canonicalCandidateEquiv z p).injective.ne distinct
    let a := permissions entry.inherited z p
    let before := entries z p a receipt.prior
    let after := entries z p a (.append receipt.prior (issuedOccupiedPair z p entry receipt i j distinct))
    rootIndex z p r = i ∧ rootIndex z p s = j ∧
    after = before ++ [.matrix (pairQuestion z p r s)
      (entry.matrixFormation I z p formed (.pair r s apart)) (.ok (.scalar 1))] ∧
    firstFailureFrom z p a 0 after = firstFailureFrom z p a 0 before := by
  dsimp only
  let r := (occupationEquiv entry z p receipt i).val
  let s := (occupationEquiv entry z p receipt j).val
  let apart : r ≠ s := (canonicalCandidateEquiv z p).injective.ne distinct
  let a := permissions entry.inherited z p
  let event : Event z p a := .matrix (pairQuestion z p r s)
    (entry.matrixFormation I z p formed (.pair r s apart)) (.ok (.scalar 1))
  let before := entries z p a receipt.prior
  have raw : evalOriginalFamilyUse z p (pairQuestion z p r s) = .ok (.scalar 1) := by
    rw [pair_question_actual, pair_complete z p apart]
  have extension : entries z p a
      (.append receipt.prior (issuedOccupiedPair z p entry receipt i j distinct)) = before ++ [event] := by
    change before ++ [Event.matrix (pairQuestion z p r s)
      (entry.matrixFormation I z p formed (.pair r s apart))
      (evalOriginalFamilyUse z p (pairQuestion z p r s))] = before ++ [event]
    rw [raw]
  refine ⟨root_index_apply z p i, root_index_apply z p j, extension, ?_⟩
  rw [extension]
  change firstFailureFrom z p a 0 (before ++ [event]) = firstFailureFrom z p a 0 before
  have preserves (priorEvents : List (Event z p a)) (n : Nat) :
      firstFailureFrom z p a n (priorEvents ++ [event]) = firstFailureFrom z p a n priorEvents := by
    induction priorEvents generalizing n with
    | nil => rfl
    | cons head tail ih =>
      cases h : eventFailure z p a head with
      | none => simpa only [List.cons_append, firstFailureFrom, h] using ih (n + 1)
      | some f => simp only [List.cons_append, firstFailureFrom, h]
  exact preserves before 0

private theorem matrixEventReadback {a : Permissions.{0,0,0,0,0} z p}
    {q q' : OriginalFamilyUse I} {before after : List (Event z p a)}
    (key : q = q') (permit : a.matrix q)
    (read : after = before ++ [.matrix q permit (.ok (.scalar 1))]) :
    ∃ permit' : a.matrix q', after = before ++ [.matrix q' permit' (.ok (.scalar 1))] := by
  cases key
  exact ⟨permit, read⟩
variable {J : Type} {raw : ComparisonCochain J PhaseAdditive}

theorem two_faces_issue_original_pair_at_shared_roots
    (first second : MinimalArchitecture raw) (initial : ℝ)
    (firstReceipt : Receipt entry (sourcePhases first) p (sourceFormation entry first p) initial)
    (secondReceipt : Receipt entry (sourcePhases second) p (sourceFormation entry second p) initial)
    (i j : Support first) (i' j' : Support second)
    (start : i.val = i'.val) (finish : j.val = j'.val) (distinct : i.val ≠ j.val) :
    let z₁ := sourcePhases first
    let z₂ := sourcePhases second
    let a₁ := permissions entry.inherited z₁ p
    let a₂ := permissions entry.inherited z₂ p
    let apart₁ : i ≠ j := fun eq => distinct (congrArg Subtype.val eq)
    let apart₂ : i' ≠ j' := fun eq => distinct (start.trans ((congrArg Subtype.val eq).trans finish.symm))
    let before₁ := entries z₁ p a₁ firstReceipt.prior
    let before₂ := entries z₂ p a₂ secondReceipt.prior
    let after₁ := entries z₁ p a₁ (.append firstReceipt.prior (issuedOccupiedPair z₁ p entry firstReceipt i j apart₁))
    let after₂ := entries z₂ p a₂ (.append secondReceipt.prior (issuedOccupiedPair z₂ p entry secondReceipt i' j' apart₂))
    (∃ permit : a₁.matrix (.generator (.pair i j)),
      after₁ = before₁ ++ [.matrix (.generator (.pair i j)) permit (.ok (.scalar 1))]) ∧
    (∃ permit : a₂.matrix (.generator (.pair i' j')),
      after₂ = before₂ ++ [.matrix (.generator (.pair i' j')) permit (.ok (.scalar 1))]) ∧
    firstFailureFrom z₁ p a₁ 0 after₁ = firstFailureFrom z₁ p a₁ 0 before₁ ∧
    firstFailureFrom z₂ p a₂ 0 after₂ = firstFailureFrom z₂ p a₂ 0 before₂ := by
  dsimp only
  have firstStep := occupied_pair_exact_original_extension (sourcePhases first) p entry firstReceipt i j
    (fun eq => distinct (congrArg Subtype.val eq))
  have secondStep := occupied_pair_exact_original_extension (sourcePhases second) p entry secondReceipt i' j'
    (fun eq => distinct (start.trans ((congrArg Subtype.val eq).trans finish.symm)))
  dsimp only at firstStep secondStep
  refine ⟨?_, ?_, firstStep.2.2.2, secondStep.2.2.2⟩
  · refine matrixEventReadback _ _ ?_ _ firstStep.2.2.1
    rw [pairQuestion, firstStep.1, firstStep.2.1]
  · refine matrixEventReadback _ _ ?_ _ secondStep.2.2.1
    rw [pairQuestion, secondStep.1, secondStep.2.1]

end AASC.SMOriginalSharedFacePair230





#check AASC.SMOriginalSharedFacePair230.issuedOccupiedPair
#print axioms AASC.SMOriginalSharedFacePair230.issuedOccupiedPair
#check AASC.SMOriginalSharedFacePair230.occupied_pair_exact_original_extension
#print axioms AASC.SMOriginalSharedFacePair230.occupied_pair_exact_original_extension
#check AASC.SMOriginalSharedFacePair230.two_faces_issue_original_pair_at_shared_roots
#print axioms AASC.SMOriginalSharedFacePair230.two_faces_issue_original_pair_at_shared_roots
