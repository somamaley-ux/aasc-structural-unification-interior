import SSMGenerationFamilyBasisClosure

/-! Actual immutable evaluation histories for one fixed phase packet. Neither
an arbitrary success certificate nor arbitrary stored outcomes are constructor
fields. Coordinate transport re-expresses every retained outcome coherently. -/

noncomputable section
namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem reexpressFamilyArrow_target_gram (F : FamilyBasis I) (s t : FamilySpace)
    (M : Matrix I I ℂ) :
    reexpressFamilyArrow F s t M * star (reexpressFamilyArrow F s t M) =
      reexpressFamilyArrow F t t (M * star M) := by
  rw [reexpressFamilyArrow_star, reexpressFamilyArrow_mul]

theorem reexpressFamilyArrow_source_gram (F : FamilyBasis I) (s t : FamilySpace)
    (M : Matrix I I ℂ) :
    star (reexpressFamilyArrow F s t M) * reexpressFamilyArrow F s t M =
      reexpressFamilyArrow F s s (star M * M) := by
  rw [reexpressFamilyArrow_star, reexpressFamilyArrow_mul]

theorem actual_up_basis_expression (z : EdgePhases I) (F : FamilyBasis I) :
    evalFamilyUseInBasis z F (.generator .up) = .ok (.arrow .upRight .quarkLeft
      ((F .quarkLeft : Matrix I I ℂ) * upYukawa * star (F .upRight : Matrix I I ℂ))) := rfl

theorem actual_weinberg_basis_expression (z : EdgePhases I) (F : FamilyBasis I)
    (μ v : ℝ) (hμ : 0 < μ) (hv : 0 < v) :
    evalFamilyUseInBasis z F (.generator (.weinberg μ v)) =
      .ok (.arrow .leptonLeft .leptonDual
        ((F .leptonDual : Matrix I I ℂ) * neutralWeinbergTensor μ v *
          star (F .leptonLeft : Matrix I I ℂ))) := by
  simp [evalFamilyUseInBasis, evalFamilyGenerator, hμ, hv, reexpressFamilyResult,
    reexpressFamilyValue, reexpressFamilyArrow]

def reexpressFamilyEvent (F : FamilyBasis I) (event : FamilyEvent I) : FamilyEvent I :=
  ⟨event.expression, reexpressFamilyResult F event.outcome⟩

def evaluateFamilyEventInBasis (z : EdgePhases I) (F : FamilyBasis I)
    (e : FamilyUse I) : FamilyEvent I := ⟨e, evalFamilyUseInBasis z F e⟩

theorem evaluateFamilyEvent_coordinate_square (z : EdgePhases I) (F : FamilyBasis I)
    (e : FamilyUse I) :
    evaluateFamilyEventInBasis z F e = reexpressFamilyEvent F (evaluateFamilyEvent z e) := by
  simp [evaluateFamilyEventInBasis, reexpressFamilyEvent, evaluateFamilyEvent,
    generated_family_coordinate_covariance]

/-- Only expression append is a constructor. The fixed original packet z is
an index of the entire history and cannot change during this operation. -/
inductive FixedFamilyHistory (z : EdgePhases I) where
  | empty
  | append (previous : FixedFamilyHistory z) (expression : FamilyUse I)

def fixedFamilyEntries (z : EdgePhases I) : FixedFamilyHistory z → List (FamilyEvent I)
  | .empty => []
  | .append previous e => fixedFamilyEntries z previous ++ [evaluateFamilyEvent z e]

def fixedFamilyEntriesInBasis (z : EdgePhases I) (F : FamilyBasis I) :
    FixedFamilyHistory z → List (FamilyEvent I)
  | .empty => []
  | .append previous e => fixedFamilyEntriesInBasis z F previous ++
      [evaluateFamilyEventInBasis z F e]

theorem fixedFamilyHistory_coordinate_square (z : EdgePhases I) (F : FamilyBasis I)
    (history : FixedFamilyHistory z) :
    fixedFamilyEntriesInBasis z F history =
      (fixedFamilyEntries z history).map (reexpressFamilyEvent F) := by
  induction history with
  | empty => rfl
  | append previous e ih =>
    simp [fixedFamilyEntriesInBasis, fixedFamilyEntries, ih,
      evaluateFamilyEvent_coordinate_square]

theorem fixedFamilyHistory_append_prefix (z : EdgePhases I)
    (history : FixedFamilyHistory z) (e : FamilyUse I) :
    (fixedFamilyEntries z history).IsPrefix (fixedFamilyEntries z (.append history e)) :=
  ⟨[evaluateFamilyEvent z e], rfl⟩

theorem fixedFamilyHistory_every_outcome_actual (z : EdgePhases I)
    (history : FixedFamilyHistory z) (event : FamilyEvent I)
    (h : event ∈ fixedFamilyEntries z history) :
    event.outcome = evalFamilyUse z event.expression := by
  induction history with
  | empty => simp [fixedFamilyEntries] at h
  | append previous e ih =>
    simp only [fixedFamilyEntries, List.mem_append, List.mem_singleton] at h
    rcases h with hp | he
    · exact ih hp
    · subst event
      rfl

theorem fixedFamilyHistory_append_preserves_failure (z : EdgePhases I)
    (history : FixedFamilyHistory z) (old : FamilyEvent I)
    (hold : old ∈ fixedFamilyEntries z history) (failure : FamilyFailure)
    (hf : old.outcome = .error failure) (next : FamilyUse I) :
    old ∈ fixedFamilyEntries z (.append history next) ∧ old.outcome = .error failure :=
  ⟨List.mem_append_left _ hold, hf⟩

end AASCKleinGordon.StructuralSM.GenerationPacket
