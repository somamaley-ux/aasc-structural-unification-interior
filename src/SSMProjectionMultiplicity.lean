import SSMTracePreservingConstruction
import Mathlib.LinearAlgebra.Trace

/-! Derived original-representation multiplicity facts for CSP-S Lemma 7.5.
Trace of a projection is its actual range dimension. Minimal projection choice
is constructed by well-ordering ranks, without a supplied block decomposition. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

def projectionRank (p : Mat n) : ℕ := Module.finrank ℂ (LinearMap.range (Matrix.toLin' p))

def IsProjection (p : Mat n) : Prop := star p = p ∧ p * p = p

theorem trace_of_idempotent (p : Mat n) (hp : p * p = p) :
    Matrix.trace p = (projectionRank p : ℂ) := by
  have hlin : IsIdempotentElem (Matrix.toLin' p) := by
    change (Matrix.toLin' p).comp (Matrix.toLin' p) = Matrix.toLin' p
    rw [← Matrix.toLin'_mul, hp]
  have hproj := (LinearMap.isProj_range_iff_isIdempotentElem _).mpr hlin
  simpa only [projectionRank, Matrix.trace_toLin'_eq] using hproj.trace

theorem trace_preserving_equiv_preserves_projection_rank
    (A B : StarSubalgebra ℂ (Mat n)) (E : A ≃⋆ₐ[ℂ] B)
    (ht : ∀ x : A, Matrix.trace (E x).val = Matrix.trace x.val)
    (p : A) (hp : p * p = p) :
    projectionRank (E p).val = projectionRank p.val := by
  have image : (E p).val * (E p).val = (E p).val := by
    exact congrArg Subtype.val ((E.map_mul p p).symm.trans (congrArg E hp))
  have original : p.val * p.val = p.val := congrArg Subtype.val hp
  have h := ht p
  rw [trace_of_idempotent _ image, trace_of_idempotent _ original] at h
  exact_mod_cast h

variable [Nonempty n]

theorem exists_minimal_rank_projection (A : StarSubalgebra ℂ (Mat n)) :
    ∃ p : A, p ≠ 0 ∧ IsProjection p.val ∧
      ∀ q : A, q ≠ 0 → IsProjection q.val → projectionRank p.val ≤ projectionRank q.val := by
  classical
  let admissible : ℕ → Prop := fun k =>
    ∃ p : A, p ≠ 0 ∧ IsProjection p.val ∧ projectionRank p.val = k
  have occupied : ∃ k, admissible k := by
    refine ⟨projectionRank (1 : Mat n), 1, one_ne_zero, ?_, rfl⟩
    simp [IsProjection]
  obtain ⟨p, hp, hproj, hrank⟩ := Nat.find_spec occupied
  refine ⟨p, hp, hproj, ?_⟩
  intro q hq hqproj
  rw [hrank]
  exact Nat.find_min' occupied ⟨q, hq, hqproj, rfl⟩

end AASCKleinGordon.StructuralSM.UnitaryImplementation
