import SSMFullScalarCorner
import SSMMinimalSubprojection

/-! Construct orthogonal minimal projections by induction on the actual
representation rank. The decomposition is an output, not an input. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
open scoped ComplexOrder
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

def MinimalProjectionRank (A : StarSubalgebra ℂ (Mat n)) (p : A) : Prop :=
  p ≠ 0 ∧ IsProjection p.val ∧
    ∀ q : A, q ≠ 0 → IsProjection q.val →
      p.val*q.val=q.val → q.val*p.val=q.val →
      projectionRank p.val ≤ projectionRank q.val

theorem projectionRank_pos (p : Mat n) (hp : IsProjection p) (hne : p ≠ 0) :
    0 < projectionRank p := by
  by_contra h
  have hz : projectionRank p = 0 := by omega
  have ht : Matrix.trace p = 0 := by
    rw [trace_of_idempotent p hp.2, hz, Nat.cast_zero]
  have hpositive : p.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self p
    simpa only [← Matrix.star_eq_conjTranspose, hp.1, hp.2] using h
  exact hne (hpositive.trace_eq_zero_iff.mp ht)

theorem subprojection_complement (e p : Mat n)
    (he : IsProjection e) (hp : IsProjection p)
    (hep : e*p=p) (hpe : p*e=p) :
    IsProjection (e-p) ∧ projectionRank (e-p) + projectionRank p = projectionRank e := by
  have hr : IsProjection (e-p) := by
    constructor
    · simp only [star_sub, he.1, hp.1]
    · calc
        (e-p)*(e-p) = e*e-e*p-p*e+p*p := by noncomm_ring
        _ = e-p := by rw [he.2, hp.2, hep, hpe]; abel
  refine ⟨hr, ?_⟩
  have ht : Matrix.trace (e-p) + Matrix.trace p = Matrix.trace e := by
    simp [Matrix.trace_sub]
  rw [trace_of_idempotent (e-p) hr.2, trace_of_idempotent p hp.2,
    trace_of_idempotent e he.2] at ht
  exact_mod_cast ht

theorem exists_orthogonal_minimal_decomposition
    (A : StarSubalgebra ℂ (Mat n)) (e : A) (he : IsProjection e.val) :
    ∃ l : List A, l.sum = e ∧
      l.Pairwise (fun p q => p.val*q.val=0) ∧
      ∀ p ∈ l, MinimalProjectionRank A p ∧
        e.val*p.val=p.val ∧ p.val*e.val=p.val := by
  classical
  suffices ∀ k : ℕ, ∀ e : A, projectionRank e.val = k → IsProjection e.val →
      ∃ l : List A, l.sum = e ∧
        l.Pairwise (fun p q => p.val*q.val=0) ∧
        ∀ p ∈ l, MinimalProjectionRank A p ∧
          e.val*p.val=p.val ∧ p.val*e.val=p.val by
    exact this (projectionRank e.val) e rfl he
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro e hk he
    by_cases hz : e = 0
    · subst e
      exact ⟨[], rfl, by simp, by simp⟩
    obtain ⟨p, hpne, hp, hep, hpe, hmin⟩ :=
      exists_minimal_nonzero_subprojection A e he hz
    let r : A := e-p
    obtain ⟨hr, hrank⟩ := subprojection_complement e.val p.val he hp hep hpe
    have hpval : p.val ≠ 0 := by
      intro hh
      exact hpne (Subtype.ext hh)
    have hlt : projectionRank r.val < k := by
      have hpos := projectionRank_pos p.val hp hpval
      change projectionRank (e.val-p.val) < k
      omega
    obtain ⟨l, hsum, hpair, hprops⟩ := ih (projectionRank r.val) hlt r rfl hr
    have hpr : p.val*r.val=0 := by
      change p.val*(e.val-p.val)=0
      rw [mul_sub, hpe, hp.2, sub_self]
    have her : e.val*r.val=r.val := by
      change e.val*(e.val-p.val)=e.val-p.val
      rw [mul_sub, he.2, hep]
    have hre : r.val*e.val=r.val := by
      change (e.val-p.val)*e.val=e.val-p.val
      rw [sub_mul, he.2, hpe]
    refine ⟨p::l, ?_, ?_, ?_⟩
    · simp only [List.sum_cons, hsum]
      dsimp only [r]
      abel
    · apply List.pairwise_cons.mpr
      refine ⟨?_, hpair⟩
      intro q hq
      have hrq := (hprops q hq).2.1
      calc
        p.val*q.val = p.val*(r.val*q.val) := by rw [hrq]
        _ = (p.val*r.val)*q.val := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hpr, zero_mul]
    · intro q hq
      rcases List.mem_cons.mp hq with hq | hq
      · subst q
        exact ⟨⟨hpne, hp, hmin⟩, hep, hpe⟩
      · obtain ⟨hqm, hrq, hqr⟩ := hprops q hq
        refine ⟨hqm, ?_, ?_⟩
        · calc
            e.val*q.val = e.val*(r.val*q.val) := by rw [hrq]
            _ = (e.val*r.val)*q.val := (mul_assoc _ _ _).symm
            _ = q.val := by rw [her, hrq]
        · calc
            q.val*e.val = (q.val*r.val)*e.val := by rw [hqr]
            _ = q.val*(r.val*e.val) := mul_assoc _ _ _
            _ = q.val := by rw [hre, hqr]

end AASCKleinGordon.StructuralSM.UnitaryImplementation
