import SSMProjectionMultiplicity

/-! The minimal-rank projection and its image are derived from the given
trace-preserving star isomorphism. No block decomposition is an input. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

theorem star_equiv_maps_projection (A B : StarSubalgebra ℂ (Mat n))
    (E : A ≃⋆ₐ[ℂ] B) (p : A) (hp : IsProjection p.val) : IsProjection (E p).val := by
  have hs : star p = p := Subtype.ext hp.1
  have hm : p * p = p := Subtype.ext hp.2
  exact ⟨congrArg Subtype.val ((map_star E p).symm.trans (congrArg E hs)),
    congrArg Subtype.val ((E.map_mul p p).symm.trans (congrArg E hm))⟩

theorem trace_preserving_inverse (A B : StarSubalgebra ℂ (Mat n))
    (E : A ≃⋆ₐ[ℂ] B) (ht : ∀ x : A, Matrix.trace (E x).val = Matrix.trace x.val)
    (y : B) : Matrix.trace (E.symm y).val = Matrix.trace y.val := by
  simpa only [E.apply_symm_apply] using (ht (E.symm y)).symm

theorem minimal_rank_projection_transport (A B : StarSubalgebra ℂ (Mat n))
    (E : A ≃⋆ₐ[ℂ] B) (ht : ∀ x : A, Matrix.trace (E x).val = Matrix.trace x.val)
    (p : A) (hp : IsProjection p.val)
    (minimal : ∀ q : A, q ≠ 0 → IsProjection q.val → projectionRank p.val ≤ projectionRank q.val) :
    ∀ r : B, r ≠ 0 → IsProjection r.val → projectionRank (E p).val ≤ projectionRank r.val := by
  intro r hr hrproj
  let q : A := E.symm r
  have hqproj : IsProjection q.val := star_equiv_maps_projection B A E.symm r hrproj
  have hq : q ≠ 0 := by
    intro hz
    apply hr
    have h := congrArg E hz
    simpa only [q, E.apply_symm_apply, map_zero] using h
  have hqmul : q * q = q := Subtype.ext hqproj.2
  have hpmul : p * p = p := Subtype.ext hp.2
  have rankq := trace_preserving_equiv_preserves_projection_rank A B E ht q hqmul
  change projectionRank (E (E.symm r)).val = projectionRank q.val at rankq
  rw [E.apply_symm_apply] at rankq
  calc
    projectionRank (E p).val = projectionRank p.val :=
      trace_preserving_equiv_preserves_projection_rank A B E ht p hpmul
    _ ≤ projectionRank q.val := minimal q hq hqproj
    _ = projectionRank r.val := rankq.symm

variable [Nonempty n]

theorem exists_corresponding_minimal_rank_projections
    (A B : StarSubalgebra ℂ (Mat n)) (E : A ≃⋆ₐ[ℂ] B)
    (ht : ∀ x : A, Matrix.trace (E x).val = Matrix.trace x.val) :
    ∃ p : A, p ≠ 0 ∧ IsProjection p.val ∧
      (∀ q : A, q ≠ 0 → IsProjection q.val → projectionRank p.val ≤ projectionRank q.val) ∧
      E p ≠ 0 ∧ IsProjection (E p).val ∧ projectionRank (E p).val = projectionRank p.val ∧
      ∀ r : B, r ≠ 0 → IsProjection r.val → projectionRank (E p).val ≤ projectionRank r.val := by
  obtain ⟨p, hp, hproj, hmin⟩ := exists_minimal_rank_projection A
  have image_ne : E p ≠ 0 := by
    intro hz
    apply hp
    apply E.injective
    simpa only [map_zero] using hz
  exact ⟨p, hp, hproj, hmin, image_ne, star_equiv_maps_projection A B E p hproj,
    trace_preserving_equiv_preserves_projection_rank A B E ht p (Subtype.ext hproj.2),
    minimal_rank_projection_transport A B E ht p hproj hmin⟩

end AASCKleinGordon.StructuralSM.UnitaryImplementation
