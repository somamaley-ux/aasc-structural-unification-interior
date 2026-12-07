import SSMMinimalCornerLinks

/-! Nonzero corners between minimal projections are one-dimensional; linked
minimal projections form equivalence classes by derived partial isometries. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
universe u v
variable {n : Type u} [Fintype n] [DecidableEq n]

theorem minimal_corner_span_of_partial_isometry
    (A : StarSubalgebra ℂ (Mat n)) (p q : A)
    (hq : MinimalProjectionRank A q)
    (v : A) (hvleft : v.val*star v.val=p.val)
    (hvq : v.val*q.val=v.val)
    (y : A) (hpy : p.val*y.val=y.val) (hyq : y.val*q.val=y.val) :
    ∃ c : ℂ, y.val=c • v.val := by
  have hqstarv : q.val*star v.val=star v.val := by
    simpa only [star_mul, hq.2.1.1] using congrArg star hvq
  obtain ⟨c, hc⟩ := minimal_corner_scalar A q hq.2.1 hq.2.2 (star v*y)
    (by change q.val*(star v.val*y.val)=star v.val*y.val; rw [← mul_assoc, hqstarv])
    (by change (star v.val*y.val)*q.val=star v.val*y.val; rw [mul_assoc, hyq])
  change star v.val*y.val=c • q.val at hc
  refine ⟨c, ?_⟩
  calc
    y.val = p.val*y.val := hpy.symm
    _ = (v.val*star v.val)*y.val := by rw [hvleft]
    _ = v.val*(star v.val*y.val) := mul_assoc _ _ _
    _ = v.val*(c • q.val) := by rw [hc]
    _ = c • v.val := by rw [mul_smul_comm, hvq]

def MinimalCornerRelated (A : StarSubalgebra ℂ (Mat n)) (p q : A) : Prop :=
  ∃ x : A, x ≠ 0 ∧ p.val*x.val=x.val ∧ x.val*q.val=x.val

theorem minimalCornerRelated_refl (A : StarSubalgebra ℂ (Mat n))
    (p : A) (hp : MinimalProjectionRank A p) : MinimalCornerRelated A p p :=
  ⟨p, hp.1, hp.2.1.2, hp.2.1.2⟩

theorem minimalCornerRelated_symm (A : StarSubalgebra ℂ (Mat n))
    (p q : A) (hp : IsProjection p.val) (hq : IsProjection q.val)
    (h : MinimalCornerRelated A p q) : MinimalCornerRelated A q p := by
  obtain ⟨x, hx, hpx, hxq⟩ := h
  refine ⟨star x, ?_, ?_, ?_⟩
  · intro hz
    exact hx (star_injective (by simpa using hz))
  · simpa only [star_mul, hq.1] using congrArg star hxq
  · simpa only [star_mul, hp.1] using congrArg star hpx

theorem minimalCornerRelated_trans (A : StarSubalgebra ℂ (Mat n))
    (p q r : A) (hp : MinimalProjectionRank A p)
    (hq : MinimalProjectionRank A q) (hr : MinimalProjectionRank A r)
    (hpq : MinimalCornerRelated A p q) (hqr : MinimalCornerRelated A q r) :
    MinimalCornerRelated A p r := by
  obtain ⟨x, hx, hpx, hxq⟩ := hpq
  obtain ⟨y, hy, hqy, hyr⟩ := hqr
  obtain ⟨v, hvq, hvp, hpv, hvq'⟩ :=
    exists_minimal_corner_partial_isometry A p q hp hq x hx hpx hxq
  obtain ⟨w, hwr, hwq, hqw, hwr'⟩ :=
    exists_minimal_corner_partial_isometry A q r hq hr y hy hqy hyr
  have hprod : star (v.val*w.val)*(v.val*w.val)=r.val := by
    calc
      star (v.val*w.val)*(v.val*w.val) =
          star w.val*((star v.val*v.val)*w.val) := by
            rw [star_mul]; noncomm_ring
      _ = r.val := by rw [hvq, hqw, hwr]
  refine ⟨v*w, ?_, ?_, ?_⟩
  · intro hz
    have hzval : v.val*w.val=0 := congrArg Subtype.val hz
    rw [hzval, star_zero, zero_mul] at hprod
    exact hr.1 (Subtype.ext hprod.symm)
  · change p.val*(v.val*w.val)=v.val*w.val
    rw [← mul_assoc, hpv]
  · change (v.val*w.val)*r.val=v.val*w.val
    rw [mul_assoc, hwr']

theorem minimalCornerRelated_equivalence {ι : Type v}
    (A : StarSubalgebra ℂ (Mat n)) (P : ι → A)
    (hP : ∀ i, MinimalProjectionRank A (P i)) :
    Equivalence (fun i j => MinimalCornerRelated A (P i) (P j)) :=
  ⟨fun i => minimalCornerRelated_refl A (P i) (hP i),
    fun {i j} => minimalCornerRelated_symm A (P i) (P j) (hP i).2.1 (hP j).2.1,
    fun {i j k} => minimalCornerRelated_trans A (P i) (P j) (P k) (hP i) (hP j) (hP k)⟩

end AASCKleinGordon.StructuralSM.UnitaryImplementation
