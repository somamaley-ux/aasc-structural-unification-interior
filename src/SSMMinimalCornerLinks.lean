import SSMProjectionDecomposition

/-! A nonzero corner between constructed minimal projections gives a
partial isometry by normalization, and its scalar square is derived from
minimal-corner scalarity and matrix positivity. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
open scoped ComplexOrder
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

theorem positive_scalar_of_gram_projection
    (x q : Mat n) (hq : IsProjection q) (hqne : q ≠ 0) (hxne : x ≠ 0)
    (r : ℝ) (hr : star x*x=(r : ℂ) • q) : 0 < r := by
  have ht := (Matrix.posSemidef_conjTranspose_mul_self x).trace_nonneg
  rw [← Matrix.star_eq_conjTranspose, hr, Matrix.trace_smul,
    trace_of_idempotent q hq.2] at ht
  have hreal : 0 ≤ r * (projectionRank q : ℝ) := by
    have h := (RCLike.nonneg_iff.mp ht).1
    simpa using h
  have hqpos := projectionRank_pos q hq hqne
  have hnonneg : 0 ≤ r := by
    have hqreal : (0 : ℝ) < projectionRank q := by exact_mod_cast hqpos
    nlinarith
  have hrne : r ≠ 0 := by
    intro hz
    have htrace : Matrix.trace (star x*x) = 0 := by rw [hr, hz]; simp
    exact hxne (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htrace)
  exact lt_of_le_of_ne hnonneg (Ne.symm hrne)

theorem minimal_corner_link_squares
    (A : StarSubalgebra ℂ (Mat n)) (p q : A)
    (hp : MinimalProjectionRank A p) (hq : MinimalProjectionRank A q)
    (x : A) (hxne : x ≠ 0)
    (hpx : p.val*x.val=x.val) (hxq : x.val*q.val=x.val) :
    ∃ r : ℝ, 0 < r ∧
      star x.val*x.val=(r : ℂ) • q.val ∧
      x.val*star x.val=(r : ℂ) • p.val := by
  have hstarxp : star x.val*p.val=star x.val := by
    simpa only [star_mul, hp.2.1.1] using congrArg star hpx
  have hqstarx : q.val*star x.val=star x.val := by
    simpa only [star_mul, hq.2.1.1] using congrArg star hxq
  have hxx : (star x.val*x.val).IsHermitian := by
    change star (star x.val*x.val)=star x.val*x.val
    simp only [star_mul, star_star]
  have hxxt : (x.val*star x.val).IsHermitian := by
    change star (x.val*star x.val)=x.val*star x.val
    simp only [star_mul, star_star]
  obtain ⟨r, hr⟩ := minimal_corner_hermitian_scalar A q hq.2.1 hq.2.2
    (star x*x) hxx
    (by change q.val*(star x.val*x.val)=star x.val*x.val; rw [← mul_assoc, hqstarx])
    (by change (star x.val*x.val)*q.val=star x.val*x.val; rw [mul_assoc, hxq])
  obtain ⟨s, hs⟩ := minimal_corner_hermitian_scalar A p hp.2.1 hp.2.2
    (x*star x) hxxt
    (by change p.val*(x.val*star x.val)=x.val*star x.val; rw [← mul_assoc, hpx])
    (by change (x.val*star x.val)*p.val=x.val*star x.val; rw [mul_assoc, hstarxp])
  change star x.val*x.val=(r : ℂ) • q.val at hr
  change x.val*star x.val=(s : ℂ) • p.val at hs
  have hxval : x.val ≠ 0 := fun h => hxne (Subtype.ext h)
  have hqval : q.val ≠ 0 := fun h => hq.1 (Subtype.ext h)
  have hrpos := positive_scalar_of_gram_projection x.val q.val hq.2.1 hqval hxval r hr
  have hrs : (r : ℂ) • x.val = (s : ℂ) • x.val := by
    calc
      (r : ℂ) • x.val = x.val*((r : ℂ) • q.val) := by
        rw [mul_smul_comm, hxq]
      _ = x.val*(star x.val*x.val) := by rw [hr]
      _ = (x.val*star x.val)*x.val := (mul_assoc _ _ _).symm
      _ = (s : ℂ) • x.val := by rw [hs, smul_mul_assoc, hpx]
  have hcoeff : (r : ℂ) = (s : ℂ) := by
    have hz : ((r : ℂ)-(s : ℂ)) • x.val=0 := by rw [sub_smul, hrs, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hxval)
  have heq : r=s := by exact_mod_cast hcoeff
  exact ⟨r, hrpos, hr, by simpa only [← heq] using hs⟩

theorem exists_minimal_corner_partial_isometry
    (A : StarSubalgebra ℂ (Mat n)) (p q : A)
    (hp : MinimalProjectionRank A p) (hq : MinimalProjectionRank A q)
    (x : A) (hxne : x ≠ 0)
    (hpx : p.val*x.val=x.val) (hxq : x.val*q.val=x.val) :
    ∃ v : A, star v.val*v.val=q.val ∧ v.val*star v.val=p.val ∧
      p.val*v.val=v.val ∧ v.val*q.val=v.val := by
  obtain ⟨r, hrpos, hr, hs⟩ := minimal_corner_link_squares A p q hp hq x hxne hpx hxq
  let t : ℝ := (Real.sqrt r)⁻¹
  have hnorm : t*(t*r)=1 := by
    have hroot : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hrpos)
    have hsq := Real.sq_sqrt hrpos.le
    dsimp only [t]
    field_simp
    nlinarith
  let v : A := t • x
  have hr' : star x.val*x.val = r • q.val := by
    simpa only [RCLike.real_smul_eq_coe_smul] using hr
  have hs' : x.val*star x.val = r • p.val := by
    simpa only [RCLike.real_smul_eq_coe_smul] using hs
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · change star (t • x.val)*(t • x.val)=q.val
    rw [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
      hr', smul_smul, smul_smul, mul_assoc, hnorm, one_smul]
  · change (t • x.val)*star (t • x.val)=p.val
    rw [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
      hs', smul_smul, smul_smul, mul_assoc, hnorm, one_smul]
  · change p.val*(t • x.val)=t • x.val
    rw [mul_smul_comm, hpx]
  · change (t • x.val)*q.val=t • x.val
    rw [smul_mul_assoc, hxq]

end AASCKleinGordon.StructuralSM.UnitaryImplementation
