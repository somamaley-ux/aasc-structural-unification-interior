import SSMMinimalScalarCorners
import Mathlib.LinearAlgebra.Complex.Module

/-! Complex corner scalarity follows from the constructed Hermitian corner
theorem by the real/imaginary decomposition inside the same star subalgebra. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

private theorem selfAdjoint_parts_corner (A : StarSubalgebra ℂ (Mat n))
    (p x : A) (hp : star p = p) (hpx : p*x=x) (hxp : x*p=x) :
    (p * (realPart x : A) = (realPart x : A) ∧
      (realPart x : A) * p = (realPart x : A)) ∧
    (p * (imaginaryPart x : A) = (imaginaryPart x : A) ∧
      (imaginaryPart x : A) * p = (imaginaryPart x : A)) := by
  have hl : p * star x = star x := by
    simpa only [star_mul, hp] using congrArg star hxp
  have hr : star x * p = star x := by
    simpa only [star_mul, hp] using congrArg star hpx
  constructor
  · constructor
    · simp only [realPart_apply_coe, mul_smul_comm, mul_add, hpx, hl]
    · simp only [realPart_apply_coe, smul_mul_assoc, add_mul, hxp, hr]
  · constructor
    · simp only [imaginaryPart_apply_coe, mul_smul_comm, mul_sub, hpx, hl]
    · simp only [imaginaryPart_apply_coe, smul_mul_assoc, sub_mul, hxp, hr]

theorem minimal_corner_scalar
    (A : StarSubalgebra ℂ (Mat n)) (p : A) (hp : IsProjection p.val)
    (hmin : ∀ q : A, q ≠ 0 → IsProjection q.val →
      p.val * q.val = q.val → q.val * p.val = q.val →
      projectionRank p.val ≤ projectionRank q.val)
    (x : A) (hpx : p.val * x.val = x.val) (hxp : x.val * p.val = x.val) :
    ∃ c : ℂ, x.val = c • p.val := by
  have hp' : star p = p := Subtype.ext hp.1
  have hparts := selfAdjoint_parts_corner A p x hp'
    (Subtype.ext hpx) (Subtype.ext hxp)
  have hreal : (realPart x : A).val.IsHermitian :=
    congrArg Subtype.val (realPart x).property
  have himag : (imaginaryPart x : A).val.IsHermitian :=
    congrArg Subtype.val (imaginaryPart x).property
  obtain ⟨r, hr⟩ := minimal_corner_hermitian_scalar A p hp hmin
    (realPart x : A) hreal (congrArg Subtype.val hparts.1.1)
    (congrArg Subtype.val hparts.1.2)
  obtain ⟨s, hs⟩ := minimal_corner_hermitian_scalar A p hp hmin
    (imaginaryPart x : A) himag (congrArg Subtype.val hparts.2.1)
    (congrArg Subtype.val hparts.2.2)
  have h := congrArg Subtype.val (realPart_add_I_smul_imaginaryPart x)
  change (realPart x : A).val + Complex.I • (imaginaryPart x : A).val = x.val at h
  rw [hr, hs, smul_smul, ← add_smul] at h
  exact ⟨(r : ℂ) + Complex.I * (s : ℂ), h.symm⟩

end AASCKleinGordon.StructuralSM.UnitaryImplementation
