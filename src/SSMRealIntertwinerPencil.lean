import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Descent of a nonsingular complex matrix pencil to a real parameter.
The determinant polynomial is constructed; its real nonvanishing point is
derived from its nonvanishing complex evaluation. No real implementer is input. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RealImplementation
open Matrix Polynomial
universe u v
variable {n : Type u} [Fintype n] [DecidableEq n]

theorem exists_real_nonsingular_pencil (A B : Matrix n n ℝ)
    (nonzero : (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).det ≠ 0) :
    ∃ t : ℝ, (A + t • B).det ≠ 0 := by
  classical
  let P : ℝ[X] := (A.map (Polynomial.C : ℝ → ℝ[X]) +
    (Polynomial.X : ℝ[X]) • B.map Polynomial.C).det
  have evaluate (t : ℝ) : P.eval t = (A + t • B).det := by
    change (Polynomial.evalRingHom t) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have complex_evaluate :
      Polynomial.eval₂ (Complex.ofRealHom) Complex.I P =
        (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).det := by
    change (Polynomial.eval₂RingHom Complex.ofRealHom Complex.I) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  by_contra absent
  push_neg at absent
  have zero : P = 0 := Polynomial.zero_of_eval_zero P fun t => by
    rw [evaluate, absent t]
  apply nonzero
  rw [← complex_evaluate, zero, Polynomial.eval₂_zero]

omit [DecidableEq n] in
theorem realPart_mul_real (U : Matrix n n ℂ) (A : Matrix n n ℝ) :
    (U * A.map Complex.ofReal).map Complex.re = U.map Complex.re * A := by
  ext i j
  simp [Matrix.mul_apply, Complex.re_sum, Complex.mul_re]

omit [DecidableEq n] in
theorem realPart_real_mul (A : Matrix n n ℝ) (U : Matrix n n ℂ) :
    (A.map Complex.ofReal * U).map Complex.re = A * U.map Complex.re := by
  ext i j
  simp [Matrix.mul_apply, Complex.re_sum, Complex.mul_re]

omit [DecidableEq n] in
theorem imagPart_mul_real (U : Matrix n n ℂ) (A : Matrix n n ℝ) :
    (U * A.map Complex.ofReal).map Complex.im = U.map Complex.im * A := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im]

omit [DecidableEq n] in
theorem imagPart_real_mul (A : Matrix n n ℝ) (U : Matrix n n ℂ) :
    (A.map Complex.ofReal * U).map Complex.im = A * U.map Complex.im := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im]

/-- All real intertwining equations descend simultaneously, with no restriction
on the cardinality of the indexing family. -/
theorem complex_intertwiner_has_real_nonsingular_intertwiner
    {ι : Type v} (A B : ι → Matrix n n ℝ) (U : Matrix n n ℂ)
    (invertible : U.det ≠ 0)
    (intertwines : ∀ i, U * (A i).map Complex.ofReal = (B i).map Complex.ofReal * U) :
    ∃ M : Matrix n n ℝ, M.det ≠ 0 ∧ ∀ i, M * A i = B i * M := by
  have reconstruct :
      (U.map Complex.re).map Complex.ofReal +
        Complex.I • (U.map Complex.im).map Complex.ofReal = U := by
    ext i j
    apply Complex.ext <;> simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  obtain ⟨t, ht⟩ := exists_real_nonsingular_pencil (U.map Complex.re) (U.map Complex.im)
    (by simpa only [reconstruct] using invertible)
  refine ⟨U.map Complex.re + t • U.map Complex.im, ht, ?_⟩
  intro i
  have realEq := congrArg (fun X : Matrix n n ℂ => X.map Complex.re) (intertwines i)
  have imagEq := congrArg (fun X : Matrix n n ℂ => X.map Complex.im) (intertwines i)
  dsimp only at realEq imagEq
  rw [realPart_mul_real, realPart_real_mul] at realEq
  rw [imagPart_mul_real, imagPart_real_mul] at imagEq
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, realEq, imagEq]

end AASCKleinGordon.StructuralSM.RealImplementation
