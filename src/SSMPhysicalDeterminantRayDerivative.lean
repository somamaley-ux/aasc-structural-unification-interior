import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv

/-! Actual determinant ray derivative, derived from the finite determinant
polynomial's coefficient of X. This is preparatory analytic algebra for the
det(g)=1 tangent equation, not a received trace-tangent condition. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalConnection
open Polynomial

variable {N : Type*} [Fintype N] [DecidableEq N]

def determinantRayPolynomial (M : Matrix N N ℂ) : Polynomial ℂ :=
  Matrix.det (1 + (X : Polynomial ℂ) • M.map C)

theorem actual_determinant_ray_polynomial_eval (M : Matrix N N ℂ) (z : ℂ) :
    (determinantRayPolynomial M).eval z = (1 + z • M).det := by
  have hm : (1 + (X : Polynomial ℂ) • M.map C).map (Polynomial.evalRingHom z) =
      1 + z • M := by
    ext i j
    simp [Matrix.map_apply, Matrix.one_apply, Matrix.smul_apply]
    split_ifs <;> simp only [Polynomial.eval_one, Polynomial.eval_zero] <;> ring
  have h := (Polynomial.evalRingHom z).map_det (1 + (X : Polynomial ℂ) • M.map C)
  change (determinantRayPolynomial M).eval z =
    ((1 + (X : Polynomial ℂ) • M.map C).map (Polynomial.evalRingHom z)).det at h
  rw [hm] at h
  exact h

theorem actual_complex_determinant_identity_ray (M : Matrix N N ℂ) :
    HasDerivAt (fun z : ℂ => (1 + z • M).det) (Matrix.trace M) 0 := by
  have h := (determinantRayPolynomial M).hasDerivAt (0 : ℂ)
  have coefficient : (determinantRayPolynomial M).derivative.eval 0 = Matrix.trace M :=
    Matrix.derivative_det_one_add_X_smul M
  rw [coefficient] at h
  simpa only [actual_determinant_ray_polynomial_eval] using h

theorem actual_complex_determinant_unit_ray (u : (Matrix N N ℂ)ˣ)
    (H : Matrix N N ℂ) :
    HasDerivAt (fun z : ℂ => ((u : Matrix N N ℂ) + z • H).det)
      ((u : Matrix N N ℂ).det * Matrix.trace (((u⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) * H)) 0 := by
  have factor (z : ℂ) : (u : Matrix N N ℂ) + z • H =
      (u : Matrix N N ℂ) * (1 + z • (((u⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) * H)) := by
    simp [mul_add]
  have hfun : (fun z : ℂ => ((u : Matrix N N ℂ) + z • H).det) =
      (fun z : ℂ => (u : Matrix N N ℂ).det *
        (1 + z • (((u⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) * H)).det) := by
    funext z
    rw [factor, Matrix.det_mul]
  rw [hfun]
  exact (actual_complex_determinant_identity_ray _).const_mul _

theorem actual_real_determinant_unit_ray (u : (Matrix N N ℂ)ˣ)
    (H : Matrix N N ℂ) :
    HasDerivAt (fun t : ℝ => ((u : Matrix N N ℂ) + (t : ℂ) • H).det)
      ((u : Matrix N N ℂ).det * Matrix.trace (((u⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) * H)) 0 :=
  (actual_complex_determinant_unit_ray u H).comp_ofReal

end AASCKleinGordon.StructuralSM.PhysicalConnection
