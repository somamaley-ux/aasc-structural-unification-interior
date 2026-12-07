import SSMPhysicalDeterminantRayDerivative
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The full determinant differential is derived from finite entry products
and the proved determinant ray derivative. Determinant-one function tangency
is then an output of differentiating the actual group equation. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.PhysicalConnection

variable {N : Type*} [Fintype N] [DecidableEq N]

def matrixEntryRealCLM (i j : N) : Matrix N N ℂ →L[ℝ] ℂ :=
  ({ toFun := fun M => M i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Matrix N N ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap

theorem actual_matrix_determinant_differentiable (M : Matrix N N ℂ) :
    DifferentiableAt ℝ (Matrix.det : Matrix N N ℂ → ℂ) M := by
  have entries (i j : N) : DifferentiableAt ℝ (fun A : Matrix N N ℂ => A i j) M :=
    (matrixEntryRealCLM i j).differentiableAt
  change DifferentiableAt ℝ (fun A : Matrix N N ℂ => A.det) M
  simp only [Matrix.det_apply']
  fun_prop

theorem actual_matrix_determinant_differential (u : (Matrix N N ℂ)ˣ)
    (H : Matrix N N ℂ) :
    fderiv ℝ (Matrix.det : Matrix N N ℂ → ℂ) (u : Matrix N N ℂ) H =
      (u : Matrix N N ℂ).det *
        Matrix.trace (((u⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) * H) := by
  have ray : HasDerivAt (fun t : ℝ => (u : Matrix N N ℂ) + t • H) H 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add (u : Matrix N N ℂ)
  have byChain := (actual_matrix_determinant_differentiable (u : Matrix N N ℂ)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) ray (by simp)
  have byRay := actual_real_determinant_unit_ray u H
  have same : (fun t : ℝ => ((u : Matrix N N ℂ) + t • H).det) =
      (fun t : ℝ => ((u : Matrix N N ℂ) + (t : ℂ) • H).det) := by
    funext t
    congr 1
  change HasDerivAt (fun t : ℝ => ((u : Matrix N N ℂ) + t • H).det)
    (fderiv ℝ (Matrix.det : Matrix N N ℂ → ℂ) (u : Matrix N N ℂ) H) 0 at byChain
  rw [same] at byChain
  exact byChain.unique byRay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_determinant_one_function_trace_tangent (g : E → Matrix N N ℂ)
    (p : E) (u : (Matrix N N ℂ)ˣ) (hu : g p = u)
    (dg : DifferentiableAt ℝ g p) (detOne : ∀ x, (g x).det = 1) (v : E) :
    Matrix.trace (((u⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) * fderiv ℝ g p v) = 0 := by
  have hfun : (fun x => (g x).det) = (fun _ : E => (1 : ℂ)) := funext detOne
  have zero := congrArg (fun f : E → ℂ => fderiv ℝ f p v) hfun
  change fderiv ℝ (Matrix.det ∘ g) p v =
    fderiv ℝ (fun _ : E => (1 : ℂ)) p v at zero
  rw [((actual_matrix_determinant_differentiable (g p)).hasFDerivAt.comp p dg.hasFDerivAt).fderiv,
    fderiv_const_apply] at zero
  change fderiv ℝ (Matrix.det : Matrix N N ℂ → ℂ) (g p) (fderiv ℝ g p v) = 0 at zero
  rw [hu, actual_matrix_determinant_differential] at zero
  have one : (u : Matrix N N ℂ).det = 1 := hu ▸ detOne p
  simpa only [one, one_mul] using zero

end AASCKleinGordon.StructuralSM.PhysicalConnection
