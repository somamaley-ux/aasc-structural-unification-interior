import SSMPhysicalSMFunctionJets
import SSMPhysicalUnitaryFunctionTangents
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Physical curvature lies in the real skew/traceless matrix stratum because
the actual potential functions do. Derivative stratum equations are derived
from the function identities; no curvature-stratum conclusion is an input. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.PhysicalConnection

variable {N E : Type*} [Fintype N] [DecidableEq N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def matrixTraceRealCLM : Matrix N N ℂ →L[ℝ] ℂ :=
  (Matrix.traceLinearMap N ℝ ℂ).toContinuousLinearMap

omit [DecidableEq N] in
theorem actual_skew_potential_derivative (f : E → Matrix N N ℂ) (p v : E)
    (df : DifferentiableAt ℝ f p) (skew : ∀ x, star (f x) = -(f x)) :
    star (fderiv ℝ f p v) = -(fderiv ℝ f p v) := by
  have identities : (fun x => star (f x)) = (fun x => -(f x)) := funext skew
  have derivatives := congrArg (fun F : E → Matrix N N ℂ => fderiv ℝ F p v) identities
  change fderiv ℝ (fun x => star (f x)) p v = fderiv ℝ (-f) p v at derivatives
  rw [df.hasFDerivAt.star.fderiv, df.hasFDerivAt.neg.fderiv] at derivatives
  exact derivatives

omit [DecidableEq N] in
theorem actual_traceless_potential_derivative (f : E → Matrix N N ℂ) (p v : E)
    (df : DifferentiableAt ℝ f p) (traceless : ∀ x, Matrix.trace (f x) = 0) :
    Matrix.trace (fderiv ℝ f p v) = 0 := by
  have identities : (matrixTraceRealCLM ∘ f) = (fun _ : E => (0 : ℂ)) := funext traceless
  have derivatives := congrArg (fun F : E → ℂ => fderiv ℝ F p v) identities
  change fderiv ℝ (matrixTraceRealCLM ∘ f) p v =
    fderiv ℝ (fun _ : E => (0 : ℂ)) p v at derivatives
  rw [((matrixTraceRealCLM (N := N)).hasFDerivAt.comp p df.hasFDerivAt).fderiv,
    fderiv_const_apply] at derivatives
  exact derivatives

theorem actual_potential_function_curvature_stratum (A : Fin 4 → E → Matrix N N ℂ)
    (e : Fin 4 → E) (p : E) (dA : ∀ j, DifferentiableAt ℝ (A j) p)
    (skew : ∀ j x, star (A j x) = -(A j x))
    (traceless : ∀ j x, Matrix.trace (A j x) = 0) (i j : Fin 4) :
    let F := curvature (functionConnectionJet A e p) i j
    star F = -F ∧ Matrix.trace F = 0 := by
  have ds k l := actual_skew_potential_derivative (A l) p (e k) (dA l) (skew l)
  have dt k l := actual_traceless_potential_derivative (A l) p (e k) (dA l) (traceless l)
  constructor
  · simp only [curvature, functionConnectionJet, star_sub, star_add, star_mul, ds, skew,
      neg_mul, mul_neg, neg_neg]
    noncomm_ring
  · simp only [curvature, functionConnectionJet, Matrix.trace_sub, Matrix.trace_add, dt,
      sub_self, zero_add]
    exact sub_eq_zero.mpr (Matrix.trace_mul_comm _ _)

end AASCKleinGordon.StructuralSM.PhysicalConnection
