import SSMPhysicalConnectionFunctionJets
import Mathlib.Analysis.Calculus.FDeriv.Star

/-! Unitary-function tangent equations are consequences of differentiating
the actual pointwise group equations. They are not desired covariance fields. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalConnection

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [StarModule ℝ R] [ContinuousStar R]

theorem actual_unitary_left_tangent (g : E → R) (p : E)
    (unitary : ∀ x, star (g x) * g x = 1) (dg : DifferentiableAt ℝ g p) (v : E) :
    star (fderiv ℝ g p v) * g p + star (g p) * fderiv ℝ g p v = 0 := by
  have hfun : (fun x => star (g x)) * g = (fun _ : E => (1 : R)) := funext unitary
  have zero := congrArg (fun f : E → R => fderiv ℝ f p v) hfun
  change fderiv ℝ ((fun x => star (g x)) * g) p v =
    fderiv ℝ (fun _ : E => (1 : R)) p v at zero
  rw [(dg.hasFDerivAt.star.mul' dg.hasFDerivAt).fderiv, fderiv_const_apply] at zero
  simpa [add_comm] using zero

theorem actual_unitary_right_tangent (g : E → R) (p : E)
    (unitary : ∀ x, g x * star (g x) = 1) (dg : DifferentiableAt ℝ g p) (v : E) :
    fderiv ℝ g p v * star (g p) + g p * star (fderiv ℝ g p v) = 0 := by
  have hfun : g * (fun x => star (g x)) = (fun _ : E => (1 : R)) := funext unitary
  have zero := congrArg (fun f : E → R => fderiv ℝ f p v) hfun
  change fderiv ℝ (g * (fun x => star (g x))) p v =
    fderiv ℝ (fun _ : E => (1 : R)) p v at zero
  rw [(dg.hasFDerivAt.mul' dg.hasFDerivAt.star).fderiv, fderiv_const_apply] at zero
  simpa [add_comm] using zero

end AASCKleinGordon.StructuralSM.PhysicalConnection
