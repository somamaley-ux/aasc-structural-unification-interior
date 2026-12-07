import SSMPhysicalConnectionJetAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Actual C² functions produce symmetric frame jets. The inverse derivative
used in the connection graph is derived from actual differentiation, not
received as a curvature or Maurer--Cartan identity. No claim that every formal
jet is realizable is made. Smooth means ordinary real calculus. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalConnection

variable {D E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedRing R] [NormedAlgebra ℝ R] [HasSummableGeomSeries R]

def functionConnectionJet (A : D → E → R) (e : D → E) (p : E) :
    ConnectionJet D R where
  value j := A j p
  derivative i j := fderiv ℝ (A j) p (e i)

def functionFrameJet (g : E → R) (e : D → E) (p : E)
    (u : Rˣ) (_hg : g p = (u : R)) (smooth : ContDiffAt ℝ 2 g p) :
    FrameJet D R where
  frame := u
  first i := fderiv ℝ g p (e i)
  second i j := fderiv ℝ (fderiv ℝ g) p (e i) (e j)
  schwarz i j := smooth.isSymmSndFDerivAt (by simp) (e i) (e j)

theorem actual_inverse_function_derivative (g : E → R) (p : E)
    (u : Rˣ) (hg : g p = (u : R)) (dg : DifferentiableAt ℝ g p) (v : E) :
    fderiv ℝ (fun x => Ring.inverse (g x)) p v =
      -((u⁻¹ : Rˣ) : R) * fderiv ℝ g p v * ((u⁻¹ : Rˣ) : R) := by
  have hi : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R ((u⁻¹ : Rˣ) : R) ((u⁻¹ : Rˣ) : R)) (g p) := by
    rw [hg]
    exact hasFDerivAt_ringInverse u
  change (fderiv ℝ (Ring.inverse ∘ g) p) v = _
  rw [(hi.comp p dg.hasFDerivAt).fderiv]
  simp [ContinuousLinearMap.mulLeftRight_apply]

def transformedFunction (g : E → R) (A : D → E → R) (e : D → E)
    (j : D) (x : E) : R :=
  g x * A j x * Ring.inverse (g x) - fderiv ℝ g x (e j) * Ring.inverse (g x)

omit [HasSummableGeomSeries R] in
theorem actual_transformed_function_value (g : E → R) (A : D → E → R)
    (e : D → E) (p : E) (u : Rˣ) (hg : g p = (u : R))
    (smooth : ContDiffAt ℝ 2 g p) (j : D) :
    transformedFunction g A e j p =
      (transformConnection (functionFrameJet g e p u hg smooth)
        (functionConnectionJet A e p)).value j := by
  simp [transformedFunction, transformConnection, functionConnectionJet,
    functionFrameJet, hg]

end AASCKleinGordon.StructuralSM.PhysicalConnection
