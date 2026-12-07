import SSMPhysicalConnectionActualDerivative
import SSMPhysicalSMConnectionGraph
import SSMPhysicalNonabelianCurvatureWitness
import Mathlib.Analysis.Matrix.Normed

/-! Actual physical SM-valued local functions yield the matrix jets used by
the connection graph. C², not analyticity, is required. Explicit constant su(2)
and su(3) potentials realize the nonzero-curvature jets by actual functions. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.ActualGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def colorFunction (g : E → SMGroup) (x : E) : ColorMatrix := colorUnit (g x)
def weakFunction (g : E → SMGroup) (x : E) : WeakMatrix := weakUnit (g x)
def abelianFunction (g : E → SMGroup) (x : E) : ℂ := abelianUnit (g x)

structure SMGaugeFunctionAt (p : E) where
  value : E → SMGroup
  colorSmooth : ContDiffAt ℝ 2 (colorFunction value) p
  weakSmooth : ContDiffAt ℝ 2 (weakFunction value) p
  abelianSmooth : ContDiffAt ℝ 2 (abelianFunction value) p

def realizedSMFrameJet (e : Fin 4 → E) (p : E) (g : SMGaugeFunctionAt p) : SMFrameJet where
  value := g.value p
  colorFirst i := fderiv ℝ (colorFunction g.value) p (e i)
  colorSecond i j := fderiv ℝ (fderiv ℝ (colorFunction g.value)) p (e i) (e j)
  colorSchwarz i j := g.colorSmooth.isSymmSndFDerivAt (by simp) (e i) (e j)
  weakFirst i := fderiv ℝ (weakFunction g.value) p (e i)
  weakSecond i j := fderiv ℝ (fderiv ℝ (weakFunction g.value)) p (e i) (e j)
  weakSchwarz i j := g.weakSmooth.isSymmSndFDerivAt (by simp) (e i) (e j)
  abelianFirst i := fderiv ℝ (abelianFunction g.value) p (e i)
  abelianSecond i j := fderiv ℝ (fderiv ℝ (abelianFunction g.value)) p (e i) (e j)
  abelianSchwarz i j := g.abelianSmooth.isSymmSndFDerivAt (by simp) (e i) (e j)

def constantSMGaugeFunction (p : E) (g : SMGroup) : SMGaugeFunctionAt p where
  value _ := g
  colorSmooth := contDiffAt_const
  weakSmooth := contDiffAt_const
  abelianSmooth := contDiffAt_const

theorem actual_color_function_curvature (e : Fin 4 → E) (p : E)
    (g : SMGaugeFunctionAt p) (A : Fin 4 → E → ColorMatrix)
    (dA : ∀ j, DifferentiableAt ℝ (A j) p) (i j : Fin 4) :
    curvature (functionConnectionJet (transformedFunction (colorFunction g.value) A e) e p) i j =
      (colorUnit (g.value p) : ColorMatrix) * curvature (functionConnectionJet A e p) i j *
        ((colorUnit (g.value p))⁻¹ : ColorMatrixˣ) :=
  actual_function_curvature_covariance _ _ e p _ rfl g.colorSmooth dA i j

theorem actual_weak_function_curvature (e : Fin 4 → E) (p : E)
    (g : SMGaugeFunctionAt p) (A : Fin 4 → E → WeakMatrix)
    (dA : ∀ j, DifferentiableAt ℝ (A j) p) (i j : Fin 4) :
    curvature (functionConnectionJet (transformedFunction (weakFunction g.value) A e) e p) i j =
      (weakUnit (g.value p) : WeakMatrix) * curvature (functionConnectionJet A e p) i j *
        ((weakUnit (g.value p))⁻¹ : WeakMatrixˣ) :=
  actual_function_curvature_covariance _ _ e p _ rfl g.weakSmooth dA i j

def actualConstantWeakPotential (i : Fin 4) (_p : E) : WeakMatrix :=
  (constantNonabelianJet weakX weakY).value i
def actualConstantColorPotential (i : Fin 4) (_p : E) : ColorMatrix :=
  (constantNonabelianJet colorX colorY).value i

theorem actual_constant_weak_jet (e : Fin 4 → E) (p : E) :
    functionConnectionJet actualConstantWeakPotential e p = constantNonabelianJet weakX weakY := by
  change ConnectionJet.mk _ _ = ConnectionJet.mk _ _
  congr 1
  funext i j
  change fderiv ℝ (fun _ : E => (constantNonabelianJet weakX weakY).value j) p (e i) = 0
  simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply]

theorem actual_constant_color_jet (e : Fin 4 → E) (p : E) :
    functionConnectionJet actualConstantColorPotential e p = constantNonabelianJet colorX colorY := by
  change ConnectionJet.mk _ _ = ConnectionJet.mk _ _
  congr 1
  funext i j
  change fderiv ℝ (fun _ : E => (constantNonabelianJet colorX colorY).value j) p (e i) = 0
  simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply]

theorem actual_nonzero_weak_function_curvature (e : Fin 4 → E) (p : E) :
    curvature (functionConnectionJet actualConstantWeakPotential e p) 0 1 ≠ 0 := by
  rw [actual_constant_weak_jet]
  exact weak_nonzero_curvature

theorem actual_nonzero_color_function_curvature (e : Fin 4 → E) (p : E) :
    curvature (functionConnectionJet actualConstantColorPotential e p) 0 1 ≠ 0 := by
  rw [actual_constant_color_jet]
  exact color_nonzero_curvature

end AASCKleinGordon.StructuralSM.PhysicalConnection
