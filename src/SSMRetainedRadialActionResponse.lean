import SSMRetainedRadialMetricDensity

/-! The quadratic local action is obtained by integrating the extracted
quadratic density, with compact metric variation as in the accepted scalar
action. Equality with that actual action is proved pointwise under the
integral; no interchange of an unbounded integral and an amplitude derivative
is assumed. The ordinary metric derivative and unique tensor source then
follow from the already proved actual action theorem at this same metric. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource
open AASCSemanticExhaustion TopologicalSpace MeasureTheory
open LocalLaw.Higgs

def radialRealCoordinate (v τ : ℝ) (u : CoordinatePoint → ℝ) : CoordinatePoint → ℝ :=
  fun p => v/Real.sqrt 2 + (τ/Real.sqrt 2)*u p

theorem radial_real_coordinate_is_actual_doublet (v τ : ℝ) (u : CoordinatePoint → ℝ)
    (p : CoordinatePoint) :
    radialRealCoordinate v τ u p = (radial v τ (u p)).2.re := by
  simp only [radialRealCoordinate,radial,background,Complex.ofReal_re]
  ring

theorem actual_radial_gradient_jet (v τ : ℝ) (u : CoordinatePoint → ℝ)
    (hu : Differentiable ℝ u) (p : CoordinatePoint) (i : Fin 4) :
    scalarPartial (radialRealCoordinate v τ u) p i =
      (radialDoubletJet τ (nativeScalarClockGradient u p) i).2.re := by
  unfold radialRealCoordinate
  have constant : scalarPartial (fun _ : CoordinatePoint => v/Real.sqrt 2) p i = 0 := by
    unfold scalarPartial
    rw [(hasFDerivAt_const (v/Real.sqrt 2) p).fderiv]
    rfl
  rw [scalarPartial_add (fun _ : CoordinatePoint => v/Real.sqrt 2)
      (fun p => (τ/Real.sqrt 2)*u p) (differentiable_const _) (hu.const_mul _) p i,
    constant,scalarPartial_const_mul _ u hu p i]
  simp only [zero_add,
    radialDoubletJet,background,Complex.ofReal_re,nativeScalarClockGradient]
  ring

variable {Ω : Opens CoordinatePoint}

def radialQuadraticRelativeAction (g : MetricField) (u : CoordinatePoint → ℝ)
    (lam v : ℝ) (h : MetricSourceProbe Ω) : ℝ :=
  ∫ p, radialQuadraticCoefficient (fun i j => g p i j + tensorEncode (h p) i j)
      lam v (nativeScalarClockGradient u p) (u p) -
    radialQuadraticCoefficient (g p) lam v (nativeScalarClockGradient u p) (u p)

theorem actual_radial_quadratic_action_is_scalar (g : MetricField)
    (u : CoordinatePoint → ℝ) (lam v : ℝ) (h : MetricSourceProbe Ω) :
    radialQuadraticRelativeAction g u lam v h =
      nativeScalarClockRelativeAction g u (2*lam*v^2) h := by
  simp only [radialQuadraticRelativeAction,actual_radial_quadratic_coefficient,
    nativeScalarClockRelativeAction,nativeActualClockMetricAction]

theorem actual_radial_quadratic_metric_response (g : MetricField)
    (hs : MetricFieldSymmetric g) (u : CoordinatePoint → ℝ) (lam v : ℝ)
    (hg : Continuous g) (hu : ContDiff ℝ 2 u) (hn : ∀ p∈Ω,(g p).det ≠ 0)
    (h : MetricSourceProbe Ω) :
    HasDerivAt (fun t : ℝ => radialQuadraticRelativeAction g u lam v (t • h))
      (nativeScalarClockMetricLF g u (2*lam*v^2) hg hu hn h) 0 := by
  simp_rw [actual_radial_quadratic_action_is_scalar]
  exact native_scalar_clock_action_derivative_constructed g hs u (2*lam*v^2) hg hu hn h

theorem actual_radial_quadratic_source_unique (g : MetricField)
    (hs : MetricFieldSymmetric g) (u : CoordinatePoint → ℝ) (lam v : ℝ)
    (hg : Continuous g) (hu : ContDiff ℝ 2 u) (hn : ∀ p∈Ω,(g p).det ≠ 0) :
    ∃! T : SymmetricSourceComponents Ω,∀ h,
      (1/2:ℝ)*metricSourcePairing T h =
        nativeActionDirectional (radialQuadraticRelativeAction g u lam v) h := by
  have action : radialQuadraticRelativeAction (Ω:=Ω) g u lam v =
      nativeScalarClockRelativeAction g u (2*lam*v^2) :=
    funext (actual_radial_quadratic_action_is_scalar g u lam v)
  rw [action]
  exact native_scalar_clock_actual_action_source_attachment g hs u (2*lam*v^2) hg hu hn

theorem scalar_mass_matching_is_a_comparison (g : MetricField)
    (u : CoordinatePoint → ℝ) (lam v μ : ℝ) (matching : μ=2*lam*v^2)
    (h : MetricSourceProbe Ω) :
    radialQuadraticRelativeAction g u lam v h = nativeScalarClockRelativeAction g u μ h := by
  rw [matching]
  exact actual_radial_quadratic_action_is_scalar g u lam v h

end AASCKleinGordon.StructuralSM.RetainedSource
