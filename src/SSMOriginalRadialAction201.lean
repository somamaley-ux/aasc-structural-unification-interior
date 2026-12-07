import SSMOriginalRadialFlatClock200
import SSMRetainedRadialActionResponse

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalRadialAction201

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace MeasureTheory
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.BosonicJet
open AASCKleinGordon.StructuralSM.RetainedSource
open AASC.SMOriginalRadialHilbert196 AASC.SMOriginalRadialContext197
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction

variable {U : Opens CoordinatePoint}

theorem formed_radial_quadratic_is_archived_coefficient
    (a : Parameters) (G : NativeRealMatrix) (law : LocalLaw.LocalLawParameters)
    (u : CoordinatePoint → ℝ) (p : CoordinatePoint) (regular : DifferentiableAt ℝ u p)
    (massMatch : 2 * law.higgsLambda * law.higgsV^2 = (massWaveNumber a)^2) :
    radialQuadraticAtMetric G law p u regular =
      radialQuadraticCoefficient G law.higgsLambda law.higgsV
        (nativeScalarClockGradient u p) (u p) := by
  rw [radial_quadratic_metric_family a G law p u regular massMatch,
    actual_radial_quadratic_coefficient, massMatch]
  rfl

/-- Integrate the formed quadratic density using the original compact metric probe. -/
def formedRadialRelativeAction (g : MetricField) (law : LocalLaw.LocalLawParameters)
    (u : CoordinatePoint → ℝ) (regular : Differentiable ℝ u) (K : MetricSourceProbe U) : ℝ :=
  ∫ p, radialQuadraticAtMetric (fun i j => g p i j + tensorEncode (K p) i j)
      law p u (regular p) -
    radialQuadraticAtMetric (g p) law p u (regular p)

theorem formed_radial_relative_action_uses_original_integrand
    (a : Parameters) (g : MetricField) (law : LocalLaw.LocalLawParameters)
    (u : CoordinatePoint → ℝ) (regular : Differentiable ℝ u)
    (massMatch : 2 * law.higgsLambda * law.higgsV^2 = (massWaveNumber a)^2)
    (K : MetricSourceProbe U) :
    formedRadialRelativeAction g law u regular K =
      radialQuadraticRelativeAction g u law.higgsLambda law.higgsV K := by
  unfold formedRadialRelativeAction radialQuadraticRelativeAction
  apply integral_congr_ae
  filter_upwards [] with p
  rw [formed_radial_quadratic_is_archived_coefficient a _ law u p (regular p) massMatch,
    formed_radial_quadratic_is_archived_coefficient a _ law u p (regular p) massMatch]

theorem original_radial_registered_density_and_integrated_response
    (a : Parameters) (s : ℝ) (n : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (law : LocalLaw.LocalLawParameters) (x : SameEHSource a s U n I)
    (gate : neutralSourceGate a s U n I x.original)
    (u : CoordinatePoint → ℝ) (regular : ContDiff ℝ 2 u)
    (zeroGauge : formedRawHiggsConnection x.point x.connection = 0)
    (massMatch : 2 * law.higgsLambda * law.higgsV^2 = (massWaveNumber a)^2)
    (K : MetricSourceProbe U) :
    let diff := regular.differentiable (by norm_num)
    let H := x.original.old.data.metric
    let g := originalEHActMetric H.val
    let hg : Continuous g :=
      continuous_pi (fun i => continuous_pi (fun j =>
        (original_eh_act_metric_smooth H.val i j).continuous))
    let hn : ∀ p ∈ U, (g p).det ≠ 0 :=
      fun p _ => ne_of_lt (original_eh_act_metric_negative H.val H.property p)
    (∀ τ, let h := radialHistory a s U n I law x u (diff x.point) τ
      constructedLicensing (SSMOriginalCurrentLawCanonical.task a s U n I law) h (some g) ∧
        SSMOriginalCurrentLawCanonical.actualAnswers a s U n I law h (.original .higgsDensity) =
          some (radialDensityAtMetric (g x.point) law x.point u (diff x.point) τ)) ∧
    formedRadialRelativeAction g law u diff K =
      nativeScalarClockRelativeAction g u ((massWaveNumber a)^2) K ∧
    HasDerivAt (fun t : ℝ => formedRadialRelativeAction g law u diff (t • K))
      (nativeScalarClockMetricLF g u ((massWaveNumber a)^2) hg regular hn K) 0 := by
  intro diff H g hg hn
  refine ⟨?_, ?_, ?_⟩
  · intro τ
    exact radial_stage4_received_density a s U n I law x gate u (diff x.point) τ zeroGauge massMatch
  · rw [formed_radial_relative_action_uses_original_integrand a g law u diff massMatch,
      actual_radial_quadratic_action_is_scalar, massMatch]
  · have resp := actual_radial_quadratic_metric_response g
      (original_eh_act_metric_symmetric H.val) u law.higgsLambda law.higgsV hg regular hn K
    rw [massMatch] at resp
    have action : (fun t : ℝ => formedRadialRelativeAction g law u diff (t • K)) =
        fun t => radialQuadraticRelativeAction g u law.higgsLambda law.higgsV (t • K) :=
      funext (fun t => formed_radial_relative_action_uses_original_integrand
        a g law u diff massMatch (t • K))
    rw [action]
    exact resp

end AASC.SMOriginalRadialAction201

#check AASC.SMOriginalRadialAction201.formed_radial_quadratic_is_archived_coefficient
#print axioms AASC.SMOriginalRadialAction201.formed_radial_quadratic_is_archived_coefficient
#check AASC.SMOriginalRadialAction201.formedRadialRelativeAction
#print axioms AASC.SMOriginalRadialAction201.formedRadialRelativeAction
#check AASC.SMOriginalRadialAction201.formed_radial_relative_action_uses_original_integrand
#print axioms AASC.SMOriginalRadialAction201.formed_radial_relative_action_uses_original_integrand
#check AASC.SMOriginalRadialAction201.original_radial_registered_density_and_integrated_response
#print axioms AASC.SMOriginalRadialAction201.original_radial_registered_density_and_integrated_response
