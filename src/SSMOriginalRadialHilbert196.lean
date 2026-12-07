import SSMOriginalRadialP0195
import NativeRealClockHilbertDerivative

noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalRadialHilbert196
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace Matrix
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.BosonicJet
open AASCKleinGordon.StructuralSM.RetainedSource.FlatWeyl
open AASC.SMOriginalRadialP0195

def radialDensityAtMetric (G : NativeRealMatrix) (law : LocalLaw.LocalLawParameters)
    (pt : CoordinatePoint) (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u pt)
    (τ : ℝ) : ℝ :=
  let H := radialFormed pt u hu law.higgsV τ
  fullHiggsDensity G law.higgsLambda law.higgsV 0 (H.value pt) (formedHiggsFirstJet pt H)

private theorem real_lower_pair (x y : ℝ) :
    higgsPair ![0, (x : ℂ)] ![0, (y : ℂ)] = x * y := by
  simp [higgsPair, dotProduct, Fin.sum_univ_two, Complex.mul_re]

private theorem zero_connection_kinetic (G : NativeRealMatrix) (H : HiggsValue)
    (du : Fin 4 → ℝ) (τ : ℝ) :
    fullHiggsKinetic G 0 H (fun i => ![0, ((τ / Real.sqrt 2 * du i : ℝ) : ℂ)]) =
      τ^2 / 2 * ∑ i, ∑ j, G⁻¹ i j * du i * du j := by
  have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hk : (τ / Real.sqrt 2)^2 = τ^2 / 2 := by rw [div_pow, hs]
  rw [← hk]
  unfold fullHiggsKinetic
  simp only [covariantHiggsJet, Pi.zero_apply, Matrix.zero_mulVec, add_zero, real_lower_pair,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem radial_density_metric_family (a : Parameters) (G : NativeRealMatrix)
    (law : LocalLaw.LocalLawParameters) (pt : CoordinatePoint)
    (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u pt)
    (massMatch : 2 * law.higgsLambda * law.higgsV^2 = (massWaveNumber a)^2) (τ : ℝ) :
    radialDensityAtMetric G law pt u hu τ =
      τ^2 * nativeRealClockDensity G (scalarPartial u pt) (u pt) ((massWaveNumber a)^2) -
        nativeRealClockVolume G *
          (τ^3 * (law.higgsLambda * law.higgsV * (u pt)^3) +
            τ^4 * (law.higgsLambda * (u pt)^4 / 4)) := by
  unfold radialDensityAtMetric
  dsimp only
  rw [radial_path_actual_first_jet]
  unfold fullHiggsDensity
  rw [zero_connection_kinetic]
  have hp :
      ((radialFormed pt u hu law.higgsV τ).value pt 0,
       (radialFormed pt u hu law.higgsV τ).value pt 1) =
        LocalLaw.Higgs.radial law.higgsV τ (u pt) := by
    change (0, Complex.ofRealCLM (law.higgsV / Real.sqrt 2 + τ / Real.sqrt 2 * u pt)) =
      (0, (((law.higgsV + τ * u pt) / Real.sqrt 2 : ℝ) : ℂ))
    simp only [Complex.ofRealCLM_apply, Prod.mk.injEq, true_and]
    congr 1
    ring
  rw [hp, LocalLaw.Higgs.radial_potential_exact, nativeRealClockDensity, ← massMatch]
  ring

/-- Exact coefficient extraction on the radial polynomial with zero constant term. -/
def radialQuadraticAtMetric (G : NativeRealMatrix) (law : LocalLaw.LocalLawParameters)
    (pt : CoordinatePoint) (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u pt) : ℝ :=
  let L := radialDensityAtMetric G law pt u hu
  (16 * (L 1 + L (-1)) - (L 2 + L (-2))) / 24

theorem radial_quadratic_metric_family (a : Parameters) (G : NativeRealMatrix)
    (law : LocalLaw.LocalLawParameters) (pt : CoordinatePoint)
    (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u pt)
    (massMatch : 2 * law.higgsLambda * law.higgsV^2 = (massWaveNumber a)^2) :
    radialQuadraticAtMetric G law pt u hu =
      nativeRealClockDensity G (scalarPartial u pt) (u pt) ((massWaveNumber a)^2) := by
  unfold radialQuadraticAtMetric
  simp only [radial_density_metric_family a G law pt u hu massMatch]
  ring

theorem radial_quadratic_original_hilbert_response
    (a : Parameters) (s : ℝ) (U : Opens CoordinatePoint) (n : ℕ)
    (I : Type) [Fintype I] [DecidableEq I]
    (law : LocalLaw.LocalLawParameters) (x : SameEHSource a s U n I)
    (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u x.point)
    (zeroGauge : formedRawHiggsConnection x.point x.connection = 0)
    (massMatch : 2 * law.higgsLambda * law.higgsV^2 = (massWaveNumber a)^2)
    (direction : NativeRealMatrix) :
    let g := originalEHActMetric x.original.old.data.metric.val
    let G := sameEHMetric a s U n I x
    (∀ τ : ℝ, radialDensityAtMetric G law x.point u hu τ =
      sameEHHiggsDensity a s U n I law (radialSource a s U n I x u hu law.higgsV τ)) ∧
    HasDerivAt (fun t : ℝ => radialQuadraticAtMetric (G + t • direction) law x.point u hu)
      ((1/2 : ℝ) * nativeRealClockVolume G *
        Matrix.trace (G⁻¹ * scalarFieldStress g u ((massWaveNumber a)^2) x.point * G⁻¹ * direction)) 0 := by
  intro g G
  constructor
  · intro τ
    unfold radialDensityAtMetric sameEHHiggsDensity radialSource
    change fullHiggsDensity G law.higgsLambda law.higgsV 0 _ _ =
      fullHiggsDensity G law.higgsLambda law.higgsV (formedRawHiggsConnection x.point x.connection) _ _
    rw [zeroGauge]
  · have hdet : G.det ≠ 0 := by
      obtain ⟨B, hB⟩ := original_eh_act_metric_frame x.original.old.data.metric.val
        x.original.old.data.metric.property x.point
      exact ne_of_lt (native_lorentz_frame_determinant_negative g x.point B hB)
    simp_rw [radial_quadratic_metric_family a _ law x.point u hu massMatch]
    rw [← native_real_clock_stress_is_actual_scalar_stress]
    exact native_real_clock_hilbert_density_hasDerivAt G direction hdet
      (scalarPartial u x.point) (u x.point) ((massWaveNumber a)^2)

end AASC.SMOriginalRadialHilbert196

#check AASC.SMOriginalRadialHilbert196.radialDensityAtMetric
#print axioms AASC.SMOriginalRadialHilbert196.radialDensityAtMetric
#check AASC.SMOriginalRadialHilbert196.radial_density_metric_family
#print axioms AASC.SMOriginalRadialHilbert196.radial_density_metric_family
#check AASC.SMOriginalRadialHilbert196.radialQuadraticAtMetric
#print axioms AASC.SMOriginalRadialHilbert196.radialQuadraticAtMetric
#check AASC.SMOriginalRadialHilbert196.radial_quadratic_metric_family
#print axioms AASC.SMOriginalRadialHilbert196.radial_quadratic_metric_family
#check AASC.SMOriginalRadialHilbert196.radial_quadratic_original_hilbert_response
#print axioms AASC.SMOriginalRadialHilbert196.radial_quadratic_original_hilbert_response
