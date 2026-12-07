import SSMOriginalInheritedBoundary193
import SSMOriginalCurrentLawCanonical

noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalRadialP0195
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace Matrix
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.BosonicJet
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingNeutralHistories
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction

/-- The regular scalar field supplies the actual lower-component Higgs path. -/
def radialFormed (pt : CoordinatePoint) (u : CoordinatePoint → ℝ)
    (hu : DifferentiableAt ℝ u pt) (v τ : ℝ) : FormedHiggsAt pt where
  value := fun x => ![0, Complex.ofRealCLM (v / Real.sqrt 2 + (τ / Real.sqrt 2) * u x)]
  regular k := by
    fin_cases k
    · exact differentiableAt_const _
    · exact Complex.ofRealCLM.differentiableAt.comp pt
        ((differentiableAt_const _).add (hu.const_mul _))

theorem radial_path_actual_first_jet (pt : CoordinatePoint) (u : CoordinatePoint → ℝ)
    (hu : DifferentiableAt ℝ u pt) (v τ : ℝ) :
    formedHiggsFirstJet pt (radialFormed pt u hu v τ) =
      fun i => ![0, ((τ / Real.sqrt 2 * scalarPartial u pt i : ℝ) : ℂ)] := by
  let k := τ / Real.sqrt 2
  have hd : HasFDerivAt (fun q => v / Real.sqrt 2 + k * u q)
      (k • fderiv ℝ u pt) pt := by
    simpa only [zero_add] using (hasFDerivAt_const (v / Real.sqrt 2) pt).add
      (hu.hasFDerivAt.const_mul k)
  have hc := Complex.ofRealCLM.hasFDerivAt.comp pt hd
  funext i j
  fin_cases j
  · change fderiv ℝ (fun _ : CoordinatePoint => (0 : ℂ)) pt
        (originalCoordinateDirection i) = 0
    simp
  · change fderiv ℝ (fun q => Complex.ofRealCLM (v / Real.sqrt 2 + k * u q)) pt
        (originalCoordinateDirection i) = ((k * scalarPartial u pt i : ℝ) : ℂ)
    exact (congrArg (fun D : CoordinatePoint →L[ℝ] ℂ =>
      D (originalCoordinateDirection i)) hc.fderiv).trans (by rfl)

private theorem lower_pair (x y : ℝ) :
    higgsPair ![0, (x : ℂ)] ![0, (y : ℂ)] = x * y := by
  simp [higgsPair, dotProduct, Fin.sum_univ_two, Complex.mul_re]

private theorem radial_kinetic (G : NativeRealMatrix) (H : HiggsValue)
    (du : Fin 4 → ℝ) (τ : ℝ) :
    fullHiggsKinetic G 0 H (fun i => ![0, ((τ / Real.sqrt 2 * du i : ℝ) : ℂ)]) =
      τ^2 / 2 * ∑ i, ∑ j, G⁻¹ i j * du i * du j := by
  have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hk : (τ / Real.sqrt 2)^2 = τ^2 / 2 := by rw [div_pow, hs]
  rw [← hk]
  unfold fullHiggsKinetic
  simp only [covariantHiggsJet, Pi.zero_apply, Matrix.zero_mulVec, add_zero, lower_pair,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable (a : Parameters) (s : ℝ) (U : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "X" => SameEHSource a s U n I

def radialSource (x : X) (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u x.point)
    (v τ : ℝ) : X :=
  { x with higgs := radialFormed x.point u hu v τ }

theorem radial_actual_density_polynomial (law : LocalLaw.LocalLawParameters) (x : X)
    (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u x.point)
    (zeroGauge : formedRawHiggsConnection x.point x.connection = 0)
    (massMatch : 2 * law.higgsLambda * law.higgsV^2 = (massWaveNumber a)^2) (τ : ℝ) :
    let G := sameEHMetric a s U n I x
    sameEHHiggsDensity a s U n I law (radialSource a s U n I x u hu law.higgsV τ) =
      τ^2 * nativeRealClockDensity G (scalarPartial u x.point) (u x.point) ((massWaveNumber a)^2) -
        nativeRealClockVolume G *
          (τ^3 * (law.higgsLambda * law.higgsV * (u x.point)^3) +
            τ^4 * (law.higgsLambda * (u x.point)^4 / 4)) := by
  intro G
  change fullHiggsDensity G law.higgsLambda law.higgsV
    (formedRawHiggsConnection x.point x.connection)
    ((radialFormed x.point u hu law.higgsV τ).value x.point)
    (formedHiggsFirstJet x.point (radialFormed x.point u hu law.higgsV τ)) = _
  rw [radial_path_actual_first_jet, zeroGauge]
  unfold fullHiggsDensity
  rw [radial_kinetic]
  have hp :
      ((radialFormed x.point u hu law.higgsV τ).value x.point 0,
       (radialFormed x.point u hu law.higgsV τ).value x.point 1) =
        LocalLaw.Higgs.radial law.higgsV τ (u x.point) := by
    change (0, Complex.ofRealCLM (law.higgsV / Real.sqrt 2 + τ / Real.sqrt 2 * u x.point)) =
      (0, (((law.higgsV + τ * u x.point) / Real.sqrt 2 : ℝ) : ℂ))
    simp only [Complex.ofRealCLM_apply, Prod.mk.injEq, true_and]
    congr 1
    ring
  rw [hp, LocalLaw.Higgs.radial_potential_exact, nativeRealClockDensity, ← massMatch]
  ring

theorem radial_registered_density_and_metric_licence
    (law : LocalLaw.LocalLawParameters) (x : X)
    (gate : neutralSourceGate a s U n I x.original)
    (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u x.point)
    (zeroGauge : formedRawHiggsConnection x.point x.connection = 0)
    (massMatch : 2 * law.higgsLambda * law.higgsV^2 = (massWaveNumber a)^2) (τ : ℝ) :
    let history : SSMOriginalCurrentLawSource.History a s U n I :=
      ⟨radialSource a s U n I x u hu law.higgsV τ, []⟩
    let G := sameEHMetric a s U n I x
    constructedLicensing (SSMOriginalCurrentLawCanonical.task a s U n I law) history
      (some (originalEHActMetric x.original.old.data.metric.val)) ∧
    SSMOriginalCurrentLawCanonical.actualAnswers a s U n I law history (.original .higgsDensity) =
      some (τ^2 * nativeRealClockDensity G (scalarPartial u x.point) (u x.point) ((massWaveNumber a)^2) -
        nativeRealClockVolume G *
          (τ^3 * (law.higgsLambda * law.higgsV * (u x.point)^3) +
            τ^4 * (law.higgsLambda * (u x.point)^4 / 4))) := by
  intro history G
  constructor
  · apply (SSMOriginalCurrentLawCanonical.canonical_license_exact_original_metric_projection
      a s U n I law history _).mpr
    exact ⟨⟨gate, rfl⟩, rfl⟩
  · change some (sameEHHiggsDensity a s U n I law
      (radialSource a s U n I x u hu law.higgsV τ)) = _
    exact congrArg some (radial_actual_density_polynomial a s U n I law x u hu zeroGauge massMatch τ)

end AASC.SMOriginalRadialP0195

#check AASC.SMOriginalRadialP0195.radialFormed
#print axioms AASC.SMOriginalRadialP0195.radialFormed
#check AASC.SMOriginalRadialP0195.radial_path_actual_first_jet
#print axioms AASC.SMOriginalRadialP0195.radial_path_actual_first_jet
#check AASC.SMOriginalRadialP0195.radialSource
#print axioms AASC.SMOriginalRadialP0195.radialSource
#check AASC.SMOriginalRadialP0195.radial_actual_density_polynomial
#print axioms AASC.SMOriginalRadialP0195.radial_actual_density_polynomial
#check AASC.SMOriginalRadialP0195.radial_registered_density_and_metric_licence
#print axioms AASC.SMOriginalRadialP0195.radial_registered_density_and_metric_licence
