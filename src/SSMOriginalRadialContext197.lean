import SSMOriginalRadialHilbert196
import KernelFaithfulOperationalSR

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalRadialContext197
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.OperationalSR
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.BosonicJet
open AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingNeutralHistories
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction AASC.KernelReference
open AASC.SMOriginalRadialP0195 AASC.SMOriginalRadialHilbert196

variable (a : Parameters) (s : ℝ) (U : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "X" => SameEHSource a s U n I

def radialHistory (law : LocalLaw.LocalLawParameters) (x : X)
    (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u x.point) (τ : ℝ) :
    SSMOriginalCurrentLawSource.History a s U n I :=
  ⟨radialSource a s U n I x u hu law.higgsV τ, []⟩

def retractStage4Context (x : X) : NetworkSource a s U n := x.original.old

theorem radial_stage4_context_retraction
    (κ Λ : ℝ) (coupling : κ ≠ 0)
    (law : LocalLaw.LocalLawParameters) (x : X)
    (gate : neutralSourceGate a s U n I x.original)
    (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u x.point) (τ : ℝ) :
    let h := radialHistory a s U n I law x u hu τ
    let old := retractStage4Context a s U n I h.original
    let licensed := presentLicensedNetwork a s U n old gate.2
    old = x.original.old ∧ licensedNetworkSource a s U n licensed = x.original.old ∧
      ∀ i : Fin (n+1),
        licensedJointSRSource a s U (licensedNetworkToOld a s U n licensed i) =
          networkRawJoint a s U n x.original.old i := by
  refine ⟨rfl, rfl, ?_⟩
  intro i
  have stage4 := kernel_faithful_operational_sr a s κ Λ coupling
  exact stage4.receipt_licensed_network_old_actual_raw_source_square U n x.original.old gate.2 i

theorem radial_stage4_old_step
    (κ Λ : ℝ) (coupling : κ ≠ 0)
    (law : LocalLaw.LocalLawParameters) (x : X)
    (gate : neutralSourceGate a s U n I x.original)
    (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u x.point) (τ : ℝ)
    (op : NetworkOperation n) :
    let h := radialHistory a s U n I law x u hu τ
    let old := retractStage4Context a s U n I h.original
    let licensed := presentLicensedNetwork a s U n old gate.2
    (SSMOriginalCurrentLawSource.execute a s U n I (.old op) h.original).map
        (retractStage4Context a s U n I) =
      (licensedNetworkOperation a s U n op licensed).map (licensedNetworkSource a s U n) := by
  intro h old licensed
  have stage4 := kernel_faithful_operational_sr a s κ Λ coupling
  rw [stage4.receipt_licensed_network_operation_actual_source_square U n op licensed]
  change (SSMOriginalCurrentLawSource.execute a s U n I (.old op) h.original).map
      (retractStage4Context a s U n I) = networkOperation a s U n op h.original.original.old
  cases step : networkOperation a s U n op h.original.original.old <;>
    simp only [SSMOriginalCurrentLawSource.execute, neutralExecute,
      AASCKleinGordon.StructuralSM.RetainedSource.execute, neutralToRaw, step,
      SSMOriginalCurrentLawSource.replaceOriginal, retractStage4Context,
      Option.map_none, Option.map_some]

theorem radial_stage4_old_question
    (law : LocalLaw.LocalLawParameters) (x : X)
    (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u x.point) (τ : ℝ)
    (q : SSMOriginalReceivingNeutralMetricTask.WholeQuestion U n I) :
    let h := radialHistory a s U n I law x u hu τ
    SSMOriginalCurrentLawCanonical.actualAnswers a s U n I law h (.original (.old q)) =
      SSMOriginalReceivingNeutralMetricTask.actualAnswers a s U n I law
        (SSMOriginalCurrentLawSource.forgetHistory a s U n I h) q :=
  SSMOriginalCurrentLawCanonical.actual_all_old_answers_retracted a s U n I law _ q

theorem radial_stage4_received_density
    (law : LocalLaw.LocalLawParameters) (x : X)
    (gate : neutralSourceGate a s U n I x.original)
    (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u x.point) (τ : ℝ)
    (zeroGauge : formedRawHiggsConnection x.point x.connection = 0)
    (massMatch : 2 * law.higgsLambda * law.higgsV^2 = (massWaveNumber a)^2) :
    let h := radialHistory a s U n I law x u hu τ
    let old := retractStage4Context a s U n I h.original
    constructedLicensing (SSMOriginalCurrentLawCanonical.task a s U n I law) h
        (some (originalEHActMetric old.data.metric.val)) ∧
    SSMOriginalCurrentLawCanonical.actualAnswers a s U n I law h (.original .higgsDensity) =
      some (radialDensityAtMetric (originalEHActMetric old.data.metric.val x.point) law
        x.point u hu τ) := by
  intro h old
  have received := radial_registered_density_and_metric_licence a s U n I law x gate u hu
    zeroGauge massMatch τ
  refine ⟨received.1, ?_⟩
  rw [radial_density_metric_family a _ law x.point u hu massMatch]
  exact received.2

end AASC.SMOriginalRadialContext197

#check AASC.SMOriginalRadialContext197.radialHistory
#print axioms AASC.SMOriginalRadialContext197.radialHistory
#check AASC.SMOriginalRadialContext197.retractStage4Context
#print axioms AASC.SMOriginalRadialContext197.retractStage4Context
#check AASC.SMOriginalRadialContext197.radial_stage4_context_retraction
#print axioms AASC.SMOriginalRadialContext197.radial_stage4_context_retraction
#check AASC.SMOriginalRadialContext197.radial_stage4_old_step
#print axioms AASC.SMOriginalRadialContext197.radial_stage4_old_step
#check AASC.SMOriginalRadialContext197.radial_stage4_old_question
#print axioms AASC.SMOriginalRadialContext197.radial_stage4_old_question
#check AASC.SMOriginalRadialContext197.radial_stage4_received_density
#print axioms AASC.SMOriginalRadialContext197.radial_stage4_received_density
