import SSMOriginalRadialContext197

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalRadialWords198

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.OperationalSR
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.BosonicJet
open AASCKleinGordon.StructuralSM.RetainedSource
open AASC.SMOriginalRadialContext197

variable (a : Parameters) (s : ℝ) (U : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "X" => SameEHSource a s U n I
local notation "Rcv" => LicensedNetworkReceiver a s U n
local notation "retract" => retractStage4Context a s U n I
local notation "raw" => licensedNetworkSource a s U n

/-- Evaluate a word using the original licensed Stage4 operation at each step. -/
def runLicensedOldWord : List (NetworkOperation n) → Rcv → Option Rcv
  | [], r => some r
  | op :: rest, r => (licensedNetworkOperation a s U n op r).bind (runLicensedOldWord rest)

private theorem old_step_raw (op : NetworkOperation n) (x : X) :
    (SSMOriginalCurrentLawSource.execute a s U n I (.old op) x).map retract =
      networkOperation a s U n op (retract x) := by
  change _ = networkOperation a s U n op x.original.old
  cases step : networkOperation a s U n op x.original.old <;>
    simp only [SSMOriginalCurrentLawSource.execute, neutralExecute,
      AASCKleinGordon.StructuralSM.RetainedSource.execute, neutralToRaw, step,
      SSMOriginalCurrentLawSource.replaceOriginal, retractStage4Context,
      Option.map_none, Option.map_some]

theorem stage4_old_word_and_first_failure
    (κ Λ : ℝ) (coupling : κ ≠ 0) (ops : List (NetworkOperation n))
    (x : X) (r : Rcv) (same : retract x = raw r) :
    let word : List (SourceOperation U n) := ops.map SourceOperation.old
    (SSMOriginalCurrentLawSource.run a s U n I word x).map retract =
        (runLicensedOldWord a s U n ops r).map raw ∧
      SSMOriginalCurrentLawSource.firstFailure a s U n I word x =
        licensedNetworkFirstFailure a s U n ops r := by
  induction ops generalizing x r with
  | nil =>
    exact ⟨congrArg some same, rfl⟩
  | cons op rest ih =>
    have stage4 := kernel_faithful_operational_sr a s κ Λ coupling
    have stepSquare :
        (SSMOriginalCurrentLawSource.execute a s U n I (.old op) x).map retract =
          (licensedNetworkOperation a s U n op r).map raw := by
      rw [old_step_raw, same, stage4.receipt_licensed_network_operation_actual_source_square]
    cases hx : SSMOriginalCurrentLawSource.execute a s U n I (.old op) x <;>
      cases hr : licensedNetworkOperation a s U n op r <;>
      simp only [hx, hr, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at stepSquare
    · simp only [List.map_cons, SSMOriginalCurrentLawSource.run, hx, hr,
        runLicensedOldWord, Option.bind_none, SSMOriginalCurrentLawSource.firstFailure,
        licensedNetworkFirstFailure, Option.map_none, eq_self, and_self]
    · rename_i y t
      obtain ⟨ends, failures⟩ := ih y t stepSquare
      simpa only [List.map_cons, SSMOriginalCurrentLawSource.run, hx, hr,
        runLicensedOldWord, Option.bind_some, SSMOriginalCurrentLawSource.firstFailure,
        licensedNetworkFirstFailure] using
          And.intro ends (congrArg (Option.map Nat.succ) failures)

theorem radial_stage4_history_word
    (κ Λ : ℝ) (coupling : κ ≠ 0)
    (law : LocalLaw.LocalLawParameters) (x : X)
    (gate : neutralSourceGate a s U n I x.original)
    (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u x.point) (τ : ℝ)
    (ops : List (NetworkOperation n)) :
    let start := radialHistory a s U n I law x u hu τ
    let h := SSMOriginalCurrentLawSource.append a s U n I start (ops.map SourceOperation.old)
    let r := presentLicensedNetwork a s U n (retract start.original) gate.2
    (SSMOriginalCurrentLawSource.run a s U n I h.program h.original).map retract =
        (runLicensedOldWord a s U n ops r).map raw ∧
      SSMOriginalCurrentLawCanonical.historyFirstFailure a s U n I h =
        licensedNetworkFirstFailure a s U n ops r :=
  stage4_old_word_and_first_failure a s U n I κ Λ coupling ops _ _ rfl

theorem radial_stage4_word_old_observation
    (κ Λ : ℝ) (coupling : κ ≠ 0)
    (law : LocalLaw.LocalLawParameters) (x : X)
    (gate : neutralSourceGate a s U n I x.original)
    (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u x.point) (τ : ℝ)
    (ops : List (NetworkOperation n)) (q : NetworkContext n) :
    let start := radialHistory a s U n I law x u hu τ
    let h := SSMOriginalCurrentLawSource.append a s U n I start (ops.map SourceOperation.old)
    let r := presentLicensedNetwork a s U n (retract start.original) gate.2
    SSMOriginalCurrentLawCanonical.actualAnswers a s U n I law h
        (.original (.old (.original (.base (.original (.old q)))))) =
      (runLicensedOldWord a s U n ops r).map (fun final => licensedNetworkObserve a s U n final q) := by
  intro start h r
  have endpoint := (radial_stage4_history_word a s U n I κ Λ coupling law x gate u hu τ ops).1
  change (SSMOriginalCurrentLawSource.run a s U n I h.program h.original).map retract =
    (runLicensedOldWord a s U n ops r).map raw at endpoint
  have read := congrArg (Option.map (fun old => networkCompleteObserve a s U n old q)) endpoint
  simp only [Option.map_map] at read
  exact read

end AASC.SMOriginalRadialWords198

#check AASC.SMOriginalRadialWords198.runLicensedOldWord
#print axioms AASC.SMOriginalRadialWords198.runLicensedOldWord
#check AASC.SMOriginalRadialWords198.stage4_old_word_and_first_failure
#print axioms AASC.SMOriginalRadialWords198.stage4_old_word_and_first_failure
#check AASC.SMOriginalRadialWords198.radial_stage4_history_word
#print axioms AASC.SMOriginalRadialWords198.radial_stage4_history_word
#check AASC.SMOriginalRadialWords198.radial_stage4_word_old_observation
#print axioms AASC.SMOriginalRadialWords198.radial_stage4_word_old_observation
