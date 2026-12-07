import SSMOriginalRadialMetric199

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalRadialFlatClock200

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.OperationalSR
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.BosonicJet
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASC.SMOriginalRadialContext197 AASC.SMOriginalRadialWords198

attribute [local instance] Classical.propDecidable

variable (a : Parameters) (s : ℝ) (U : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "X" => SameEHSource a s U n I

def onFlatOperand (j : JointOriginalSource a s U) : JointOriginalSource a s U :=
  {j with metric := srCommonFlatOperand U}

theorem original_joint_operation_flat_square (j : JointOriginalSource a s U)
    (op : JointOperation) :
    jointOperation a s U op (onFlatOperand a s U j) =
      (jointOperation a s U op j).map (onFlatOperand a s U) := by
  cases op with
  | clockRebase h => rfl
  | scalarContinue t => rfl
  | clockExtend δ =>
    by_cases valid : 0 ≤ δ
    · simp only [jointOperation, if_pos valid, Option.map_some, onFlatOperand, jointClockExtend]
    · simp only [jointOperation, if_neg valid, Option.map_none]
  | certifyClockInterval =>
    by_cases valid : srNativeClockUseValid a.mass j.clock
    · simp only [jointOperation, onFlatOperand, if_pos valid, Option.map_some]
    · simp only [jointOperation, onFlatOperand, if_neg valid, Option.map_none]

def radialFlatClock (law : LocalLaw.LocalLawParameters) (x : X)
    (gate : neutralSourceGate a s U n I x.original) (u : CoordinatePoint → ℝ)
    (hu : DifferentiableAt ℝ u x.point) (τ : ℝ) (i : Fin (n+1)) :
    LicensedJointSRReceiver a s U :=
  let h := radialHistory a s U n I law x u hu τ
  let old := retractStage4Context a s U n I h.original
  let j := networkRawJoint a s U n old i
  presentLicensedJointSR a s U (onFlatOperand a s U j)
    (network_raw_joint_actually_valid a s U n old gate.2 i)

theorem radial_flat_clock_exact_attachment
    (κ Λ : ℝ) (coupling : κ ≠ 0)
    (law : LocalLaw.LocalLawParameters) (x : X)
    (gate : neutralSourceGate a s U n I x.original) (u : CoordinatePoint → ℝ)
    (hu : DifferentiableAt ℝ u x.point) (τ : ℝ) (i : Fin (n+1)) :
    let h := radialHistory a s U n I law x u hu τ
    let old := retractStage4Context a s U n I h.original
    let r := presentLicensedNetwork a s U n old gate.2
    let j := licensedJointSRSource a s U (licensedNetworkToOld a s U n r i)
    let flat := licensedJointSRSource a s U (radialFlatClock a s U n I law x gate u hu τ i)
    flat = onFlatOperand a s U j ∧
      (∀ p, originalEHActMetric flat.metric.val p = wickNativeFlatMetric p) ∧
      sameEHMetric a s U n I h.original = originalEHActMetric j.metric.val x.point := by
  intro h old r j flat
  have source := (radial_stage4_context_retraction a s U n I κ Λ coupling
    law x gate u hu τ).2.2 i
  change j = networkRawJoint a s U n x.original.old i at source
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg (onFlatOperand a s U) source).symm
  · intro p
    exact sr_zero_operand_is_same_flat_metric p
  · exact congrArg (fun t : JointOriginalSource a s U =>
      originalEHActMetric t.metric.val x.point) source.symm

theorem radial_flat_clock_registered_readout
    (κ Λ : ℝ) (coupling : κ ≠ 0)
    (law : LocalLaw.LocalLawParameters) (x : X)
    (gate : neutralSourceGate a s U n I x.original) (u : CoordinatePoint → ℝ)
    (hu : DifferentiableAt ℝ u x.point) (τ : ℝ) (i : Fin (n+1)) (t : ℝ) :
    let h := radialHistory a s U n I law x u hu τ
    let flat := licensedJointSRSource a s U (radialFlatClock a s U n I law x gate u hu τ i)
    let q : NetworkContext n := .original (.old i (.original (.inl t)))
    SSMOriginalCurrentLawCanonical.actualAnswers a s U n I law h
      (.original (.old (.original (.base (.original (.old q)))))) =
        some (srNativeCoastingMarkedRecord a.mass flat.clock.record t) := by
  intro h flat q
  have reading := radial_stage4_word_old_observation a s U n I κ Λ coupling
    law x gate u hu τ [] q
  change SSMOriginalCurrentLawCanonical.actualAnswers a s U n I law h
    (.original (.old (.original (.base (.original (.old q)))))) =
      some (networkCompleteObserve a s U n x.original.old q) at reading
  rw [reading]
  have stage4 := kernel_faithful_operational_sr a s κ Λ coupling
  exact congrArg some (stage4.receipt_network_actual_raw_old_profile_square U n x.original.old i
    (.original (.inl t)))

theorem radial_flat_clock_native_continuation
    (law : LocalLaw.LocalLawParameters) (x : X)
    (gate : neutralSourceGate a s U n I x.original) (u : CoordinatePoint → ℝ)
    (hu : DifferentiableAt ℝ u x.point) (τ : ℝ) (i : Fin (n+1))
    (δ : {δ : ℝ // 0 ≤ δ}) :
    let r := radialFlatClock a s U n I law x gate u hu τ i
    let next := licensedJointSRSource a s U (licensedJointSRContinue a s U (.inr δ) r)
    let original := networkRawJoint a s U n x.original.old i
    jointOperation a s U (.clockExtend δ.val) (licensedJointSRSource a s U r) = some next ∧
      next = onFlatOperand a s U (jointClockExtend a s U δ.val original) ∧
      srNativeClockActualInterval a.mass next.clock =
        srNativeClockActualInterval a.mass original.clock +
          δ.val * srNativeClockRate a.mass original.clock.record.2.2 := by
  intro r next original
  refine ⟨?_, rfl, ?_⟩
  · change (if 0 ≤ δ.val then some next else none) = some next
    exact if_pos δ.property
  · exact licensed_joint_sr_clock_continuation_adds_actual_readout a s U δ r

end AASC.SMOriginalRadialFlatClock200

#check AASC.SMOriginalRadialFlatClock200.onFlatOperand
#print axioms AASC.SMOriginalRadialFlatClock200.onFlatOperand
#check AASC.SMOriginalRadialFlatClock200.original_joint_operation_flat_square
#print axioms AASC.SMOriginalRadialFlatClock200.original_joint_operation_flat_square
#check AASC.SMOriginalRadialFlatClock200.radialFlatClock
#print axioms AASC.SMOriginalRadialFlatClock200.radialFlatClock
#check AASC.SMOriginalRadialFlatClock200.radial_flat_clock_exact_attachment
#print axioms AASC.SMOriginalRadialFlatClock200.radial_flat_clock_exact_attachment
#check AASC.SMOriginalRadialFlatClock200.radial_flat_clock_registered_readout
#print axioms AASC.SMOriginalRadialFlatClock200.radial_flat_clock_registered_readout
#check AASC.SMOriginalRadialFlatClock200.radial_flat_clock_native_continuation
#print axioms AASC.SMOriginalRadialFlatClock200.radial_flat_clock_native_continuation
