import SSMRetainedMixedHistories
import SSMGradedGaugePhysicalAction

/-! A computed pure-gauge local-frame branch for the ACTUAL SMGroup action.
Raw inputs are original mixed histories and an SMGroup-valued frame on them.
No standing, preservation, connection or curvature law is a field of a packet.
The original runner's gate is computed before framing. Exact A2 specialization
still needs the source author's role-bounded original interface identification;
an SMGroup action alone never proves that ancestor admission. This is neither
the flavor-basis action nor a claim that all A3 transport is flat.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceForwardGauge
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM.RetainedSource
open ActualGauge GradedGauge
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]
attribute [local instance] Classical.propDecidable

abbrev LocalFrame := MixedHistory a s Ω n I → SMGroup

def frameTransition (F : LocalFrame a s Ω n I)
    (before after : MixedHistory a s Ω n I) : SMGroup := F after * (F before)⁻¹

theorem frame_transition_identity (F : LocalFrame a s Ω n I)
    (h : MixedHistory a s Ω n I) : frameTransition a s Ω n I F h h = 1 := by
  exact mul_inv_cancel _

theorem frame_transition_composition (F : LocalFrame a s Ω n I)
    (first middle last : MixedHistory a s Ω n I) :
    frameTransition a s Ω n I F middle last * frameTransition a s Ω n I F first middle =
      frameTransition a s Ω n I F first last := by
  simp [frameTransition, mul_assoc]

def reexpressFrames (u F : LocalFrame a s Ω n I) : LocalFrame a s Ω n I := fun h => u h * F h

theorem frame_transition_endpoint_covariance (u F : LocalFrame a s Ω n I)
    (before after : MixedHistory a s Ω n I) :
    frameTransition a s Ω n I (reexpressFrames a s Ω n I u F) before after =
      u after * frameTransition a s Ω n I F before after * (u before)⁻¹ := by
  simp [frameTransition, reexpressFrames, mul_inv_rev, mul_assoc]

def lawTransport (F : LocalFrame a s Ω n I) (before after : MixedHistory a s Ω n I) :
    ChargedSM.LawAlgebra I ≃ₐ[ℂ] ChargedSM.LawAlgebra I :=
  actualRetainedLawAction I (frameTransition a s Ω n I F before after)

theorem actual_action_composition (g h : SMGroup) (x : ChargedSM.LawAlgebra I) :
    actualRetainedLawAction I (g*h) x =
      actualRetainedLawAction I g (actualRetainedLawAction I h x) := by
  rw [map_mul]
  rfl

theorem law_transport_identity (F : LocalFrame a s Ω n I) (h : MixedHistory a s Ω n I)
    (x : ChargedSM.LawAlgebra I) : lawTransport a s Ω n I F h h x = x := by
  unfold lawTransport
  rw [frame_transition_identity, map_one]
  rfl

theorem law_transport_matched_composition (F : LocalFrame a s Ω n I)
    (first middle last : MixedHistory a s Ω n I) (x : ChargedSM.LawAlgebra I) :
    lawTransport a s Ω n I F middle last (lawTransport a s Ω n I F first middle x) =
      lawTransport a s Ω n I F first last x := by
  unfold lawTransport
  rw [← actual_action_composition, frame_transition_composition]

theorem law_transport_endpoint_covariance (u F : LocalFrame a s Ω n I)
    (before after : MixedHistory a s Ω n I) (x : ChargedSM.LawAlgebra I) :
    lawTransport a s Ω n I (reexpressFrames a s Ω n I u F) before after
        (actualRetainedLawAction I (u before) x) =
      actualRetainedLawAction I (u after) (lawTransport a s Ω n I F before after x) := by
  unfold lawTransport
  rw [← actual_action_composition, frame_transition_endpoint_covariance]
  have cancel : (u after * frameTransition a s Ω n I F before after * (u before)⁻¹) * u before =
      u after * frameTransition a s Ω n I F before after := by simp [mul_assoc]
  rw [cancel, actual_action_composition]

theorem law_transport_same_graded_square (F : LocalFrame a s Ω n I)
    (before after : MixedHistory a s Ω n I) (x : ChargedSM.LawAlgebra I) :
    chargedTensorEquiv I (lawTransport a s Ω n I F before after x) =
      actualGradedAction I (frameTransition a s Ω n I F before after) (chargedTensorEquiv I x) :=
  actual_retained_law_action_square I _ x

def partialFrameTransport (F : LocalFrame a s Ω n I) (before : MixedHistory a s Ω n I)
    (word : List (SourceOperation Ω n)) (x : ChargedSM.LawAlgebra I) :
    Option (ChargedSM.LawAlgebra I) :=
  if historyGate a s Ω n I (appendHistory a s Ω n I before word)
  then some (lawTransport a s Ω n I F before (appendHistory a s Ω n I before word) x)
  else none

theorem actual_transport_domain (F : LocalFrame a s Ω n I) (before : MixedHistory a s Ω n I)
    (word : List (SourceOperation Ω n)) (x : ChargedSM.LawAlgebra I) :
    (partialFrameTransport a s Ω n I F before word x).isSome = true ↔
      historyGate a s Ω n I (appendHistory a s Ω n I before word) := by
  simp [partialFrameTransport]

theorem actual_transport_identity (F : LocalFrame a s Ω n I) (before : MixedHistory a s Ω n I)
    (positive : historyGate a s Ω n I before) (x : ChargedSM.LawAlgebra I) :
    partialFrameTransport a s Ω n I F before [] x = some x := by
  have same : appendHistory a s Ω n I before [] = before := by
    cases before; simp [appendHistory]
  simp only [partialFrameTransport, same, if_pos positive, law_transport_identity]

theorem actual_transport_local_gauge_square (u F : LocalFrame a s Ω n I)
    (before : MixedHistory a s Ω n I) (word : List (SourceOperation Ω n))
    (x : ChargedSM.LawAlgebra I) :
    partialFrameTransport a s Ω n I (reexpressFrames a s Ω n I u F) before word
        (actualRetainedLawAction I (u before) x) =
      (partialFrameTransport a s Ω n I F before word x).map
        (actualRetainedLawAction I (u (appendHistory a s Ω n I before word))) := by
  by_cases positive : historyGate a s Ω n I (appendHistory a s Ω n I before word)
  · simp only [partialFrameTransport, if_pos positive, Option.map_some,
      law_transport_endpoint_covariance]
  · simp only [partialFrameTransport, if_neg positive, Option.map_none]

theorem original_failed_occurrence_never_licensed (F : LocalFrame a s Ω n I)
    (before : MixedHistory a s Ω n I) (index : ℕ)
    (failed : historyFirstFailure a s Ω n I before = some index)
    (word : List (SourceOperation Ω n)) (x : ChargedSM.LawAlgebra I) :
    partialFrameTransport a s Ω n I F before word x = none :=
  if_neg (mixed_original_failure_never_repaired a s Ω n I before index failed word).2

end AASCKleinGordon.StructuralSM.SourceForwardGauge
