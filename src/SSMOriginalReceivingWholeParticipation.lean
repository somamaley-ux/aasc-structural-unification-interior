import SSMOriginalReceivingWholeContexts
import SSMOriginalReceivingWholeRestoration

/-! A concrete positive/positive role contrast on the SAME whole original
performance. It survives the actual whole-context quotient because the same
next annihilation request succeeds before perturbation and fails afterwards.
Count, labels and trace erasure are not used in this separation argument. -/

noncomputable section
set_option autoImplicit false
namespace SSMOriginalReceivingWholeParticipation
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open AASC.KernelReference
open SSMOriginalReceivingWholeContexts SSMOriginalReceivingWholeRestoration

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

theorem actual_whole_positive_role_contrast (Y : ChargedSM.YukawaParameters I) :
    historyGate a s Ω n I (preparedMixedHistory a s Ω n I Y) ∧
    historyGate a s Ω n I (disturbedHistory a s Ω n I Y) ∧
    IncidenceNecessity.Qualified (useIncidence a s Ω n I)
      (preparedMixedHistory a s Ω n I Y) (disturbanceWord Ω n) ∧
    ¬IncidenceNecessity.Qualified (useIncidence a s Ω n I)
      (disturbedHistory a s Ω n I Y) (disturbanceWord Ω n) := by
  refine ⟨prepared_mixed_history_gate a s Ω n I Y, disturbed_history_gate a s Ω n I Y, ?_, ?_⟩
  · exact (actual_qualification_iff a s Ω n I _ _).mpr (disturbed_history_gate a s Ω n I Y)
  · intro positive
    have bad : historyGate a s Ω n I (failedHistory a s Ω n I Y) :=
      (actual_qualification_iff a s Ω n I _ _).mp positive
    have failure := failed_history_actual_first_failure a s Ω n I Y
    have noFailure := bad.2
    change historyFirstFailure a s Ω n I (failedHistory a s Ω n I Y) = none at noFailure
    rw [noFailure] at failure
    simp at failure

theorem actual_whole_context_profiles_differ
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (Y : ChargedSM.YukawaParameters I) :
    profile a s Ω n I law (preparedMixedHistory a s Ω n I Y) ≠
      profile a s Ω n I law (disturbedHistory a s Ω n I Y) := by
  intro same
  have atRequest := congrArg (fun p : ContextProfile a s Ω n I =>
    p.qualification (disturbanceWord Ω n)) same
  have contrast := actual_whole_positive_role_contrast a s Ω n I Y
  have good := (actual_qualification_iff a s Ω n I _ _).mp contrast.2.2.1
  apply contrast.2.2.2
  apply (actual_qualification_iff a s Ω n I _ _).mpr
  exact (Iff.of_eq atRequest).mp good

theorem actual_whole_context_quotient_nonnull
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (Y : ChargedSM.YukawaParameters I) :
    Quotient.mk (profileSetoid a s Ω n I law) (preparedMixedHistory a s Ω n I Y) ≠
      Quotient.mk (profileSetoid a s Ω n I law) (disturbedHistory a s Ω n I Y) := by
  intro same
  exact actual_whole_context_profiles_differ a s Ω n I law Y (Quotient.exact same)

end SSMOriginalReceivingWholeParticipation
