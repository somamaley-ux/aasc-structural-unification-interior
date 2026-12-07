import SSMOriginalSourceOneModeRepair

/-!
The native raw-history profile retains original memory, occurrence count, first
failure and EVERY finite continuation test. Its quotient and continuation maps
are derived here. This is not an assumed original physical-source completion.
All equalities/tests are mathematical; no effective Fock zero decision is claimed.
-/

noncomputable section
set_option maxHeartbeats 800000
open scoped SchwartzMap

namespace SSMOriginalSourceRawProfile

open AASCKleinGordon SSMOriginalSourceRawPreparation
open SSMOriginalSourceOneModeRepair
attribute [local instance] Classical.propDecidable

def endpoint (a : Parameters) (history : History) : FiniteParticleCore :=
  run a history.program history.original

theorem all_word_tests_determine_first_zero (a : Parameters)
    (left right : FiniteParticleCore)
    (tests : ∀ word, Success a left word ↔ Success a right word)
    (word : List Operation) : firstZero a word left = firstZero a word right := by
  induction word generalizing left right with
  | nil => rfl
  | cons operation rest ih =>
    have atOne := tests [operation]
    change (step a operation left ≠ 0 ↔ step a operation right ≠ 0) at atOne
    have hz : step a operation left = 0 ↔ step a operation right = 0 :=
      not_iff_not.mp atOne
    by_cases hl : step a operation left = 0
    · simp [firstZero, hl, hz.mp hl]
    · have hr : step a operation right ≠ 0 := atOne.mp hl
      simp only [firstZero, if_neg hl, if_neg hr]
      congr 1
      apply ih
      intro word
      exact tests (operation :: word)

theorem first_zero_append (a : Parameters) (first second : List Operation)
    (state : FiniteParticleCore) :
    firstZero a (first ++ second) state =
      match firstZero a first state with
      | some index => some index
      | none => (firstZero a second (run a first state)).map (first.length + ·) := by
  induction first generalizing state with
  | nil => simp [firstZero, run]
  | cons operation rest ih =>
    by_cases hz : step a operation state = 0
    · simp [firstZero, hz]
    · simp only [List.cons_append, firstZero, if_neg hz, run]
      rw [ih]
      cases ht : firstZero a rest (step a operation state) with
      | none =>
        simp [Option.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm]
      | some index => simp

/-- A native behavioral profile. Original memory and failed occurrence are
retained independently of future capabilities. -/
def SameProfile (a : Parameters) (left right : History) : Prop :=
  left.original = right.original ∧
  left.program.length = right.program.length ∧
  failureReadout a left = failureReadout a right ∧
  ∀ word, Success a (endpoint a left) word ↔ Success a (endpoint a right) word

theorem same_profile_refl (a : Parameters) (history : History) :
    SameProfile a history history := ⟨rfl, rfl, rfl, fun _ => Iff.rfl⟩

theorem same_profile_symm (a : Parameters) (left right : History)
    (same : SameProfile a left right) : SameProfile a right left :=
  ⟨same.1.symm, same.2.1.symm, same.2.2.1.symm, fun word => (same.2.2.2 word).symm⟩

theorem same_profile_trans (a : Parameters) (left middle right : History)
    (one : SameProfile a left middle) (two : SameProfile a middle right) :
    SameProfile a left right :=
  ⟨one.1.trans two.1, one.2.1.trans two.2.1, one.2.2.1.trans two.2.2.1,
    fun word => (one.2.2.2 word).trans (two.2.2.2 word)⟩

def profileSetoid (a : Parameters) : Setoid History where
  r := SameProfile a
  iseqv := ⟨same_profile_refl a, same_profile_symm a _ _, same_profile_trans a _ _ _⟩

abbrev ProfileClass (a : Parameters) := Quotient (profileSetoid a)

theorem append_same_profile (a : Parameters) (left right : History)
    (same : SameProfile a left right) (extra : List Operation) :
    SameProfile a (append left extra) (append right extra) := by
  refine ⟨same.1, ?_, ?_, ?_⟩
  · simpa only [append, List.length_append] using congrArg (· + extra.length) same.2.1
  · change firstZero a (left.program ++ extra) left.original =
      firstZero a (right.program ++ extra) right.original
    rw [first_zero_append, first_zero_append]
    have hf := same.2.2.1
    change firstZero a left.program left.original =
      firstZero a right.program right.original at hf
    rw [hf, same.2.1]
    have he := all_word_tests_determine_first_zero a _ _ same.2.2.2 extra
    change firstZero a extra (run a left.program left.original) =
      firstZero a extra (run a right.program right.original) at he
    rw [he]
  · intro word
    have h := same.2.2.2 (extra ++ word)
    simpa only [endpoint, append, Success, run_append] using h

def continueClass (a : Parameters) (extra : List Operation) : ProfileClass a → ProfileClass a :=
  Quotient.map (fun history => append history extra)
    (fun left right same => append_same_profile a left right same extra)

theorem continue_class_literal (a : Parameters) (history : History) (extra : List Operation) :
    continueClass a extra (Quotient.mk _ history) = Quotient.mk _ (append history extra) := rfl

theorem continue_class_identity (a : Parameters) (history : ProfileClass a) :
    continueClass a [] history = history := by
  induction history using Quotient.inductionOn with
  | h history =>
    apply Quotient.sound
    simpa only [append, List.append_nil] using same_profile_refl a history

theorem continue_class_composition (a : Parameters) (history : ProfileClass a)
    (first second : List Operation) :
    continueClass a second (continueClass a first history) =
      continueClass a (first ++ second) history := by
  induction history using Quotient.inductionOn with
  | h history =>
    apply Quotient.sound
    simpa only [append, List.append_assoc] using
      same_profile_refl a (append history (first ++ second))

def failureClass (a : Parameters) : ProfileClass a → Option Nat :=
  Quotient.lift (failureReadout a) (fun _ _ same => same.2.2.1)

def testClass (a : Parameters) (word : List Operation) : ProfileClass a → Prop :=
  Quotient.lift (fun history => Success a (endpoint a history) word)
    (fun _ _ same => propext (same.2.2.2 word))

theorem quotient_failure_square (a : Parameters) (history : History) :
    failureClass a (Quotient.mk _ history) = failureReadout a history := rfl

theorem quotient_test_square (a : Parameters) (history : History) (word : List Operation) :
    testClass a word (Quotient.mk _ history) ↔ Success a (endpoint a history) word := Iff.rfl

/-- Necessary receiving test for any codomain and any proposed reconstruction:
if it recovers this actual original failure readout, it cannot erase its contrast.
This is not a sufficiency claim for the entire original R1--R7 family. -/
theorem every_failure_receiving_map_separates {Output : Type*} (a : Parameters)
    (reader : History → Output) (failure : Output → Option Nat)
    (square : ∀ history, failure (reader history) = failureReadout a history)
    (left right : History) (separated : failureReadout a left ≠ failureReadout a right) :
    reader left ≠ reader right := by
  intro same
  apply separated
  rw [← square left, ← square right, same]

def retainedHistory (a : Parameters) (mode : 𝓢(Momentum, ℂ)) : History :=
  ⟨source a mode, perturbation mode ++ correction a mode⟩

def failedHistory (a : Parameters) (mode : 𝓢(Momentum, ℂ)) : History :=
  ⟨source a mode, perturbation mode ++ perturbation mode⟩

theorem actual_retention_failure_contrast (a : Parameters) (mode : 𝓢(Momentum, ℂ))
    (hm : mode ≠ 0) :
    failureReadout a (retainedHistory a mode) ≠ failureReadout a (failedHistory a mode) := by
  change firstZero a (perturbation mode ++ correction a mode) (source a mode) ≠
    firstZero a (perturbation mode ++ perturbation mode) (source a mode)
  rw [corrected_no_actual_failure a mode hm, actual_first_failure a mode hm]
  simp

theorem actual_reconstruction_quotient_nonnull (a : Parameters)
    (mode : 𝓢(Momentum, ℂ)) (hm : mode ≠ 0) :
    (Quotient.mk (profileSetoid a) (retainedHistory a mode)) ≠
      Quotient.mk (profileSetoid a) (failedHistory a mode) := by
  intro same
  have h := congrArg (failureClass a) same
  exact actual_retention_failure_contrast a mode hm h

theorem actual_witness_survives_every_failure_receiver {Output : Type*} (a : Parameters)
    (mode : 𝓢(Momentum, ℂ)) (hm : mode ≠ 0)
    (reader : History → Output) (failure : Output → Option Nat)
    (square : ∀ history, failure (reader history) = failureReadout a history) :
    reader (retainedHistory a mode) ≠ reader (failedHistory a mode) :=
  every_failure_receiving_map_separates a reader failure square _ _
    (actual_retention_failure_contrast a mode hm)

end SSMOriginalSourceRawProfile
