import KGCoreCCR

/-!
Original non-geometric preparation syntax on the already accepted finite core.
The primitive steps are literal scalar, creation and annihilation maps. There
is no Lorentz/clock/metric-act constructor or a received standing certificate.
The run, prospective tests, failure history and append laws are constructed.
These are explicit source-role operands, not a full RPI/A1--A6/SM receiver.
-/

noncomputable section
set_option maxHeartbeats 800000
open scoped SchwartzMap

namespace SSMOriginalSourceRawPreparation

open AASCKleinGordon
attribute [local instance] Classical.propDecidable

inductive Operation
  | scale (coefficient : ℂ)
  | create (mode : 𝓢(Momentum, ℂ))
  | annihilate (mode : 𝓢(Momentum, ℂ))

def step (a : Parameters) : Operation → FiniteParticleCore →ₗ[ℂ] FiniteParticleCore
  | .scale coefficient => coefficient • LinearMap.id
  | .create mode => creationCore mode
  | .annihilate mode => annihilationCore a mode

def run (a : Parameters) : List Operation → FiniteParticleCore → FiniteParticleCore
  | [], state => state
  | operation :: rest, state => run a rest (step a operation state)

theorem run_append (a : Parameters) (first second : List Operation)
    (state : FiniteParticleCore) :
    run a (first ++ second) state = run a second (run a first state) := by
  induction first generalizing state with
  | nil => rfl
  | cons operation rest ih => exact ih (step a operation state)

theorem zero_absorbing (a : Parameters) (program : List Operation) :
    run a program 0 = 0 := by
  induction program with
  | nil => rfl
  | cons operation rest ih => simpa [run] using ih

/-- Every finite continuation word is a prospective original nonzero test.
No successful or neutral-only subfamily is selected. -/
def Success (a : Parameters) (state : FiniteParticleCore) (program : List Operation) : Prop :=
  run a program state ≠ 0

def capability (a : Parameters) (state : FiniteParticleCore) : Set (List Operation) :=
  {program | Success a state program}

def lostCapability (a : Parameters) (before after : FiniteParticleCore) : Set (List Operation) :=
  capability a before \ capability a after

def firstZero (a : Parameters) : List Operation → FiniteParticleCore → Option Nat
  | [], _ => none
  | operation :: rest, state =>
      if step a operation state = 0 then some 0
      else (firstZero a rest (step a operation state)).map Nat.succ

theorem no_failure_iff_terminal_nonzero (a : Parameters) (program : List Operation)
    (state : FiniteParticleCore) (initial : state ≠ 0) :
    firstZero a program state = none ↔ run a program state ≠ 0 := by
  classical
  induction program generalizing state with
  | nil => simp only [firstZero, run, true_iff]; exact initial
  | cons operation rest ih =>
    by_cases hz : step a operation state = 0
    · simp [firstZero, run, hz, zero_absorbing]
    · simp only [firstZero, if_neg hz, Option.map_eq_none_iff, run]
      exact ih _ hz

/-- This retains the first ORIGINAL failed occurrence under every finite
continuation word, including words proposed as corrections. -/
theorem first_zero_retained_under_append (a : Parameters) (program extra : List Operation)
    (state : FiniteParticleCore) (index : Nat)
    (failed : firstZero a program state = some index) :
    firstZero a (program ++ extra) state = some index := by
  classical
  induction program generalizing state index with
  | nil => simp [firstZero] at failed
  | cons operation rest ih =>
    by_cases hz : step a operation state = 0
    · simpa [firstZero, hz] using failed
    · cases hf : firstZero a rest (step a operation state) with
      | none => simp [firstZero, hz, hf] at failed
      | some n =>
        have tail := ih (step a operation state) n hf
        simpa [firstZero, hz, tail, hf] using failed

theorem actual_zero_cannot_be_repaired (a : Parameters) (program correction : List Operation)
    (state : FiniteParticleCore) (failed : run a program state = 0) :
    run a (program ++ correction) state = 0 := by
  rw [run_append, failed, zero_absorbing]

structure History where
  original : FiniteParticleCore
  program : List Operation

def append (history : History) (extra : List Operation) : History :=
  ⟨history.original, history.program ++ extra⟩

theorem append_retains_original (history : History) (extra : List Operation) :
    (append history extra).original = history.original := rfl

def failureReadout (a : Parameters) (history : History) : Option Nat :=
  firstZero a history.program history.original

theorem append_retains_failed_occurrence (a : Parameters) (history : History)
    (extra : List Operation) (index : Nat)
    (failed : failureReadout a history = some index) :
    failureReadout a (append history extra) = some index :=
  first_zero_retained_under_append a history.program extra history.original index failed

theorem same_actual_state_same_all_word_tests (a : Parameters)
    (left right : FiniteParticleCore) (same : left = right) :
    ∀ program, Success a left program ↔ Success a right program := by
  cases same
  exact fun _ => Iff.rfl

theorem restoration_clears_prospective_loss (a : Parameters)
    (original restored : FiniteParticleCore) (same : restored = original) :
    lostCapability a original restored = ∅ := by
  cases same
  ext program
  simp [lostCapability]

/-- An ordinary nonzero test operand exists independently of any eventual
successful source output or boundary admission decision. -/
theorem exists_nonzero_mode : ∃ mode : 𝓢(Momentum, ℂ), mode ≠ 0 := by
  obtain ⟨f, _, hc, hs, _, h0⟩ := exists_contDiff_tsupport_subset
    (E := Momentum) (x := 0) (n := ⊤) (s := Set.univ) (by simp)
  let mode : 𝓢(Momentum, ℂ) :=
    (hc.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hs)
  refine ⟨mode, ?_⟩
  intro zero
  have atZero := congrArg (fun test : 𝓢(Momentum, ℂ) => test 0) zero
  simp [mode, h0] at atZero

end SSMOriginalSourceRawPreparation
