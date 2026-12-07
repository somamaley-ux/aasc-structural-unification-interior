import SSMOriginalReceivingNativeWeylComparison
import SSMOriginalReceivingRawResponseHistory

/-! Actual partial normalized phase questions. A zero response is an explicit
failed phase use, even though its independent old/native raw gate can hold.
The original response grammar embeds with EXACT domains and first failures.
All phase labels are original Schwartz labels, before finite-root selection.
No complete original physical probe-envelope or A3 lambda admission is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingWeylPartialPhaseUse
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open SSMOriginalReceivingRawResponseGrammar SSMOriginalReceivingNativeWeylComparison
open SSMOriginalReceivingRawResponseHistory
attribute [local instance] Classical.propDecidable

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)

def phaseUse (g h : Label) (x : RawSource a s Ω n (FockHilbert a) M) : Option ℂ :=
  if x.response = 0 then none else some (phaseReadback a g h x.response)

theorem actual_phase_use_domain (g h : Label) (x : RawSource a s Ω n (FockHilbert a) M) :
    (phaseUse a s Ω n M g h x).isSome = true ↔ x.response ≠ 0 := by
  simp only [phaseUse]
  split_ifs <;> simp_all

theorem actual_phase_use_is_fixed_paths_readback (g h : Label)
    (x : RawSource a s Ω n (FockHilbert a) M) :
    phaseUse a s Ω n M g h x = some (edgePhase a g h : ℂ) ↔ x.response ≠ 0 := by
  by_cases zero : x.response = 0
  · simp [phaseUse,zero]
  · simp [phaseUse,zero,actual_phase_extracted_from_two_fixed_original_paths a g h x.response zero]

inductive Operation where
  | original (operation : ResponseOperation Ω n (FockHilbert a))
  | phase (g h : Label)

def execute (operation : Operation a Ω n) (x : RawSource a s Ω n (FockHilbert a) M) :
    Option (RawSource a s Ω n (FockHilbert a) M) :=
  match operation with
  | .original op => SSMOriginalReceivingRawResponseGrammar.execute a s Ω n (FockHilbert a) M op x
  | .phase g h => (phaseUse a s Ω n M g h x).map (fun _ => x)

def run : List (Operation a Ω n) → RawSource a s Ω n (FockHilbert a) M →
    Option (RawSource a s Ω n (FockHilbert a) M)
  | [],x => some x
  | op::rest,x => (execute a s Ω n M op x).bind (run rest)

def firstFailure : List (Operation a Ω n) → RawSource a s Ω n (FockHilbert a) M → Option ℕ
  | [],_ => none
  | op::rest,x => match execute a s Ω n M op x with
    | none => some 0
    | some next => (firstFailure rest next).map Nat.succ

theorem actual_original_grammar_run_restriction
    (word : List (ResponseOperation Ω n (FockHilbert a)))
    (x : RawSource a s Ω n (FockHilbert a) M) :
    run a s Ω n M (word.map Operation.original) x =
      SSMOriginalReceivingRawResponseGrammar.run a s Ω n (FockHilbert a) M word x := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.map_cons,run,execute,SSMOriginalReceivingRawResponseGrammar.run]
      cases result : SSMOriginalReceivingRawResponseGrammar.execute a s Ω n (FockHilbert a) M op x with
      | none => rfl
      | some next => exact ih next

theorem actual_original_grammar_first_failure_restriction
    (word : List (ResponseOperation Ω n (FockHilbert a)))
    (x : RawSource a s Ω n (FockHilbert a) M) :
    firstFailure a s Ω n M (word.map Operation.original) x =
      SSMOriginalReceivingRawResponseGrammar.firstFailure a s Ω n (FockHilbert a) M word x := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.map_cons,firstFailure,execute,SSMOriginalReceivingRawResponseGrammar.firstFailure]
      cases result : SSMOriginalReceivingRawResponseGrammar.execute a s Ω n (FockHilbert a) M op x with
      | none => rfl
      | some next => exact congrArg (Option.map Nat.succ) (ih next)

theorem actual_failed_phase_use_is_not_repaired (g h : Label)
    (x : RawSource a s Ω n (FockHilbert a) M) (zero : x.response = 0)
    (extra : List (Operation a Ω n)) :
    firstFailure a s Ω n M (.phase g h :: extra) x = some 0 ∧
      run a s Ω n M (.phase g h :: extra) x = none := by
  simp [firstFailure,run,execute,phaseUse,zero]

theorem actual_raw_gate_does_not_supply_phase_domain
    (x : RawSource a s Ω n (FockHilbert a) M) (positive : gate a s Ω n (FockHilbert a) M x)
    (g h : Label) :
    gate a s Ω n (FockHilbert a) M {x with response := 0} ∧
      phaseUse a s Ω n M g h {x with response := 0} = none := by
  exact ⟨positive,by simp [phaseUse]⟩

end SSMOriginalReceivingWeylPartialPhaseUse
