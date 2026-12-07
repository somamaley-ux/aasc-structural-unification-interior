import SSMOriginalResponseSpan203

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalMixedContext205

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace AASCMetricConstruction
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalCurrentLawSource SSMOriginalCurrentLawQuestions
open AASC.SMOriginalRadialMetric199

variable {U : Opens CoordinatePoint} {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def afterWord : Word U n → CompleteQuestion U n I → CompleteQuestion U n I
  | [], q => q
  | op :: rest, q => .after op (afterWord rest q)

variable (a : Parameters) (s : ℝ)

def contextEndpoint (q : CompleteQuestion U n I) :
    (word : Word U n) → CompleteValue a s U n I (afterWord word q) →
      Option (CompleteValue a s U n I q)
  | [], value => some value
  | _ :: rest, value => value.bind (contextEndpoint q rest)

def contextFirstFailure (q : CompleteQuestion U n I) :
    (word : Word U n) → CompleteValue a s U n I (afterWord word q) → Option ℕ
  | [], _ => none
  | _ :: rest, value =>
    match value with
    | none => some 0
    | some next => (contextFirstFailure q rest next).map Nat.succ

theorem original_mixed_context_eval_and_failure
    (law : LocalLaw.LocalLawParameters) (word : Word U n)
    (x : Source a s U n I) (q : CompleteQuestion U n I) :
    let observed := completeObserve a s U n I law x (afterWord word q)
    contextEndpoint a s q word observed =
        (run a s U n I word x).map (fun final => completeObserve a s U n I law final q) ∧
      contextFirstFailure a s q word observed = firstFailure a s U n I word x := by
  induction word generalizing x with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    change contextEndpoint a s q (op :: rest)
        (completeObserve a s U n I law x (.after op (afterWord rest q))) = _ ∧
      contextFirstFailure a s q (op :: rest)
        (completeObserve a s U n I law x (.after op (afterWord rest q))) = _
    rw [actual_every_future_question_uses_actual_partial_step]
    cases step : execute a s U n I op x with
    | none =>
      simp only [step, Option.map_none, contextEndpoint, contextFirstFailure, Option.bind_none,
        run, firstFailure, eq_self, and_self]
    | some next =>
      obtain ⟨value, failure⟩ := ih next
      simpa only [step, Option.map_some, contextEndpoint, contextFirstFailure, Option.bind_some,
        run, firstFailure] using And.intro value (congrArg (Option.map Nat.succ) failure)

theorem registered_mixed_context_exact
    (law : LocalLaw.LocalLawParameters) (h : History a s U n I)
    (extra : Word U n) (q : CompleteQuestion U n I) :
    let word := h.program ++ extra
    let observed := completeObserve a s U n I law h.original (afterWord word q)
    contextEndpoint a s q word observed =
        SSMOriginalCurrentLawCanonical.actualAnswers a s U n I law (append a s U n I h extra) q ∧
      contextFirstFailure a s q word observed =
        sourceFirstFailure a s U n I word (neutralToRaw a s U n I h.original.original) ∧
      (contextEndpoint a s q word observed).isSome = (run a s U n I word h.original).isSome := by
  intro word observed
  have square := original_mixed_context_eval_and_failure a s law word h.original q
  refine ⟨square.1, square.2.trans
    (original_mixed_run_and_first_failure a s U n I word h.original).2, ?_⟩
  change (contextEndpoint a s q word
    (completeObserve a s U n I law h.original (afterWord word q))).isSome = _
  rw [square.1, Option.isSome_map]

end AASC.SMOriginalMixedContext205

#check AASC.SMOriginalMixedContext205.afterWord
#print axioms AASC.SMOriginalMixedContext205.afterWord
#check AASC.SMOriginalMixedContext205.contextEndpoint
#print axioms AASC.SMOriginalMixedContext205.contextEndpoint
#check AASC.SMOriginalMixedContext205.contextFirstFailure
#print axioms AASC.SMOriginalMixedContext205.contextFirstFailure
#check AASC.SMOriginalMixedContext205.original_mixed_context_eval_and_failure
#print axioms AASC.SMOriginalMixedContext205.original_mixed_context_eval_and_failure
#check AASC.SMOriginalMixedContext205.registered_mixed_context_exact
#print axioms AASC.SMOriginalMixedContext205.registered_mixed_context_exact
