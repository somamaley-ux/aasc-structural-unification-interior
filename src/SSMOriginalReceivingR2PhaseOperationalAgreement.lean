import SSMOriginalReceivingR1GenericNativeSource
import SSMOriginalReceivingR2WholeOperationalRestoration

/-! Actual operational restoration extends to the complete declared 069 grammar.
The relation retains old source, cargo, response, native original preparation,
current native state and recorded native failure. It deliberately does not
erase native program memory or count. Every actual primitive, including coupled
comparison, native charge and partial normalized phase use, respects this
relation. Thus correction can restore all future operational domains and
relative first-failure indices without equating complete original histories.
This is an operative component of the R2 joint profile, not completeness of the
original physical probe envelope, least localization, or full SM admission. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingR2PhaseOperationalAgreement
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.OperationalSR
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawProfile SSMOriginalSourceRawAdmission
open SSMOriginalReceivingRawResponseGrammar (RawSource Base baseStep)
attribute [local instance] Classical.propDecidable
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)

structure Agreement (left right : RawSource a s Ω n (FockHilbert a) M) : Prop where
  oldSource : left.base.old = right.base.old
  cargo : left.retained = right.retained
  response : left.response = right.response
  original : left.base.native.original = right.base.native.original
  current : endpoint a left.base.native = endpoint a right.base.native
  nativeFailure : failureReadout a left.base.native = failureReadout a right.base.native

def ResultAgreement : Option (RawSource a s Ω n (FockHilbert a) M) →
    Option (RawSource a s Ω n (FockHilbert a) M) → Prop
  | none, none => True
  | some left, some right => Agreement a s Ω n M left right
  | _, _ => False

theorem actual_gate_square {left right : RawSource a s Ω n (FockHilbert a) M}
    (same : Agreement a s Ω n M left right) :
    SSMOriginalReceivingRawResponseGrammar.gate a s Ω n (FockHilbert a) M left ↔
      SSMOriginalReceivingRawResponseGrammar.gate a s Ω n (FockHilbert a) M right := by
  simp only [SSMOriginalReceivingRawResponseGrammar.gate,
    SSMOriginalReceivingRawResponseGrammar.baseGate, NativeUseGate,
    same.original, same.nativeFailure, same.oldSource]

theorem actual_legacy_step_agreement (op : AASCKleinGordon.StructuralSM.RetainedSource.SourceOperation Ω n)
    {left right : RawSource a s Ω n (FockHilbert a) M}
    (same : Agreement a s Ω n M left right) :
    ResultAgreement a s Ω n M
      (SSMOriginalReceivingRawResponseGrammar.execute a s Ω n (FockHilbert a) M (.legacy op) left)
      (SSMOriginalReceivingRawResponseGrammar.execute a s Ω n (FockHilbert a) M (.legacy op) right) := by
  cases op with
  | old op =>
      simp only [SSMOriginalReceivingRawResponseGrammar.execute, baseStep, ← same.oldSource]
      cases result : networkOperation a s Ω n op left.base.old with
      | none => trivial
      | some next => exact ⟨rfl,same.cargo,same.response,same.original,same.current,same.nativeFailure⟩
  | native word =>
      have guard : NativeGuard a left.base.native word ↔ NativeGuard a right.base.native word := by
        simp only [NativeGuard,same.current]
      have gate : NativeUseGate a left.base.native ↔ NativeUseGate a right.base.native := by
        simp only [NativeUseGate,same.original,same.nativeFailure]
      by_cases positive : NativeUseGate a left.base.native ∧ NativeGuard a left.base.native word
      · have other := And.intro (gate.mp positive.1) (guard.mp positive.2)
        simp only [SSMOriginalReceivingRawResponseGrammar.execute,baseStep,
          if_pos positive,if_pos other,Option.map_some,ResultAgreement]
        refine ⟨same.oldSource,same.cargo,same.response,same.original,?_,?_⟩
        · change SSMOriginalSourceRawPreparation.run a (left.base.native.program ++ word) left.base.native.original =
            SSMOriginalSourceRawPreparation.run a (right.base.native.program ++ word) right.base.native.original
          rw [SSMOriginalSourceRawPreparation.run_append,SSMOriginalSourceRawPreparation.run_append]
          exact congrArg (SSMOriginalSourceRawPreparation.run a word) same.current
        · exact ((native_gate_append_square a _ _).mpr positive).2.trans
            ((native_gate_append_square a _ _).mpr other).2.symm
      · have other : ¬(NativeUseGate a right.base.native ∧ NativeGuard a right.base.native word) :=
          fun admitted => positive ⟨gate.mpr admitted.1,guard.mpr admitted.2⟩
        simp only [SSMOriginalReceivingRawResponseGrammar.execute,baseStep,
          if_neg positive,if_neg other,Option.map_none,ResultAgreement]
  | varyMetric K =>
      by_cases positive : left.base.old.data.metric.val + K ∈ wickOriginalMetricNeighborhood Ω
      · have other : right.base.old.data.metric.val + K ∈ wickOriginalMetricNeighborhood Ω := by
          simpa only [← same.oldSource] using positive
        simp only [SSMOriginalReceivingRawResponseGrammar.execute,baseStep,
          dif_pos positive,dif_pos other,Option.map_some,ResultAgreement]
        refine ⟨?_,same.cargo,same.response,same.original,same.current,same.nativeFailure⟩
        simp only [same.oldSource]
      · have other : ¬right.base.old.data.metric.val + K ∈ wickOriginalMetricNeighborhood Ω := by
          simpa only [← same.oldSource] using positive
        simp only [SSMOriginalReceivingRawResponseGrammar.execute,baseStep,
          dif_neg positive,dif_neg other,Option.map_none,ResultAgreement]

theorem actual_response_step_agreement
    (op : SSMOriginalReceivingRawResponseGrammar.ResponseOperation Ω n (FockHilbert a))
    {left right : RawSource a s Ω n (FockHilbert a) M}
    (same : Agreement a s Ω n M left right) :
    ResultAgreement a s Ω n M
      (SSMOriginalReceivingRawResponseGrammar.execute a s Ω n (FockHilbert a) M op left)
      (SSMOriginalReceivingRawResponseGrammar.execute a s Ω n (FockHilbert a) M op right) := by
  cases op with
  | legacy op => exact actual_legacy_step_agreement a s Ω n M op same
  | linear op =>
      exact ⟨same.oldSource,same.cargo,congrArg op same.response,same.original,same.current,same.nativeFailure⟩
  | translate value =>
      exact ⟨same.oldSource,same.cargo,congrArg (fun v => v + value) same.response,
        same.original,same.current,same.nativeFailure⟩
  | compare form threshold =>
      have step := actual_legacy_step_agreement a s Ω n M
        (.old (.extend ((form left.response).re - threshold))) same
      simpa only [SSMOriginalReceivingRawResponseGrammar.execute,same.response] using step
  | chargeNative form =>
      have step := actual_legacy_step_agreement a s Ω n M
        (.native [.scale (form left.response)]) same
      simpa only [SSMOriginalReceivingRawResponseGrammar.execute,same.response] using step

theorem actual_phase_step_agreement (op : SSMOriginalReceivingWeylPartialPhaseUse.Operation a Ω n)
    {left right : RawSource a s Ω n (FockHilbert a) M}
    (same : Agreement a s Ω n M left right) :
    ResultAgreement a s Ω n M
      (SSMOriginalReceivingWeylPartialPhaseUse.execute a s Ω n M op left)
      (SSMOriginalReceivingWeylPartialPhaseUse.execute a s Ω n M op right) := by
  cases op with
  | original op => exact actual_response_step_agreement a s Ω n M op same
  | phase g h =>
      by_cases zero : left.response = 0
      · have other : right.response = 0 := same.response.symm.trans zero
        simp [SSMOriginalReceivingWeylPartialPhaseUse.execute,
          SSMOriginalReceivingWeylPartialPhaseUse.phaseUse,zero,other,ResultAgreement]
      · have other : right.response ≠ 0 := fun h => zero (same.response.trans h)
        simpa only [SSMOriginalReceivingWeylPartialPhaseUse.execute,
          SSMOriginalReceivingWeylPartialPhaseUse.phaseUse,if_neg zero,if_neg other,
          Option.map_some,ResultAgreement] using same

theorem actual_all_phase_words_agree
    (word : List (SSMOriginalReceivingWeylPartialPhaseUse.Operation a Ω n))
    {left right : RawSource a s Ω n (FockHilbert a) M}
    (same : Agreement a s Ω n M left right) :
    ResultAgreement a s Ω n M
        (SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n M word left)
        (SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n M word right) ∧
      SSMOriginalReceivingWeylPartialPhaseUse.firstFailure a s Ω n M word left =
        SSMOriginalReceivingWeylPartialPhaseUse.firstFailure a s Ω n M word right := by
  induction word generalizing left right with
  | nil => exact ⟨same,rfl⟩
  | cons op rest ih =>
      have step := actual_phase_step_agreement a s Ω n M op same
      cases one : SSMOriginalReceivingWeylPartialPhaseUse.execute a s Ω n M op left with
      | none =>
          cases two : SSMOriginalReceivingWeylPartialPhaseUse.execute a s Ω n M op right with
          | none => simp [SSMOriginalReceivingWeylPartialPhaseUse.run,
              SSMOriginalReceivingWeylPartialPhaseUse.firstFailure,one,two,ResultAgreement]
          | some next => simp [one,two,ResultAgreement] at step
      | some next =>
          cases two : SSMOriginalReceivingWeylPartialPhaseUse.execute a s Ω n M op right with
          | none => simp [one,two,ResultAgreement] at step
          | some target =>
              have nextSame : Agreement a s Ω n M next target := by
                simpa only [one,two,ResultAgreement] using step
              have later := ih nextSame
              simpa only [SSMOriginalReceivingWeylPartialPhaseUse.run,
                SSMOriginalReceivingWeylPartialPhaseUse.firstFailure,one,two,Option.bind_some] using
                And.intro later.1 (congrArg (Option.map Nat.succ) later.2)

theorem actual_all_phase_word_domains_agree
    (word : List (SSMOriginalReceivingWeylPartialPhaseUse.Operation a Ω n))
    {left right : RawSource a s Ω n (FockHilbert a) M}
    (same : Agreement a s Ω n M left right) :
    (SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n M word left).isSome =
      (SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n M word right).isSome := by
  have result := (actual_all_phase_words_agree a s Ω n M word same).1
  cases one : SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n M word left <;>
    cases two : SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n M word right <;>
    simp_all [ResultAgreement]

end SSMOriginalReceivingR2PhaseOperationalAgreement
