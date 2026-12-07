import SSMOriginalReceivingWholeRestoration

/-! Actual whole-grammar operational restoration, with memory kept separately.
The relation below is an explicit five-port relation, not an admission field:
old source, charged coefficients, native original preparation, actual endpoint,
and exact already-recorded native failure. Every actual old/native/metric step
is proved to respect it. Thus ALL finite mixed-word domains and future-word
relative first-failure indices are restored by the actual correction. Original
full records and correction lengths remain different; this does not equate
their absolute history-indexed failure records or every coordinate readout.
No original physical FD completeness or full RPI admission is asserted here.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingR2WholeOperationalRestoration
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawProfile
open SSMOriginalSourceRawAdmission SSMOriginalSourceOneModeRepair
open SSMOriginalReceivingWholeRestoration
attribute [local instance] Classical.propDecidable

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

structure ExecutionAgreement (left right : RawDiagramSource a s Ω n I) : Prop where
  oldSource : left.old = right.old
  coefficients : left.coefficients = right.coefficients
  original : left.native.original = right.native.original
  current : endpoint a left.native = endpoint a right.native
  nativeFailure : failureReadout a left.native = failureReadout a right.native

def ResultAgreement : Option (RawDiagramSource a s Ω n I) →
    Option (RawDiagramSource a s Ω n I) → Prop
  | none, none => True
  | some left, some right => ExecutionAgreement a s Ω n I left right
  | _, _ => False

theorem actual_native_gate_square {left right : RawDiagramSource a s Ω n I}
    (same : ExecutionAgreement a s Ω n I left right) :
    NativeUseGate a left.native ↔ NativeUseGate a right.native := by
  simp only [NativeUseGate, same.original, same.nativeFailure]

theorem actual_source_gate_square {left right : RawDiagramSource a s Ω n I}
    (same : ExecutionAgreement a s Ω n I left right) :
    sourceGate a s Ω n I left ↔ sourceGate a s Ω n I right := by
  unfold sourceGate
  rw [actual_native_gate_square a s Ω n I same, same.oldSource]

theorem actual_native_guard_square {left right : RawDiagramSource a s Ω n I}
    (same : ExecutionAgreement a s Ω n I left right) (word : List Operation) :
    NativeGuard a left.native word ↔ NativeGuard a right.native word := by
  simp only [NativeGuard, same.current]

theorem actual_step_agreement (operation : SourceOperation Ω n)
    {left right : RawDiagramSource a s Ω n I} (same : ExecutionAgreement a s Ω n I left right) :
    ResultAgreement a s Ω n I (execute a s Ω n I operation left) (execute a s Ω n I operation right) := by
  cases operation with
  | old operation =>
      simp only [execute, ← same.oldSource]
      cases result : AASCKleinGordon.OperationalSR.networkOperation a s Ω n operation left.old with
      | none => trivial
      | some next => exact ⟨rfl,same.coefficients,same.original,same.current,same.nativeFailure⟩
  | native word =>
      have guard := actual_native_guard_square a s Ω n I same word
      have gate := actual_native_gate_square a s Ω n I same
      by_cases positive : NativeUseGate a left.native ∧ NativeGuard a left.native word
      · have other : NativeUseGate a right.native ∧ NativeGuard a right.native word :=
          ⟨gate.mp positive.1,guard.mp positive.2⟩
        simp only [execute,if_pos positive,if_pos other,ResultAgreement]
        refine ⟨same.oldSource,same.coefficients,same.original,?_,?_⟩
        · change run a (left.native.program ++ word) left.native.original =
            run a (right.native.program ++ word) right.native.original
          rw [run_append,run_append]
          exact congrArg (run a word) same.current
        · exact ((native_gate_append_square a _ _).mpr positive).2.trans
            ((native_gate_append_square a _ _).mpr other).2.symm
      · have other : ¬(NativeUseGate a right.native ∧ NativeGuard a right.native word) := by
          intro admitted
          exact positive ⟨gate.mpr admitted.1,guard.mpr admitted.2⟩
        simp only [execute,if_neg positive,if_neg other,ResultAgreement]
  | varyMetric K =>
      by_cases positive : left.old.data.metric.val + K ∈ wickOriginalMetricNeighborhood Ω
      · have other : right.old.data.metric.val + K ∈ wickOriginalMetricNeighborhood Ω := by
          simpa only [← same.oldSource] using positive
        simp only [execute,dif_pos positive,dif_pos other,ResultAgreement]
        refine ⟨?_,same.coefficients,same.original,same.current,same.nativeFailure⟩
        simp only [same.oldSource]
      · have other : ¬ right.old.data.metric.val + K ∈ wickOriginalMetricNeighborhood Ω := by
          simpa only [← same.oldSource] using positive
        simp only [execute,dif_neg positive,dif_neg other,ResultAgreement]

theorem actual_all_mixed_word_agreement (word : List (SourceOperation Ω n))
    {left right : RawDiagramSource a s Ω n I} (same : ExecutionAgreement a s Ω n I left right) :
    ResultAgreement a s Ω n I (runWord a s Ω n I word left) (runWord a s Ω n I word right) ∧
      sourceFirstFailure a s Ω n I word left = sourceFirstFailure a s Ω n I word right := by
  induction word generalizing left right with
  | nil => exact ⟨same,rfl⟩
  | cons operation rest ih =>
      have step := actual_step_agreement a s Ω n I operation same
      cases one : execute a s Ω n I operation left with
      | none =>
          cases two : execute a s Ω n I operation right with
          | none => simp [runWord,sourceFirstFailure,one,two,ResultAgreement]
          | some target => simp [one,two,ResultAgreement] at step
      | some next =>
          cases two : execute a s Ω n I operation right with
          | none => simp [one,two,ResultAgreement] at step
          | some target =>
              have nextSame : ExecutionAgreement a s Ω n I next target := by
                simpa only [one,two,ResultAgreement] using step
              have later := ih nextSame
              simpa only [runWord,sourceFirstFailure,one,two,Option.bind_some] using
                And.intro later.1 (congrArg (Option.map Nat.succ) later.2)

theorem actual_all_mixed_word_domain_square (word : List (SourceOperation Ω n))
    {left right : RawDiagramSource a s Ω n I} (same : ExecutionAgreement a s Ω n I left right) :
    (runWord a s Ω n I word left).isSome = (runWord a s Ω n I word right).isSome := by
  have result := (actual_all_mixed_word_agreement a s Ω n I word same).1
  cases one : runWord a s Ω n I word left <;>
    cases two : runWord a s Ω n I word right <;> simp_all [ResultAgreement]

theorem actual_corrected_source_agreement (Y : ChargedSM.YukawaParameters I) :
    ExecutionAgreement a s Ω n I (restoredSource a s Ω n I Y) (preparedRawSource a s Ω n I Y) := by
  refine ⟨rfl,rfl,rfl,restored_actual_native_state a s Ω n I Y,?_⟩
  change failureReadout a (restoredSource a s Ω n I Y).native = none
  exact (actual_restored_native_gate a mode SSMOriginalSourceConcretePreparedWitness.mode_nonzero).2

theorem actual_joint_operational_restoration (Y : ChargedSM.YukawaParameters I)
    (word : List (SourceOperation Ω n)) :
    (runWord a s Ω n I word (restoredSource a s Ω n I Y)).isSome =
      (runWord a s Ω n I word (preparedRawSource a s Ω n I Y)).isSome ∧
    sourceFirstFailure a s Ω n I word (restoredSource a s Ω n I Y) =
      sourceFirstFailure a s Ω n I word (preparedRawSource a s Ω n I Y) :=
  ⟨actual_all_mixed_word_domain_square a s Ω n I word (actual_corrected_source_agreement a s Ω n I Y),
    (actual_all_mixed_word_agreement a s Ω n I word (actual_corrected_source_agreement a s Ω n I Y)).2⟩

end SSMOriginalReceivingR2WholeOperationalRestoration
