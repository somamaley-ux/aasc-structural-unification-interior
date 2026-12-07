import SSMOriginalReceivingPhaseHistories
import SSMOriginalReceivingWholeContexts

/-! Forward map of every actual old/native/metric source operation into the
EXISTING enriched grammar. Native preparation/history, old source and the raw
law coefficients are retained with an actual left inverse. The new response
is an explicit raw operand, not an admission or role certificate. Run, domain,
exact failure, whole original context readouts and public standing squares
are proved. This restricted subgrammar theorem does not assert every added
response/phase probe belongs to the original physical FD/PSM envelope. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingRetainedPhaseInterpreter
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingRawResponseGrammar (RawSource fromRetained baseStep)
open SSMOriginalReceivingWeylPartialPhaseUse (Operation)
attribute [local instance] Classical.propDecidable
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

abbrev Cargo := ChargedSM.YukawaParameters I
abbrev EnrichedSource := RawSource a s Ω n (FockHilbert a) (Cargo I)

def embed (u : FockHilbert a) (x : RawDiagramSource a s Ω n I) : EnrichedSource a s Ω n I :=
  ⟨fromRetained a s Ω n x,x.coefficients,u⟩

def project (x : EnrichedSource a s Ω n I) : RawDiagramSource a s Ω n I :=
  ⟨x.base.native,x.base.old,x.retained⟩

theorem actual_whole_original_source_readback (u : FockHilbert a)
    (x : RawDiagramSource a s Ω n I) : project a s Ω n I (embed a s Ω n I u x) = x := rfl

theorem actual_original_source_embedding_injective (u : FockHilbert a) :
    Function.Injective (embed a s Ω n I u) := by
  intro x y equal
  have readback := congrArg (project a s Ω n I) equal
  exact readback

def primitive (op : SourceOperation Ω n) : Operation a Ω n := .original (.legacy op)
def word (ops : List (SourceOperation Ω n)) : List (Operation a Ω n) := ops.map (primitive a Ω n)

theorem actual_original_primitive_execution_square (op : SourceOperation Ω n)
    (u : FockHilbert a) (x : RawDiagramSource a s Ω n I) :
    SSMOriginalReceivingWeylPartialPhaseUse.execute a s Ω n (Cargo I)
      (primitive a Ω n op) (embed a s Ω n I u x) =
      (execute a s Ω n I op x).map (embed a s Ω n I u) := by
  simp only [primitive,SSMOriginalReceivingWeylPartialPhaseUse.execute,
    SSMOriginalReceivingRawResponseGrammar.execute,embed]
  rw [SSMOriginalReceivingRawResponseGrammar.actual_original_primitive_square]
  cases result : execute a s Ω n I op x with
  | none => rfl
  | some y =>
      simp only [Option.map_some]
      have coefficients := every_operation_preserves_coefficients a s Ω n I op x y result
      simp only [embed,coefficients]

theorem actual_all_original_programs_execution_square (ops : List (SourceOperation Ω n))
    (u : FockHilbert a) (x : RawDiagramSource a s Ω n I) :
    SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n (Cargo I)
      (word a Ω n ops) (embed a s Ω n I u x) =
      (runWord a s Ω n I ops x).map (embed a s Ω n I u) := by
  induction ops generalizing x with
  | nil => rfl
  | cons op rest ih =>
      simp only [word,List.map_cons,SSMOriginalReceivingWeylPartialPhaseUse.run,runWord]
      rw [actual_original_primitive_execution_square]
      cases result : execute a s Ω n I op x with
      | none => rfl
      | some y => exact ih y

theorem actual_all_original_first_failures_exact (ops : List (SourceOperation Ω n))
    (u : FockHilbert a) (x : RawDiagramSource a s Ω n I) :
    SSMOriginalReceivingWeylPartialPhaseUse.firstFailure a s Ω n (Cargo I)
      (word a Ω n ops) (embed a s Ω n I u x) = sourceFirstFailure a s Ω n I ops x := by
  induction ops generalizing x with
  | nil => rfl
  | cons op rest ih =>
      simp only [word,List.map_cons,SSMOriginalReceivingWeylPartialPhaseUse.firstFailure,sourceFirstFailure]
      rw [actual_original_primitive_execution_square]
      cases result : execute a s Ω n I op x with
      | none => rfl
      | some y => exact congrArg (Option.map Nat.succ) (ih y)

def history (u : FockHilbert a) (h : MixedHistory a s Ω n I) :
    SSMOriginalReceivingPhaseHistories.History a s Ω n (Cargo I) :=
  ⟨embed a s Ω n I u h.original,word a Ω n h.program⟩

theorem actual_original_history_gate_square (u : FockHilbert a) (h : MixedHistory a s Ω n I) :
    SSMOriginalReceivingPhaseHistories.historyGate a s Ω n (Cargo I) (history a s Ω n I u h) ↔
      historyGate a s Ω n I h := by
  change (sourceGate a s Ω n I h.original ∧
    SSMOriginalReceivingWeylPartialPhaseUse.firstFailure a s Ω n (Cargo I)
      (word a Ω n h.program) (embed a s Ω n I u h.original) = none) ↔ _
  rw [actual_all_original_first_failures_exact]
  rfl

theorem actual_original_history_append_square (u : FockHilbert a)
    (h : MixedHistory a s Ω n I) (ops : List (SourceOperation Ω n)) :
    history a s Ω n I u (appendHistory a s Ω n I h ops) =
      SSMOriginalReceivingPhaseHistories.append a s Ω n (Cargo I)
        (history a s Ω n I u h) (word a Ω n ops) := by
  simp only [history,word,appendHistory,SSMOriginalReceivingPhaseHistories.append,List.map_append]

theorem actual_original_public_standing_square (u : FockHilbert a)
    (h : MixedHistory a s Ω n I) (ops : List (SourceOperation Ω n)) :
    (AASC.KernelReference.ObjecthoodNecessity.canonicalRegime
      (SSMOriginalReceivingPhaseHistories.useIncidence a s Ω n (Cargo I))).Standing
      (history a s Ω n I u h,word a Ω n ops) ↔
    (AASC.KernelReference.ObjecthoodNecessity.canonicalRegime
      (SSMOriginalReceivingWholeContexts.useIncidence a s Ω n I)).Standing (h,ops) := by
  rw [SSMOriginalReceivingPhaseHistories.actual_public_standing_iff,
    ←actual_original_history_append_square,actual_original_history_gate_square,
    SSMOriginalReceivingWholeContexts.actual_public_standing_iff]

end SSMOriginalReceivingRetainedPhaseInterpreter
