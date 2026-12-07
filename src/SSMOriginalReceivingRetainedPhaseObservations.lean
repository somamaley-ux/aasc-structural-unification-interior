import SSMOriginalReceivingRetainedPhaseInterpreter

/-! Every complete original old/native/metric/charged/potential context is
received by the enriched interpreter, without restricting its original domain.
This uses the actual source left inverse and actual program square; no desired
readback/preservation field is provided. Added phase/response questions are not
silently identified with the inherited original physical probe envelope. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingRetainedPhaseObservations
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingRetainedPhaseInterpreter
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

theorem actual_original_complete_context_square (law : LocalLaw.LocalLawParameters)
    (u : FockHilbert a) (x : RawDiagramSource a s Ω n I)
    (ops : List (SourceOperation Ω n)) (question : SourceContext Ω n I) :
    (SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n (Cargo I)
      (word a Ω n ops) (embed a s Ω n I u x)).map
        (fun endpoint => completeObserve a s Ω n I law (project a s Ω n I endpoint) question) =
      (runWord a s Ω n I ops x).map (fun endpoint => completeObserve a s Ω n I law endpoint question) := by
  rw [actual_all_original_programs_execution_square]
  simp only [Option.map_map,Function.comp_def,actual_whole_original_source_readback]

theorem actual_all_original_future_contexts_square (law : LocalLaw.LocalLawParameters)
    (u : FockHilbert a) (h : MixedHistory a s Ω n I)
    (future : List (SourceOperation Ω n)) (question : SourceContext Ω n I) :
    (SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n (Cargo I)
      ((history a s Ω n I u h).program ++ word a Ω n future)
      (history a s Ω n I u h).original).map
        (fun endpoint => completeObserve a s Ω n I law (project a s Ω n I endpoint) question) =
      (SSMOriginalReceivingWholeContexts.profile a s Ω n I law h).observations future question := by
  change (SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n (Cargo I)
    (word a Ω n h.program ++ word a Ω n future) (embed a s Ω n I u h.original)).map _ = _
  simp only [word]
  rw [←List.map_append]
  exact actual_original_complete_context_square a s Ω n I law u h.original (h.program ++ future) question

theorem actual_original_execution_domain_reflected
    (u : FockHilbert a) (x : RawDiagramSource a s Ω n I) (ops : List (SourceOperation Ω n)) :
    (SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n (Cargo I)
      (word a Ω n ops) (embed a s Ω n I u x)).isSome = (runWord a s Ω n I ops x).isSome := by
  rw [actual_all_original_programs_execution_square]
  cases runWord a s Ω n I ops x <;> rfl

end SSMOriginalReceivingRetainedPhaseObservations
