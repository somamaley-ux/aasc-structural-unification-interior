import SSMOriginalReceivingR1PhaseFailureClosure
import SSMOriginalReceivingR1PhasePositiveSource
import SSMOriginalReceivingRetainedPhaseObservations

/-! Explicit sufficient receiving of physical R1 Def2.5 M1--M4 and Def2.6,
PDF7 (version DOI20119796). These predicates expose computed gate/chart,
actual partial execution/composition, actual role reader and no-repair duties;
none is a source input or an opaque physical-admission certificate.
The positive instance uses the ORIGINAL prepared native annihilation contrast,
received by112, not a downstream metric/group or a newly declared phase probe.
This is a concrete functional R1 realization component. It is not automatic
R2--R12, A1--A6, original all-neutral-probe/PSM, or canonical SM admission. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingR1MinimalRealization
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingRawResponseGrammar (RawSource)
open SSMOriginalReceivingWeylPartialPhaseUse (Operation run)
open SSMOriginalReceivingPhaseHistories
open SSMOriginalReceivingR1PhaseRoleMember (reader continueOutput RoleContrast)
open SSMOriginalReceivingRetainedPhaseInterpreter (embed word Cargo)
attribute [local instance] Classical.propDecidable
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)

theorem actual_phase_step_preserves_original_gate (op : Operation a Ω n)
    (x y : RawSource a s Ω n (FockHilbert a) M)
    (positive : SSMOriginalReceivingRawResponseGrammar.gate a s Ω n (FockHilbert a) M x)
    (success : SSMOriginalReceivingWeylPartialPhaseUse.execute a s Ω n M op x = some y) :
    SSMOriginalReceivingRawResponseGrammar.gate a s Ω n (FockHilbert a) M y := by
  cases op with
  | original old =>
      exact SSMOriginalReceivingRawResponseGrammar.actual_response_step_preserves_gate
        a s Ω n (FockHilbert a) M old x y positive success
  | phase g h =>
      simp only [SSMOriginalReceivingWeylPartialPhaseUse.execute] at success
      cases result : SSMOriginalReceivingWeylPartialPhaseUse.phaseUse a s Ω n M g h x with
      | none =>
          simp only [result,Option.map_none] at success
          cases success
      | some value =>
          simp only [result,Option.map_some,Option.some.injEq] at success
          subst y
          exact positive

theorem actual_phase_run_preserves_original_gate (program : List (Operation a Ω n))
    (x y : RawSource a s Ω n (FockHilbert a) M)
    (positive : SSMOriginalReceivingRawResponseGrammar.gate a s Ω n (FockHilbert a) M x)
    (success : run a s Ω n M program x = some y) :
    SSMOriginalReceivingRawResponseGrammar.gate a s Ω n (FockHilbert a) M y := by
  induction program generalizing x with
  | nil => cases success; exact positive
  | cons op rest ih =>
      cases result : SSMOriginalReceivingWeylPartialPhaseUse.execute a s Ω n M op x with
      | none =>
          simp only [run,result,Option.bind_none] at success
          cases success
      | some next =>
          simp only [run,result,Option.bind_some] at success
          exact ih next (actual_phase_step_preserves_original_gate a s Ω n M op x next positive result) success

def status (x : RawSource a s Ω n (FockHilbert a) M) (program : List (Operation a Ω n)) : Prop :=
  historyGate a s Ω n M ⟨x,program⟩

/-- M1: the computed original gate is stable under the actual chart action. -/
def StableGate (x : RawSource a s Ω n (FockHilbert a) M) : Prop :=
  (∀ (E : FockHilbert a ≃ₗ[ℂ] FockHilbert a) program,
    historyGate a s Ω n M (SSMOriginalReceivingPhaseChartReception.history a s Ω n M E ⟨x,program⟩) ↔
      status a s Ω n M x program) ∧
  (∀ program endpoint, SSMOriginalReceivingRawResponseGrammar.gate a s Ω n (FockHilbert a) M x →
    run a s Ω n M program x = some endpoint →
      SSMOriginalReceivingRawResponseGrammar.gate a s Ω n (FockHilbert a) M endpoint)

/-- M2: licensed continuation has actual endpoints and the literal bind law. -/
def InternalContinuation (x : RawSource a s Ω n (FockHilbert a) M) : Prop :=
  (∀ program, status a s Ω n M x program → ∃ endpoint, run a s Ω n M program x = some endpoint) ∧
  (∀ first second, run a s Ω n M (first ++ second) x =
    (run a s Ω n M first x).bind (run a s Ω n M second))

/-- M3: a computed standing/failure role, not supplied decoding agreement. -/
def ConsequenceInterface (x : RawSource a s Ω n (FockHilbert a) M) : Prop :=
  (∀ program, reader a s Ω n M x program (.qualification []) = true ↔ status a s Ω n M x program) ∧
  (∀ program extra, reader a s Ω n M x (program ++ extra) =
    continueOutput a Ω n extra (reader a s Ω n M x program)) ∧
  (∀ one two, reader a s Ω n M x one ≠ reader a s Ω n M x two ↔ RoleContrast a s Ω n M x one two)

/-- M4: EVERY original failed history remains failed, not only stored FF. -/
def FailClosed (x : RawSource a s Ω n (FockHilbert a) M) : Prop :=
  ∀ program extra, ¬status a s Ω n M x program → ¬status a s Ω n M x (program ++ extra)

def MinimalRealizationDuties (x : RawSource a s Ω n (FockHilbert a) M) : Prop :=
  StableGate a s Ω n M x ∧ InternalContinuation a s Ω n M x ∧
    ConsequenceInterface a s Ω n M x ∧ FailClosed a s Ω n M x

theorem actual_original_R1_minimal_realization_duties (x : RawSource a s Ω n (FockHilbert a) M) :
    MinimalRealizationDuties a s Ω n M x := by
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · constructor
    · intro E program
      exact SSMOriginalReceivingPhaseChartReception.actual_original_history_status_square a s Ω n M E ⟨x,program⟩
    · intro program endpoint positive success
      exact actual_phase_run_preserves_original_gate a s Ω n M program x endpoint positive success
  · intro program positive
    exact (actual_no_failure_iff_endpoint a s Ω n M program x).mp positive.2
  · intro first second
    exact actual_run_append a s Ω n M first second x
  · intro program
    simp only [SSMOriginalReceivingR1PhaseRoleMember.reader,List.append_nil,decide_eq_true_eq,status]
  · exact SSMOriginalReceivingR1PhaseRoleMember.actual_reader_continuation a s Ω n M x
  · exact SSMOriginalReceivingR1PhaseRoleMember.actual_every_output_distinction_has_original_role_witness a s Ω n M x
  · intro program extra failed
    exact SSMOriginalReceivingR1PhaseFailureClosure.actual_every_failed_original_status_is_irreversible
      a s Ω n M ⟨x,program⟩ failed extra

/-- Def2.6 sufficient positive carrying: BOTH histories are admitted, while
an actual lawful future use is retained before and fails after the operation. -/
def RealizedPersistence (x : RawSource a s Ω n (FockHilbert a) M) : Prop :=
  MinimalRealizationDuties a s Ω n M x ∧ ∃ program future,
    status a s Ω n M x [] ∧ status a s Ω n M x program ∧
      status a s Ω n M x future ∧ ¬status a s Ω n M x (program ++ future)

variable (I : Type) [Fintype I]

theorem actual_prepared_ORIGINAL_source_carries_R1_persistence
    (Y : ChargedSM.YukawaParameters I) (u : FockHilbert a) :
    RealizedPersistence a s Ω n (Cargo I)
      (embed a s Ω n I u (preparedRawSource a s Ω n I Y)) := by
  let original := preparedRawSource a s Ω n I Y
  let disturbance := SSMOriginalReceivingWholeRestoration.disturbanceWord Ω n
  have actual := SSMOriginalReceivingWholeParticipation.actual_whole_positive_role_contrast a s Ω n I Y
  have beforeFuture : historyGate a s Ω n I ⟨original,disturbance⟩ :=
    (SSMOriginalReceivingWholeContexts.actual_qualification_iff a s Ω n I _ disturbance).mp actual.2.2.1
  have afterFuture : ¬historyGate a s Ω n I ⟨original,disturbance ++ disturbance⟩ := by
    intro positive
    apply actual.2.2.2
    exact (SSMOriginalReceivingWholeContexts.actual_qualification_iff a s Ω n I _ disturbance).mpr positive
  have receive (program : List (SourceOperation Ω n)) :
      status a s Ω n (Cargo I) (embed a s Ω n I u original) (word a Ω n program) ↔
        historyGate a s Ω n I ⟨original,program⟩ :=
    SSMOriginalReceivingRetainedPhaseInterpreter.actual_original_history_gate_square a s Ω n I u ⟨original,program⟩
  refine ⟨actual_original_R1_minimal_realization_duties a s Ω n (Cargo I) _,
    word a Ω n disturbance,word a Ω n disturbance,?_,?_,?_,?_⟩
  · exact (receive []).mpr actual.1
  · exact (receive disturbance).mpr actual.2.1
  · exact (receive disturbance).mpr beforeFuture
  · have received := not_congr (receive (disturbance ++ disturbance))
    simpa only [word,List.map_append] using received.mpr afterFuture

theorem actual_realized_persistence_forces_role_reader_noncollapse
    (x : RawSource a s Ω n (FockHilbert a) M) (realized : RealizedPersistence a s Ω n M x) :
    ∃ one two, reader a s Ω n M x one ≠ reader a s Ω n M x two := by
  rcases realized.2 with ⟨program,future,_,_,before,after⟩
  refine ⟨[],program,?_⟩
  intro collapsed
  have atFuture := congrFun collapsed (.qualification future)
  have good : reader a s Ω n M x [] (.qualification future) = true := by
    simpa only [SSMOriginalReceivingR1PhaseRoleMember.reader,List.nil_append,decide_eq_true_eq] using before
  have bad : reader a s Ω n M x program (.qualification future) ≠ true := by
    intro positive
    apply after
    change decide (historyGate a s Ω n M ⟨x,program ++ future⟩) = true at positive
    exact of_decide_eq_true positive
  exact bad (atFuture.symm.trans good)

end SSMOriginalReceivingR1MinimalRealization
