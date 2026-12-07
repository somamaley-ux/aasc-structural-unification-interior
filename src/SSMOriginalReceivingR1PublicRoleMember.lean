import SSMOriginalReceivingR1FixedSourceReconstruction

/-! Stronger receiving of physical R1 Def4.3's standing/failure OUTPUT role
on the SAME fixed whole original source. No SourceInternal, agreement,
preservation or admission certificate is an input. The canonical question
reader is tied to actual public Kernel Standing and actual first failures.
Every distinction has a same-word original role witness. Continuation has
an actual deterministic output action, not merely source-witnessed edges.
Full retained-profile quotient invariance and exact fail-closed occurrence
retention are derived. This is a sufficient standing/failure component;
identifying its specified operation/test domain with the broader original
physical site, carrier/particle/bounded roles remains a receiving duty.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingR1PublicRoleMember
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open AASC.KernelReference
attribute [local instance] Classical.propDecidable

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

abbrev Program := SSMOriginalReceivingWholeContexts.Word Ω n
abbrev RoleQuestion := SSMOriginalReceivingR1FixedSourceReconstruction.Question Ω n
abbrev Output := RoleQuestion Ω n → Bool

def reader (original : RawDiagramSource a s Ω n I) : Program Ω n → Output Ω n :=
  SSMOriginalReceivingR1FixedSourceReconstruction.answer a s Ω n I original

def originalStanding (original : RawDiagramSource a s Ω n I)
    (program word : Program Ω n) : Prop :=
  (ObjecthoodNecessity.canonicalRegime
    (SSMOriginalReceivingWholeContexts.useIncidence a s Ω n I)).Standing
      ((⟨original,program⟩ : MixedHistory a s Ω n I),word)

theorem actual_qualification_is_original_public_standing
    (original : RawDiagramSource a s Ω n I) (program word : Program Ω n) :
    reader a s Ω n I original program (.qualification word) = true ↔
      originalStanding a s Ω n I original program word := by
  change decide (historyGate a s Ω n I ⟨original,program ++ word⟩) = true ↔ _
  rw [decide_eq_true_eq]
  exact (SSMOriginalReceivingWholeContexts.actual_public_standing_iff
    a s Ω n I ⟨original,program⟩ word).symm

theorem actual_failure_question_is_original_occurrence
    (original : RawDiagramSource a s Ω n I) (program word : Program Ω n) (claimed : Option Nat) :
    reader a s Ω n I original program (.failure word claimed) = true ↔
      sourceFirstFailure a s Ω n I (program ++ word) original = claimed := by
  simp [reader,SSMOriginalReceivingR1FixedSourceReconstruction.answer]

def OriginalRoleContrast (original : RawDiagramSource a s Ω n I)
    (one two : Program Ω n) : Prop :=
  (∃ word, ¬(originalStanding a s Ω n I original one word ↔
      originalStanding a s Ω n I original two word)) ∨
  (∃ word, sourceFirstFailure a s Ω n I (one ++ word) original ≠
      sourceFirstFailure a s Ω n I (two ++ word) original)

theorem actual_reader_distinction_iff_original_role_contrast
    (original : RawDiagramSource a s Ω n I) (one two : Program Ω n) :
    reader a s Ω n I original one ≠ reader a s Ω n I original two ↔
      OriginalRoleContrast a s Ω n I original one two := by
  constructor
  · intro different
    by_contra noContrast
    apply different
    funext question
    cases question with
    | qualification word =>
        apply Bool.eq_iff_iff.mpr
        rw [actual_qualification_is_original_public_standing,
          actual_qualification_is_original_public_standing]
        by_contra contrast
        exact noContrast (Or.inl ⟨word,contrast⟩)
    | failure word claimed =>
        have same : sourceFirstFailure a s Ω n I (one ++ word) original =
            sourceFirstFailure a s Ω n I (two ++ word) original := by
          by_contra contrast
          exact noContrast (Or.inr ⟨word,contrast⟩)
        simp only [reader,SSMOriginalReceivingR1FixedSourceReconstruction.answer,same]
  · intro contrast same
    rcases contrast with ⟨word,different⟩ | ⟨word,different⟩
    · apply different
      rw [← actual_qualification_is_original_public_standing,
        ← actual_qualification_is_original_public_standing,same]
    · have atClaim := congrFun same
        (.failure word (sourceFirstFailure a s Ω n I (one ++ word) original))
      have good := (actual_failure_question_is_original_occurrence
        a s Ω n I original one word _).mpr rfl
      have other := (actual_failure_question_is_original_occurrence
        a s Ω n I original two word _).mp (atClaim.symm.trans good)
      exact different other.symm

def continueOutput (word : Program Ω n) (output : Output Ω n) : Output Ω n :=
  fun question => output (SSMOriginalReceivingR1FixedSourceReconstruction.shiftQuestion Ω n word question)

theorem actual_output_action_identity (output : Output Ω n) :
    continueOutput Ω n [] output = output := by
  funext question
  cases question <;> rfl

theorem actual_output_action_composition (first second : Program Ω n) (output : Output Ω n) :
    continueOutput Ω n second (continueOutput Ω n first output) =
      continueOutput Ω n (first ++ second) output := by
  funext question
  cases question <;> simp [continueOutput,
    SSMOriginalReceivingR1FixedSourceReconstruction.shiftQuestion,List.append_assoc]

theorem actual_reader_has_deterministic_continuation
    (original : RawDiagramSource a s Ω n I) (program word : Program Ω n) :
    reader a s Ω n I original (program ++ word) =
      continueOutput Ω n word (reader a s Ω n I original program) := by
  funext question
  exact SSMOriginalReceivingR1FixedSourceReconstruction.actual_answer_composition
    a s Ω n I original program word question

theorem actual_reader_fibres_are_continuation_congruent
    (original : RawDiagramSource a s Ω n I) (one two word : Program Ω n)
    (same : reader a s Ω n I original one = reader a s Ω n I original two) :
    reader a s Ω n I original (one ++ word) = reader a s Ω n I original (two ++ word) := by
  rw [actual_reader_has_deterministic_continuation,actual_reader_has_deterministic_continuation,same]

theorem actual_complete_source_profile_preserves_reader
    (law : LocalLaw.LocalLawParameters) (original : RawDiagramSource a s Ω n I)
    (one two : Program Ω n)
    (same : SSMOriginalReceivingWholeContexts.profile a s Ω n I law ⟨original,one⟩ =
      SSMOriginalReceivingWholeContexts.profile a s Ω n I law ⟨original,two⟩) :
    reader a s Ω n I original one = reader a s Ω n I original two := by
  funext question
  cases question with
  | qualification word =>
      have actual := congrArg (fun profile : SSMOriginalReceivingWholeContexts.ContextProfile a s Ω n I =>
        profile.qualification word) same
      change historyGate a s Ω n I ⟨original,one ++ word⟩ =
        historyGate a s Ω n I ⟨original,two ++ word⟩ at actual
      exact congrArg (fun truth : Prop => decide truth) actual
  | failure word claimed =>
      have actual := congrArg (fun profile : SSMOriginalReceivingWholeContexts.ContextProfile a s Ω n I =>
        profile.firstFailure word) same
      change sourceFirstFailure a s Ω n I (one ++ word) original =
        sourceFirstFailure a s Ω n I (two ++ word) original at actual
      exact congrArg (fun occurrence : Option Nat => decide (occurrence = claimed)) actual

theorem actual_failed_original_act_is_not_relicensed
    (original : RawDiagramSource a s Ω n I) (program extra : Program Ω n)
    (index : Nat) (failed : sourceFirstFailure a s Ω n I program original = some index) :
    reader a s Ω n I original (program ++ extra) (.failure [] (some index)) = true ∧
    reader a s Ω n I original (program ++ extra) (.qualification []) ≠ true := by
  have retained := mixed_original_failure_never_repaired a s Ω n I ⟨original,program⟩ index failed extra
  constructor
  · apply (actual_failure_question_is_original_occurrence a s Ω n I original (program ++ extra) [] _).mpr
    simpa only [List.append_nil] using retained.1
  · intro repaired
    apply retained.2
    exact (SSMOriginalReceivingR1FixedSourceReconstruction.actual_gate_readback
      a s Ω n I original (program ++ extra)).mp repaired

theorem actual_public_role_reader_satisfies_existing_seven_clauses
    (original : RawDiagramSource a s Ω n I) :
    SSMOriginalReceivingR1FixedSourceReconstruction.ConstrainedReader a s Ω n I original
      (reader a s Ω n I original) :=
  SSMOriginalReceivingR1FixedSourceReconstruction.canonical_original_reader_is_constrained a s Ω n I original

theorem actual_positive_prepared_histories_have_public_role_contrast
    (Y : ChargedSM.YukawaParameters I) :
    historyGate a s Ω n I (preparedMixedHistory a s Ω n I Y) ∧
    historyGate a s Ω n I (SSMOriginalReceivingWholeRestoration.disturbedHistory a s Ω n I Y) ∧
    OriginalRoleContrast a s Ω n I (preparedRawSource a s Ω n I Y) []
      (SSMOriginalReceivingWholeRestoration.disturbanceWord Ω n) := by
  have actual := SSMOriginalReceivingWholeParticipation.actual_whole_positive_role_contrast a s Ω n I Y
  refine ⟨actual.1,actual.2.1,Or.inl ⟨SSMOriginalReceivingWholeRestoration.disturbanceWord Ω n,?_⟩⟩
  intro collapsed
  have before : originalStanding a s Ω n I (preparedRawSource a s Ω n I Y) []
      (SSMOriginalReceivingWholeRestoration.disturbanceWord Ω n) :=
    (ObjecthoodNecessity.canonical_standing_iff_original_qualification
      (SSMOriginalReceivingWholeContexts.useIncidence a s Ω n I) _ _).mpr actual.2.2.1
  have after := collapsed.mp before
  exact actual.2.2.2 ((ObjecthoodNecessity.canonical_standing_iff_original_qualification
    (SSMOriginalReceivingWholeContexts.useIncidence a s Ω n I) _ _).mp after)

theorem actual_positive_prepared_reader_noncollapse (Y : ChargedSM.YukawaParameters I) :
    reader a s Ω n I (preparedRawSource a s Ω n I Y) [] ≠
      reader a s Ω n I (preparedRawSource a s Ω n I Y)
        (SSMOriginalReceivingWholeRestoration.disturbanceWord Ω n) :=
  (actual_reader_distinction_iff_original_role_contrast a s Ω n I _ _ _).mpr
    (actual_positive_prepared_histories_have_public_role_contrast a s Ω n I Y).2.2

end SSMOriginalReceivingR1PublicRoleMember
