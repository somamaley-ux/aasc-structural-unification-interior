import SSMOriginalReceivingR3HistoryBoundary

/-! Constructed partial comparison carrier over the actual history-role loci.
Witnesses are successful same-original finite programs; prefix boundary roles
are derived, rather than supplied as a preservation certificate. The compared
role is the set of actual boundary profiles visited by the program, deliberately
forgetting order/multiplicity at THIS comparison port. Whole ordered histories
remain separate. Matched composition has exact union readback and descends to
the comparison quotient. No scalarization, distance, topology, nondegenerate
metric, full physical CompWit identification or unique metric is inferred. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingR4HistoryComparison
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open SSMOriginalReceivingRawResponseGrammar (RawSource)
open SSMOriginalReceivingR1PhaseRoleMember
open SSMOriginalReceivingR3HistoryBoundary
attribute [local instance] Classical.propDecidable
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)

structure Witness (x : RawSource a s Ω n (FockHilbert a) M) (first last : Locus a s Ω n M x) where
  word : Program a Ω n
  target : last = continueLocus a s Ω n M x word first
  admitted : positive a s Ω n M x last

theorem actual_positive_history_prefix
    (x : RawSource a s Ω n (FockHilbert a) M) (first : Locus a s Ω n M x)
    (one two : Program a Ω n)
    (admitted : positive a s Ω n M x (continueLocus a s Ω n M x (one ++ two) first)) :
    positive a s Ω n M x (continueLocus a s Ω n M x one first) := by
  induction first using Quotient.inductionOn with
  | h program =>
      change decide (SSMOriginalReceivingPhaseHistories.historyGate a s Ω n M ⟨x,(program ++ one) ++ []⟩) = true
      have whole : SSMOriginalReceivingPhaseHistories.historyGate a s Ω n M ⟨x,program ++ (one ++ two)⟩ := by
        change decide (SSMOriginalReceivingPhaseHistories.historyGate a s Ω n M ⟨x,(program ++ (one ++ two)) ++ []⟩) = true at admitted
        exact of_decide_eq_true (by simpa only [List.append_nil] using admitted)
      have priorGate := SSMOriginalReceivingR1PhaseFailureClosure.actual_enriched_history_gate_is_prefix_closed
        a s Ω n M (⟨x,program ++ one⟩ : SSMOriginalReceivingPhaseHistories.History a s Ω n M) two
        (by simpa only [SSMOriginalReceivingPhaseHistories.append,List.append_assoc] using whole)
      simpa only [decide_eq_true_eq,List.append_nil] using priorGate

theorem actual_witness_source_positive
    (x : RawSource a s Ω n (FockHilbert a) M) {first last : Locus a s Ω n M x}
    (w : Witness a s Ω n M x first last) : positive a s Ω n M x first := by
  have admitted : positive a s Ω n M x (continueLocus a s Ω n M x ([] ++ w.word) first) :=
    w.target ▸ w.admitted
  have priorGate := actual_positive_history_prefix a s Ω n M x first [] w.word admitted
  simpa only [actual_locus_continuation_identity] using priorGate

theorem actual_successful_word_has_role_path
    (x : RawSource a s Ω n (FockHilbert a) M) (first : Locus a s Ω n M x)
    (word : Program a Ω n)
    (admitted : positive a s Ω n M x (continueLocus a s Ω n M x word first)) :
    SSMOriginalReceivingR3HistoryBoundary.Path a s Ω n M x first (continueLocus a s Ω n M x word first) := by
  induction word generalizing first with
  | nil =>
      rw [actual_locus_continuation_identity] at admitted ⊢
      exact SSMOriginalReceivingR3HistoryBoundary.Path.refl _ admitted
  | cons op rest ih =>
      have middlePositive := actual_positive_history_prefix a s Ω n M x first [op] rest admitted
      have firstPositive := actual_positive_history_prefix a s Ω n M x first [] [op] middlePositive
      rw [actual_locus_continuation_identity] at firstPositive
      have one : SSMOriginalReceivingR3HistoryBoundary.Path a s Ω n M x first
          (continueLocus a s Ω n M x [op] first) := by
        by_cases same : first = continueLocus a s Ω n M x [op] first
        · exact same ▸ SSMOriginalReceivingR3HistoryBoundary.Path.refl _ firstPositive
        · exact SSMOriginalReceivingR3HistoryBoundary.Path.snoc
            (SSMOriginalReceivingR3HistoryBoundary.Path.refl _ firstPositive)
            ⟨[op],rfl,middlePositive,same⟩
      have action := actual_locus_continuation_composition a s Ω n M x [op] rest first
      have lastPositive : positive a s Ω n M x
          (continueLocus a s Ω n M x rest (continueLocus a s Ω n M x [op] first)) := by
        rw [action]
        exact admitted
      have later := ih (continueLocus a s Ω n M x [op] first) lastPositive
      simpa only [action,List.cons_append,List.nil_append] using
        actual_path_matched_composition a s Ω n M x one later

def identity (x : RawSource a s Ω n (FockHilbert a) M) (first : Locus a s Ω n M x)
    (admitted : positive a s Ω n M x first) : Witness a s Ω n M x first first :=
  ⟨[],(actual_locus_continuation_identity a s Ω n M x first).symm,admitted⟩

def compose (x : RawSource a s Ω n (FockHilbert a) M) {first middle last : Locus a s Ω n M x}
    (one : Witness a s Ω n M x first middle) (two : Witness a s Ω n M x middle last) :
    Witness a s Ω n M x first last where
  word := one.word ++ two.word
  target := two.target.trans ((congrArg (continueLocus a s Ω n M x two.word) one.target).trans
    (actual_locus_continuation_composition a s Ω n M x one.word two.word first))
  admitted := two.admitted

def roleTrace (x : RawSource a s Ω n (FockHilbert a) M) :
    Locus a s Ω n M x → Program a Ω n → Set (Output a Ω n)
  | first,[] => {boundary a s Ω n M x first}
  | first,op::rest => {boundary a s Ω n M x first} ∪
      roleTrace x (continueLocus a s Ω n M x [op] first) rest

theorem actual_source_role_is_in_trace (x : RawSource a s Ω n (FockHilbert a) M)
    (first : Locus a s Ω n M x) (word : Program a Ω n) :
    boundary a s Ω n M x first ∈ roleTrace a s Ω n M x first word := by
  cases word <;> simp [roleTrace]

theorem actual_matched_trace_composition (x : RawSource a s Ω n (FockHilbert a) M)
    (first : Locus a s Ω n M x) (one two : Program a Ω n) :
    roleTrace a s Ω n M x first (one ++ two) = roleTrace a s Ω n M x first one ∪
      roleTrace a s Ω n M x (continueLocus a s Ω n M x one first) two := by
  induction one generalizing first with
  | nil =>
      simp only [List.nil_append,roleTrace,actual_locus_continuation_identity]
      exact (Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr
        (actual_source_role_is_in_trace a s Ω n M x first two))).symm
  | cons op rest ih =>
      simp only [List.cons_append,roleTrace,ih,Set.union_assoc]
      have action := actual_locus_continuation_composition a s Ω n M x [op] rest first
      simpa only [List.cons_append,List.nil_append,Set.union_assoc] using congrArg
        (fun next => ({boundary a s Ω n M x first} ∪
          roleTrace a s Ω n M x (continueLocus a s Ω n M x [op] first) rest) ∪
          roleTrace a s Ω n M x next two) action

def comparisonSetoid (x : RawSource a s Ω n (FockHilbert a) M)
    (first last : Locus a s Ω n M x) : Setoid (Witness a s Ω n M x first last) :=
  Setoid.ker (fun w => roleTrace a s Ω n M x first w.word)

abbrev Comparison (x : RawSource a s Ω n (FockHilbert a) M) (first last : Locus a s Ω n M x) :=
  Quotient (comparisonSetoid a s Ω n M x first last)

def readComparison (x : RawSource a s Ω n (FockHilbert a) M)
    (first last : Locus a s Ω n M x) : Comparison a s Ω n M x first last → Set (Output a Ω n) :=
  Quotient.lift (fun w => roleTrace a s Ω n M x first w.word) (fun _ _ same => same)

theorem actual_comparison_readback (x : RawSource a s Ω n (FockHilbert a) M)
    {first last : Locus a s Ω n M x} (w : Witness a s Ω n M x first last) :
    readComparison a s Ω n M x first last (Quotient.mk _ w) = roleTrace a s Ω n M x first w.word := rfl

theorem actual_composed_witness_role_readback
    (x : RawSource a s Ω n (FockHilbert a) M) {first middle last : Locus a s Ω n M x}
    (one : Witness a s Ω n M x first middle) (two : Witness a s Ω n M x middle last) :
    roleTrace a s Ω n M x first (compose a s Ω n M x one two).word =
      roleTrace a s Ω n M x first one.word ∪ roleTrace a s Ω n M x middle two.word := by
  change roleTrace a s Ω n M x first (one.word ++ two.word) = _
  rw [actual_matched_trace_composition,←one.target]

theorem actual_comparison_composition_respects_roles
    (x : RawSource a s Ω n (FockHilbert a) M) {first middle last : Locus a s Ω n M x}
    (one one' : Witness a s Ω n M x first middle) (two two' : Witness a s Ω n M x middle last)
    (sameOne : roleTrace a s Ω n M x first one.word = roleTrace a s Ω n M x first one'.word)
    (sameTwo : roleTrace a s Ω n M x middle two.word = roleTrace a s Ω n M x middle two'.word) :
    roleTrace a s Ω n M x first (compose a s Ω n M x one two).word =
      roleTrace a s Ω n M x first (compose a s Ω n M x one' two').word := by
  rw [actual_composed_witness_role_readback,actual_composed_witness_role_readback,sameOne,sameTwo]

def composeComparison (x : RawSource a s Ω n (FockHilbert a) M)
    {first middle last : Locus a s Ω n M x}
    (one : Comparison a s Ω n M x first middle) (two : Comparison a s Ω n M x middle last) :
    Comparison a s Ω n M x first last :=
  Quotient.liftOn₂ one two (fun w v => Quotient.mk _ (compose a s Ω n M x w v)) (by
    intro w v w' v' sameOne sameTwo
    apply Quotient.sound
    exact actual_comparison_composition_respects_roles a s Ω n M x w w' v v' sameOne sameTwo)

theorem actual_quotient_composition_role_readback
    (x : RawSource a s Ω n (FockHilbert a) M) {first middle last : Locus a s Ω n M x}
    (one : Comparison a s Ω n M x first middle) (two : Comparison a s Ω n M x middle last) :
    readComparison a s Ω n M x first last (composeComparison a s Ω n M x one two) =
      readComparison a s Ω n M x first middle one ∪ readComparison a s Ω n M x middle last two := by
  induction one using Quotient.inductionOn with
  | h one =>
      induction two using Quotient.inductionOn with
      | h two => exact actual_composed_witness_role_readback a s Ω n M x one two

end SSMOriginalReceivingR4HistoryComparison
