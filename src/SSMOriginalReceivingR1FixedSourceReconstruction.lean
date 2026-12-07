import SSMOriginalReceivingWholeParticipation

/-! Physical R1 Definition4.3 receiving at an explicitly fixed original source.
Histories range over EVERY finite old/native/metric word on that same original
input. The actual original source is retained by the domain type, never erased
by reconstruction. The two output roles are qualified continuation and exact
first-failure claims; arbitrary output types/readers are quantified, not a
finite chosen reader list. Actual canonical membership, complete reader-family
intersection and a positive/positive standing-relevant noncollapse are proved.
The seven clauses are the concrete use/failure specialization below. Source-
witnessed composition does not assert autonomous actions for arbitrary reader
fibres. Identification with every original physical FD role, including the
later carrier/particle/comparison interfaces, remains a separate receiving duty.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSMOriginalReceivingR1FixedSourceReconstruction
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingWholeContexts SSMOriginalReceivingWholeRestoration
open SSMOriginalReceivingWholeParticipation
attribute [local instance] Classical.propDecidable

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

def gate (original : RawDiagramSource a s Ω n I) (program : Word Ω n) : Prop :=
  historyGate a s Ω n I ⟨original,program⟩

inductive Question (Ω : Opens CoordinatePoint) (n : ℕ) where
  | qualification (extra : Word Ω n)
  | failure (extra : Word Ω n) (claimed : Option Nat)

def answer (original : RawDiagramSource a s Ω n I) (program : Word Ω n) : Question Ω n → Bool
  | .qualification extra => decide (gate a s Ω n I original (program ++ extra))
  | .failure extra claimed => decide (sourceFirstFailure a s Ω n I (program ++ extra) original = claimed)

def shiftQuestion (first : Word Ω n) : Question Ω n → Question Ω n
  | .qualification second => .qualification (first ++ second)
  | .failure second claimed => .failure (first ++ second) claimed

theorem actual_answer_composition (original : RawDiagramSource a s Ω n I)
    (program first : Word Ω n) (question : Question Ω n) :
    answer a s Ω n I original (program ++ first) question =
      answer a s Ω n I original program (shiftQuestion Ω n first question) := by
  cases question <;> simp only [answer,shiftQuestion,List.append_assoc]

theorem actual_gate_readback (original : RawDiagramSource a s Ω n I) (program : Word Ω n) :
    answer a s Ω n I original program (.qualification []) = true ↔ gate a s Ω n I original program := by
  simp only [answer,List.append_nil,decide_eq_true_eq]

theorem actual_gate_prefix (original : RawDiagramSource a s Ω n I) (program extra : Word Ω n)
    (positive : gate a s Ω n I original (program ++ extra)) : gate a s Ω n I original program :=
  mixed_history_gate_is_prefix_closed a s Ω n I ⟨original,program⟩ extra positive

def RoleEquivalent (original : RawDiagramSource a s Ω n I) (one two : Word Ω n) : Prop :=
  ∀ question, answer a s Ω n I original one question = answer a s Ω n I original two question

theorem actual_role_continuation (original : RawDiagramSource a s Ω n I)
    (one two extra : Word Ω n) (same : RoleEquivalent a s Ω n I original one two) :
    RoleEquivalent a s Ω n I original (one ++ extra) (two ++ extra) := by
  intro question
  rw [actual_answer_composition,actual_answer_composition]
  exact same (shiftQuestion Ω n extra question)

def SourceInternal {Output : Type} (original : RawDiagramSource a s Ω n I)
    (read : Word Ω n → Output) : Prop :=
  ∀ one two, RoleEquivalent a s Ω n I original one two → read one = read two

def AdmissionPreserving {Output : Type} (original : RawDiagramSource a s Ω n I)
    (read : Word Ω n → Output) : Prop :=
  ∀ one two, read one = read two → (gate a s Ω n I original one ↔ gate a s Ω n I original two)

def OutputEdge {Output : Type} (original : RawDiagramSource a s Ω n I)
    (read : Word Ω n → Output) (program word : Word Ω n) (before after : Output) : Prop :=
  gate a s Ω n I original (program ++ word) ∧ before = read program ∧ after = read (program ++ word)

def ContinuationCompatible {Output : Type} (original : RawDiagramSource a s Ω n I)
    (read : Word Ω n → Output) : Prop :=
  ∀ program word, gate a s Ω n I original (program ++ word) →
    OutputEdge a s Ω n I original read program word (read program) (read (program ++ word))

def StandingDistinguishability {Output : Type} (original : RawDiagramSource a s Ω n I)
    (read : Word Ω n → Output) : Prop :=
  ∀ one two, read one ≠ read two →
    ∃ question, answer a s Ω n I original one question ≠ answer a s Ω n I original two question

def SourceComposability {Output : Type} (original : RawDiagramSource a s Ω n I)
    (read : Word Ω n → Output) : Prop :=
  ∀ program first second, gate a s Ω n I original (program ++ first) →
    gate a s Ω n I original ((program ++ first) ++ second) →
    ∃ middle final, OutputEdge a s Ω n I original read program first (read program) middle ∧
      OutputEdge a s Ω n I original read (program ++ first) second middle final ∧
      OutputEdge a s Ω n I original read program (first ++ second) (read program) final

def QuotientInvariant {Output : Type} (original : RawDiagramSource a s Ω n I)
    (read : Word Ω n → Output) : Prop := SourceInternal a s Ω n I original read

def FailClosed {Output : Type} (original : RawDiagramSource a s Ω n I)
    (read : Word Ω n → Output) : Prop :=
  ∀ program extra positive, ¬gate a s Ω n I original program → gate a s Ω n I original positive →
    read (program ++ extra) ≠ read positive

def ConstrainedReader {Output : Type} (original : RawDiagramSource a s Ω n I)
    (read : Word Ω n → Output) : Prop :=
  SourceInternal a s Ω n I original read ∧ AdmissionPreserving a s Ω n I original read ∧
  ContinuationCompatible a s Ω n I original read ∧ StandingDistinguishability a s Ω n I original read ∧
  SourceComposability a s Ω n I original read ∧ QuotientInvariant a s Ω n I original read ∧
  FailClosed a s Ω n I original read

theorem actual_source_composition {Output : Type} (original : RawDiagramSource a s Ω n I)
    (read : Word Ω n → Output) : SourceComposability a s Ω n I original read := by
  intro program first second one two
  refine ⟨read (program ++ first),read ((program ++ first) ++ second),
    ⟨one,rfl,rfl⟩,⟨two,rfl,rfl⟩,?_,rfl,?_⟩
  · simpa only [List.append_assoc] using two
  · rw [List.append_assoc]

theorem canonical_original_reader_is_constrained (original : RawDiagramSource a s Ω n I) :
    ConstrainedReader a s Ω n I original (answer a s Ω n I original) := by
  have internal : SourceInternal a s Ω n I original (answer a s Ω n I original) :=
    fun _ _ same => funext same
  have preserves : AdmissionPreserving a s Ω n I original (answer a s Ω n I original) := by
    intro one two same
    rw [← actual_gate_readback,← actual_gate_readback]
    rw [same]
  refine ⟨internal,preserves,?_,?_,actual_source_composition a s Ω n I original _,internal,?_⟩
  · intro program word positive; exact ⟨positive,rfl,rfl⟩
  · intro one two different
    by_contra! noDifference
    exact different (internal one two noDifference)
  · intro program extra positive failed admitted same
    exact failed (actual_gate_prefix a s Ω n I original program extra
      ((preserves _ _ same).mpr admitted))

def ReconstructionEquivalent (original : RawDiagramSource a s Ω n I) (one two : Word Ω n) : Prop :=
  ∀ (Output : Type) (read : Word Ω n → Output), ConstrainedReader a s Ω n I original read → read one = read two

theorem all_original_source_readers_iff_actual_roles (original : RawDiagramSource a s Ω n I)
    (one two : Word Ω n) : ReconstructionEquivalent a s Ω n I original one two ↔
      RoleEquivalent a s Ω n I original one two := by
  constructor
  · intro same question
    exact congrArg (fun reader => reader question)
      (same _ (answer a s Ω n I original) (canonical_original_reader_is_constrained a s Ω n I original))
  · intro same Output read constrained
    exact constrained.1 one two same

theorem actual_fixed_original_source_nonnull (Y : ChargedSM.YukawaParameters I) :
    ¬ReconstructionEquivalent a s Ω n I (preparedRawSource a s Ω n I Y) [] (disturbanceWord Ω n) := by
  intro collapsed
  have atProbe := (all_original_source_readers_iff_actual_roles a s Ω n I _ _ _).mp collapsed
    (.qualification (disturbanceWord Ω n))
  have contrast := actual_whole_positive_role_contrast a s Ω n I Y
  have good := (actual_qualification_iff a s Ω n I _ _).mp contrast.2.2.1
  have bad : ¬gate a s Ω n I (preparedRawSource a s Ω n I Y)
      (disturbanceWord Ω n ++ disturbanceWord Ω n) := by
    intro positive
    exact contrast.2.2.2 ((actual_qualification_iff a s Ω n I _ _).mpr positive)
  change decide (gate a s Ω n I (preparedRawSource a s Ω n I Y) ([] ++ disturbanceWord Ω n)) =
    decide (gate a s Ω n I (preparedRawSource a s Ω n I Y)
      (disturbanceWord Ω n ++ disturbanceWord Ω n)) at atProbe
  have good' : gate a s Ω n I (preparedRawSource a s Ω n I Y) (disturbanceWord Ω n) := good
  simp [good',bad] at atProbe

end SSMOriginalReceivingR1FixedSourceReconstruction
