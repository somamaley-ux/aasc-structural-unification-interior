import SSMOriginalReceivingR2ConcreteRestCon

/-! Actual history-role boundary for current R3 Definitions 3.2,3.5--3.12.
The original source x and declared grammar remain fixed. The quotient removes
only indistinguishability under the already interpreted public-standing and
absolute first-failure questions of119; it is not a quotient of current states.
Every past program remains available as a representative in the original
history. Boundary reindexing, continuation congruence and no-failure-repair are
derived. Active adjacency requires actual append, positive target, and a proved
standing/failure contrast, rather than an arbitrary graph edge. This constructs
the indicated sufficient source-role interface, not all physical FD, the full
original seven-role localization equivalence, or original PSM admission. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingR3HistoryBoundary
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open SSMOriginalReceivingRawResponseGrammar (RawSource)
open SSMOriginalReceivingWeylPartialPhaseUse (firstFailure)
open SSMOriginalReceivingR1PhaseRoleMember
attribute [local instance] Classical.propDecidable
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)

def roleSetoid (x : RawSource a s Ω n (FockHilbert a) M) : Setoid (Program a Ω n) :=
  Setoid.ker (reader a s Ω n M x)

abbrev Locus (x : RawSource a s Ω n (FockHilbert a) M) := Quotient (roleSetoid a s Ω n M x)

def ofProgram (x : RawSource a s Ω n (FockHilbert a) M) (program : Program a Ω n) :
    Locus a s Ω n M x := Quotient.mk _ program

def boundary (x : RawSource a s Ω n (FockHilbert a) M) : Locus a s Ω n M x → Output a Ω n :=
  Quotient.lift (reader a s Ω n M x) (fun _ _ same => same)

theorem actual_boundary_readback (x : RawSource a s Ω n (FockHilbert a) M)
    (program : Program a Ω n) :
    boundary a s Ω n M x (ofProgram a s Ω n M x program) = reader a s Ω n M x program := rfl

theorem actual_boundary_separates_roles (x : RawSource a s Ω n (FockHilbert a) M) :
    Function.Injective (boundary a s Ω n M x) := by
  intro one two same
  induction one using Quotient.inductionOn with
  | h one =>
      induction two using Quotient.inductionOn with
      | h two => exact Quotient.sound same

theorem actual_locus_distinction_iff_supported_role_contrast
    (x : RawSource a s Ω n (FockHilbert a) M) (one two : Program a Ω n) :
    ofProgram a s Ω n M x one ≠ ofProgram a s Ω n M x two ↔ RoleContrast a s Ω n M x one two := by
  rw [←actual_every_output_distinction_has_original_role_witness]
  constructor
  · intro different same
    exact different (Quotient.sound same)
  · intro different same
    exact different (congrArg (boundary a s Ω n M x) same)

def continueLocus (x : RawSource a s Ω n (FockHilbert a) M) (word : Program a Ω n) :
    Locus a s Ω n M x → Locus a s Ω n M x :=
  Quotient.map (fun program => program ++ word)
    (fun one two same => actual_fibre_continuation_congruence a s Ω n M x one two word same)

theorem actual_boundary_continuation (x : RawSource a s Ω n (FockHilbert a) M)
    (word : Program a Ω n) (locus : Locus a s Ω n M x) :
    boundary a s Ω n M x (continueLocus a s Ω n M x word locus) =
      continueOutput a Ω n word (boundary a s Ω n M x locus) := by
  induction locus using Quotient.inductionOn with
  | h program => exact actual_reader_continuation a s Ω n M x program word

theorem actual_locus_continuation_identity (x : RawSource a s Ω n (FockHilbert a) M)
    (locus : Locus a s Ω n M x) : continueLocus a s Ω n M x [] locus = locus := by
  induction locus using Quotient.inductionOn with
  | h program => change ofProgram a s Ω n M x (program ++ []) = ofProgram a s Ω n M x program; rw [List.append_nil]

theorem actual_locus_continuation_composition (x : RawSource a s Ω n (FockHilbert a) M)
    (first second : Program a Ω n) (locus : Locus a s Ω n M x) :
    continueLocus a s Ω n M x second (continueLocus a s Ω n M x first locus) =
      continueLocus a s Ω n M x (first ++ second) locus := by
  induction locus using Quotient.inductionOn with
  | h program =>
      change ofProgram a s Ω n M x ((program ++ first) ++ second) =
        ofProgram a s Ω n M x (program ++ (first ++ second))
      rw [List.append_assoc]

def positive (x : RawSource a s Ω n (FockHilbert a) M) (locus : Locus a s Ω n M x) : Prop :=
  boundary a s Ω n M x locus (.qualification []) = true

def Adjacency (x : RawSource a s Ω n (FockHilbert a) M) (one two : Locus a s Ω n M x) : Prop :=
  ∃ word : Program a Ω n, two = continueLocus a s Ω n M x word one ∧
    positive a s Ω n M x two ∧ one ≠ two

theorem actual_active_boundary_coreconstruction
    (x : RawSource a s Ω n (FockHilbert a) M) {one two : Locus a s Ω n M x}
    (active : Adjacency a s Ω n M x one two) :
    ∃ word : Program a Ω n,
      two = continueLocus a s Ω n M x word one ∧
      boundary a s Ω n M x two = continueOutput a Ω n word (boundary a s Ω n M x one) ∧
      boundary a s Ω n M x one ≠ boundary a s Ω n M x two := by
  obtain ⟨word,target,admitted,different⟩ := active
  exact ⟨word,target,target.symm ▸ actual_boundary_continuation a s Ω n M x word one,
    fun same => different (actual_boundary_separates_roles a s Ω n M x same)⟩

theorem actual_original_failure_disables_every_active_successor
    (x : RawSource a s Ω n (FockHilbert a) M) (program : Program a Ω n) (index : ℕ)
    (failed : firstFailure a s Ω n M program x = some index)
    (target : Locus a s Ω n M x) :
    ¬Adjacency a s Ω n M x (ofProgram a s Ω n M x program) target := by
  intro active
  obtain ⟨word,targetEq,admitted,different⟩ := active
  have retained := actual_original_occurrence_never_relicensed a s Ω n M x program word index failed
  apply retained.2
  change boundary a s Ω n M x (continueLocus a s Ω n M x word (ofProgram a s Ω n M x program))
    (.qualification []) = true
  rw [←targetEq]
  exact admitted

inductive Path (x : RawSource a s Ω n (FockHilbert a) M) :
    Locus a s Ω n M x → Locus a s Ω n M x → Prop
  | refl (locus) (admitted : positive a s Ω n M x locus) : Path x locus locus
  | snoc {first middle last} : Path x first middle → Adjacency a s Ω n M x middle last → Path x first last

theorem actual_path_has_same_source_boundary_word
    (x : RawSource a s Ω n (FockHilbert a) M) {first last : Locus a s Ω n M x}
    (path : Path a s Ω n M x first last) :
    ∃ word : Program a Ω n, last = continueLocus a s Ω n M x word first ∧
      boundary a s Ω n M x last = continueOutput a Ω n word (boundary a s Ω n M x first) := by
  induction path with
  | refl admitted =>
      exact ⟨[],(actual_locus_continuation_identity a s Ω n M x _).symm,
        (actual_output_action_identity a Ω n _).symm⟩
  | snoc earlier active ih =>
      obtain ⟨firstWord,middleEq,readback⟩ := ih
      obtain ⟨lastWord,lastEq,admitted,different⟩ := active
      have target : _ = continueLocus a s Ω n M x (firstWord ++ lastWord) _ :=
        lastEq.trans ((congrArg (continueLocus a s Ω n M x lastWord) middleEq).trans
          (actual_locus_continuation_composition a s Ω n M x firstWord lastWord _))
      exact ⟨firstWord ++ lastWord,target,target.symm ▸ actual_boundary_continuation a s Ω n M x _ _⟩

theorem actual_path_matched_composition
    (x : RawSource a s Ω n (FockHilbert a) M) {first middle last : Locus a s Ω n M x}
    (one : Path a s Ω n M x first middle) (two : Path a s Ω n M x middle last) :
    Path a s Ω n M x first last := by
  induction two with
  | refl => exact one
  | snoc earlier active ih => exact Path.snoc ih active

end SSMOriginalReceivingR3HistoryBoundary
