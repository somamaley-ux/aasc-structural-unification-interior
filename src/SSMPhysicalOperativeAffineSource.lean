import SSMPhysicalConnectionProbeTransport
import SSMOriginalReceivingRawResponseGrammar

/-! Constructed connection-jet coordinate changes in the independently
existing operative raw grammar. Every declared primitive is retained, and
its transport is an actual inverse/primitive/forward finite word. No desired
source-agreement or role-preservation certificate is an input. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM.PhysicalConnection
open SSMOriginalReceivingRawResponseGrammar

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (D R M : Type) [Ring R] [Algebra ℂ R]

abbrev FieldResponse := ConnectionResponse D R
abbrev FieldSource := RawSource a s Ω n (FieldResponse D R) M
abbrev FieldOperation := ResponseOperation Ω n (FieldResponse D R)

def changeFrame (G : FrameJet D R) (x : FieldSource a s Ω n D R M) :
    FieldSource a s Ω n D R M :=
  {x with response := frameResponseAffine G x.response}

def undoFrame (G : FrameJet D R) (x : FieldSource a s Ω n D R M) :
    FieldSource a s Ω n D R M :=
  {x with response := frameResponseLinearInverse G (x.response + -frameResponseTranslation G)}

def forwardWord (G : FrameJet D R) : List (FieldOperation Ω n D R) :=
  [.linear (frameResponseLinear G), .translate (frameResponseTranslation G)]

def inverseWord (G : FrameJet D R) : List (FieldOperation Ω n D R) :=
  [.translate (-frameResponseTranslation G), .linear (frameResponseLinearInverse G)]

theorem actual_inverse_frame_square (G : FrameJet D R) (x : FieldSource a s Ω n D R M) :
    undoFrame a s Ω n D R M G (changeFrame a s Ω n D R M G x) = x := by
  cases x
  simp [undoFrame, changeFrame, frameResponseAffine, actual_jet_linear_inverse_left]

theorem actual_forward_frame_square (G : FrameJet D R) (x : FieldSource a s Ω n D R M) :
    changeFrame a s Ω n D R M G (undoFrame a s Ω n D R M G x) = x := by
  cases x
  simp [undoFrame, changeFrame, frameResponseAffine, actual_jet_linear_inverse_right]

theorem actual_forward_word (G : FrameJet D R) (x : FieldSource a s Ω n D R M) :
    run a s Ω n (FieldResponse D R) M (forwardWord Ω n D R G) x =
      some (changeFrame a s Ω n D R M G x) := rfl

theorem actual_inverse_word (G : FrameJet D R) (x : FieldSource a s Ω n D R M) :
    run a s Ω n (FieldResponse D R) M (inverseWord Ω n D R G) x =
      some (undoFrame a s Ω n D R M G x) := rfl

theorem actual_raw_run_append (left right : List (FieldOperation Ω n D R))
    (x : FieldSource a s Ω n D R M) :
    run a s Ω n (FieldResponse D R) M (left ++ right) x =
      (run a s Ω n (FieldResponse D R) M left x).bind
        (run a s Ω n (FieldResponse D R) M right) := by
  induction left generalizing x with
  | nil => rfl
  | cons op rest ih => simp [run, ih, Option.bind_assoc]

def transportedPrimitive (G : FrameJet D R) (op : FieldOperation Ω n D R) :
    List (FieldOperation Ω n D R) :=
  inverseWord Ω n D R G ++ op :: forwardWord Ω n D R G

def transportedProgram (G : FrameJet D R) (word : List (FieldOperation Ω n D R)) :
    List (FieldOperation Ω n D R) := word.flatMap (transportedPrimitive Ω n D R G)

theorem actual_primitive_execution_square (G : FrameJet D R)
    (op : FieldOperation Ω n D R) (x : FieldSource a s Ω n D R M) :
    run a s Ω n (FieldResponse D R) M (transportedPrimitive Ω n D R G op)
        (changeFrame a s Ω n D R M G x) =
      (execute a s Ω n (FieldResponse D R) M op x).map
        (changeFrame a s Ω n D R M G) := by
  rw [transportedPrimitive, actual_raw_run_append, actual_inverse_word,
    actual_inverse_frame_square]
  change (execute a s Ω n (FieldResponse D R) M op x).bind
    (run a s Ω n (FieldResponse D R) M (forwardWord Ω n D R G)) = _
  cases execute a s Ω n (FieldResponse D R) M op x with
  | none => rfl
  | some y => exact actual_forward_word a s Ω n D R M G y

theorem actual_all_program_execution_square (G : FrameJet D R)
    (word : List (FieldOperation Ω n D R)) (x : FieldSource a s Ω n D R M) :
    run a s Ω n (FieldResponse D R) M (transportedProgram Ω n D R G word)
        (changeFrame a s Ω n D R M G x) =
      (run a s Ω n (FieldResponse D R) M word x).map
        (changeFrame a s Ω n D R M G) := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
      rw [transportedProgram, List.flatMap_cons, actual_raw_run_append,
        actual_primitive_execution_square]
      cases step : execute a s Ω n (FieldResponse D R) M op x with
      | none => simp [run, step]
      | some y => simpa [run, step] using ih y

theorem actual_all_program_admission_square (G : FrameJet D R)
    (word : List (FieldOperation Ω n D R)) (x : FieldSource a s Ω n D R M) :
    (run a s Ω n (FieldResponse D R) M (transportedProgram Ω n D R G word)
        (changeFrame a s Ω n D R M G x)).isSome =
      (run a s Ω n (FieldResponse D R) M word x).isSome := by
  rw [actual_all_program_execution_square]
  simp

theorem actual_coordinate_change_keeps_original_base (G : FrameJet D R)
    (x : FieldSource a s Ω n D R M) :
    (changeFrame a s Ω n D R M G x).base = x.base ∧
      (changeFrame a s Ω n D R M G x).retained = x.retained := ⟨rfl,rfl⟩

end AASCKleinGordon.StructuralSM.PhysicalOperative
