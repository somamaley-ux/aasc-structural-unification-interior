import SSMPhysicalOperativeRawFieldSource

/-! Finite programs retain their actual function-bearing source at every
step. The receiver expands a gauge change into two total coordinate steps;
other operations keep the actual original partial use graph. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingRawResponseGrammar

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

theorem actual_raw_field_step_keeps_point (operation : RawFieldOperation Ω n)
    (x y : RawFormedFieldSource a s Ω n I)
    (success : rawFieldExecute a s Ω n I operation x = some y) : y.point = x.point := by
  cases operation with
  | gauge g => cases success; rfl
  | legacy op =>
      cases step : baseStep a s Ω n op x.base with
      | none => simp [rawFieldExecute, step] at success
      | some b =>
          simp only [rawFieldExecute, step, Option.map_some, Option.some.injEq] at success
          subst y
          rfl
  | compare form threshold =>
      cases step : baseStep a s Ω n (.old (.extend
          ((form (physicalResponse (formedConnectionJet x.point x.potential))).re-threshold)))
          x.base with
      | none => simp [rawFieldExecute, step] at success
      | some b =>
          simp only [rawFieldExecute, step, Option.map_some, Option.some.injEq] at success
          subst y
          rfl
  | chargeNative form =>
      cases step : baseStep a s Ω n (.native [.scale
          (form (physicalResponse (formedConnectionJet x.point x.potential)))]) x.base with
      | none => simp [rawFieldExecute, step] at success
      | some b =>
          simp only [rawFieldExecute, step, Option.map_some, Option.some.injEq] at success
          subst y
          rfl

def rawFieldRun : List (RawFieldOperation Ω n) → RawFormedFieldSource a s Ω n I →
    Option (RawFormedFieldSource a s Ω n I)
  | [], x => some x
  | op :: rest, x => (rawFieldExecute a s Ω n I op x).bind (rawFieldRun rest)

def rawFieldFailure : List (RawFieldOperation Ω n) → RawFormedFieldSource a s Ω n I →
    Option Nat
  | [], _ => none
  | op :: rest, x => match rawFieldExecute a s Ω n I op x with
    | none => some 0
    | some y => (rawFieldFailure rest y).map Nat.succ

def entireFieldReceiverCode (p : CoordinatePoint) (word : List (RawFieldOperation Ω n)) :
    List (ResponseOperation Ω n PhysicalFieldResponse) := word.flatMap (fieldReceiverCode Ω n p)

theorem actual_entire_function_source_execution_square
    (word : List (RawFieldOperation Ω n)) (x : RawFormedFieldSource a s Ω n I) :
    (rawFieldRun a s Ω n I word x).map (fieldProjection a s Ω n I) =
      run a s Ω n PhysicalFieldResponse (NeutralSource a s Ω n I)
        (entireFieldReceiverCode Ω n x.point word) (fieldProjection a s Ω n I x) := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
      rw [entireFieldReceiverCode, List.flatMap_cons, actual_raw_run_append,
        ← actual_raw_field_primitive_square]
      cases step : rawFieldExecute a s Ω n I op x with
      | none => simp [rawFieldRun, step]
      | some y =>
          have point := actual_raw_field_step_keeps_point a s Ω n I op x y step
          simpa [rawFieldRun, step, point, entireFieldReceiverCode] using ih y

theorem actual_entire_function_source_domain_square
    (word : List (RawFieldOperation Ω n)) (x : RawFormedFieldSource a s Ω n I) :
    (rawFieldRun a s Ω n I word x).isSome =
      (run a s Ω n PhysicalFieldResponse (NeutralSource a s Ω n I)
        (entireFieldReceiverCode Ω n x.point word) (fieldProjection a s Ω n I x)).isSome := by
  rw [← actual_entire_function_source_execution_square]
  simp

theorem actual_raw_field_failure_iff_failed_run
    (word : List (RawFieldOperation Ω n)) (x : RawFormedFieldSource a s Ω n I) :
    (rawFieldFailure a s Ω n I word x).isSome = !(rawFieldRun a s Ω n I word x).isSome := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
      cases step : rawFieldExecute a s Ω n I op x with
      | none => simp [rawFieldFailure, rawFieldRun, step]
      | some y => simpa [rawFieldFailure, rawFieldRun, step] using ih y

end AASCKleinGordon.StructuralSM.PhysicalOperative
