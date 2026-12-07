import SSMPhysicalOperativeAffineSource

/-! Exact primitive comparison and native charge reception, including the
actual expanded-word failure index. Additional coordinate occurrences are
retained; they are not silently identified with the original event index. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM.PhysicalConnection
open SSMOriginalReceivingRawResponseGrammar

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (D R M : Type) [Ring R] [Algebra ℂ R]

theorem actual_direct_compare_execution_square (G : FrameJet D R)
    (probe : FieldResponse D R →ₗ[ℂ] ℂ) (threshold : ℝ)
    (x : FieldSource a s Ω n D R M) :
    execute a s Ω n (FieldResponse D R) M
        (.compare (frameProbe G probe) (frameProbeThreshold G probe threshold))
        (changeFrame a s Ω n D R M G x) =
      (execute a s Ω n (FieldResponse D R) M (.compare probe threshold) x).map
        (changeFrame a s Ω n D R M G) := by
  simp only [execute, changeFrame]
  rw [actual_affine_comparison_operand]
  cases baseStep a s Ω n (.old (.extend ((probe x.response).re-threshold))) x.base <;> rfl

theorem actual_conjugated_native_charge_domain (G : FrameJet D R)
    (probe : FieldResponse D R →ₗ[ℂ] ℂ) (x : FieldSource a s Ω n D R M) :
    (run a s Ω n (FieldResponse D R) M
      (transportedPrimitive Ω n D R G (.chargeNative probe))
      (changeFrame a s Ω n D R M G x)).isSome = true ↔
      SSMOriginalSourceRawAdmission.NativeUseGate a x.base.native ∧
      SSMOriginalSourceRawAdmission.NativeGuard a x.base.native [.scale (probe x.response)] := by
  rw [actual_primitive_execution_square]
  simp only [Option.isSome_map]
  exact actual_response_native_charge_domain a s Ω n (FieldResponse D R) M probe x

theorem actual_inverse_prefix_failure (G : FrameJet D R)
    (word : List (FieldOperation Ω n D R)) (x : FieldSource a s Ω n D R M) :
    firstFailure a s Ω n (FieldResponse D R) M (inverseWord Ω n D R G ++ word) x =
      (firstFailure a s Ω n (FieldResponse D R) M word
        (undoFrame a s Ω n D R M G x)).map (fun k => k+2) := by
  simp [inverseWord, firstFailure, execute, undoFrame, Option.map_map, Function.comp_def,
    Nat.succ_eq_add_one, Nat.add_assoc]

theorem actual_forward_prefix_failure (G : FrameJet D R)
    (word : List (FieldOperation Ω n D R)) (x : FieldSource a s Ω n D R M) :
    firstFailure a s Ω n (FieldResponse D R) M (forwardWord Ω n D R G ++ word) x =
      (firstFailure a s Ω n (FieldResponse D R) M word
        (changeFrame a s Ω n D R M G x)).map (fun k => k+2) := by
  simp [forwardWord, firstFailure, execute, changeFrame, frameResponseAffine,
    Option.map_map, Function.comp_def, Nat.succ_eq_add_one, Nat.add_assoc]

theorem actual_expanded_primitive_failure (G : FrameJet D R)
    (op : FieldOperation Ω n D R) (rest : List (FieldOperation Ω n D R))
    (x : FieldSource a s Ω n D R M) :
    firstFailure a s Ω n (FieldResponse D R) M
        (transportedPrimitive Ω n D R G op ++ rest)
        (changeFrame a s Ω n D R M G x) =
      match execute a s Ω n (FieldResponse D R) M op x with
      | none => some 2
      | some y => (firstFailure a s Ω n (FieldResponse D R) M rest
          (changeFrame a s Ω n D R M G y)).map (fun k => k+5) := by
  rw [transportedPrimitive, List.append_assoc, actual_inverse_prefix_failure,
    actual_inverse_frame_square]
  simp only [List.cons_append, firstFailure]
  cases step : execute a s Ω n (FieldResponse D R) M op x with
  | none => simp
  | some y =>
      change ((firstFailure a s Ω n (FieldResponse D R) M
        (forwardWord Ω n D R G ++ rest) y).map Nat.succ).map (fun k => k+2) = _
      rw [actual_forward_prefix_failure]
      simp [Option.map_map, Function.comp_def, Nat.succ_eq_add_one, Nat.add_assoc]

theorem actual_all_program_failure_reindex (G : FrameJet D R)
    (word : List (FieldOperation Ω n D R)) (x : FieldSource a s Ω n D R M) :
    firstFailure a s Ω n (FieldResponse D R) M (transportedProgram Ω n D R G word)
        (changeFrame a s Ω n D R M G x) =
      (firstFailure a s Ω n (FieldResponse D R) M word x).map (fun k => 5*k+2) := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
      rw [transportedProgram, List.flatMap_cons, actual_expanded_primitive_failure]
      cases step : execute a s Ω n (FieldResponse D R) M op x with
      | none => simp [firstFailure, step]
      | some y =>
          change (firstFailure a s Ω n (FieldResponse D R) M
            (transportedProgram Ω n D R G rest)
            (changeFrame a s Ω n D R M G y)).map (fun k => k+5) = _
          rw [ih]
          simp [firstFailure, step, Option.map_map, Function.comp_def, Nat.succ_eq_add_one,
            Nat.mul_add, Nat.add_comm, Nat.add_left_comm]

end AASCKleinGordon.StructuralSM.PhysicalOperative
