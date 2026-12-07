import SSMPhysicalOperativeFormedConnection

/-! An occupied actual nonabelian function source has a literal original
old.extend consequence. Zero-field replacement changes that answer despite
the unchanged original Base; it is not called a gauge redescription. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingRawResponseGrammar

private theorem constant_color_stratum (i : Fin 4) (p : CoordinatePoint) :
    star (actualConstantColorPotential i p) = -(actualConstantColorPotential i p) ∧
      Matrix.trace (actualConstantColorPotential i p) = 0 := by
  by_cases zero : i=0
  · simp only [actualConstantColorPotential, constantNonabelianJet, if_pos zero]
    exact ⟨color_x_skew,color_x_traceless⟩
  · by_cases one : i=1
    · simp only [actualConstantColorPotential, constantNonabelianJet, if_neg zero, if_pos one]
      exact ⟨color_y_skew,color_y_traceless⟩
    · simp [actualConstantColorPotential, constantNonabelianJet, zero, one]

private theorem constant_weak_stratum (i : Fin 4) (p : CoordinatePoint) :
    star (actualConstantWeakPotential i p) = -(actualConstantWeakPotential i p) ∧
      Matrix.trace (actualConstantWeakPotential i p) = 0 := by
  by_cases zero : i=0
  · simp only [actualConstantWeakPotential, constantNonabelianJet, if_pos zero]
    exact ⟨weak_x_skew,weak_x_traceless⟩
  · by_cases one : i=1
    · simp only [actualConstantWeakPotential, constantNonabelianJet, if_neg zero, if_pos one]
      exact ⟨weak_y_skew,weak_y_traceless⟩
    · simp [actualConstantWeakPotential, constantNonabelianJet, zero, one]

def occupiedConnectionAt (p : CoordinatePoint) : FormedConnectionAt p where
  color := actualConstantColorPotential
  weak := actualConstantWeakPotential
  abelian _ _ := 0
  colorRegular _ := differentiableAt_const _
  weakRegular _ := differentiableAt_const _
  abelianRegular _ := differentiableAt_const _
  colorSkew i q := (constant_color_stratum i q).1
  colorTrace i q := (constant_color_stratum i q).2
  weakSkew i q := (constant_weak_stratum i q).1
  weakTrace i q := (constant_weak_stratum i q).2
  abelianSkew _ _ := by simp

theorem actual_occupied_color_curvature_nonzero (p : CoordinatePoint) :
    curvature (formedConnectionJet p (occupiedConnectionAt p)).color 0 1 ≠ 0 :=
  actual_nonzero_color_function_curvature originalCoordinateDirection p

theorem actual_occupied_weak_curvature_nonzero (p : CoordinatePoint) :
    curvature (formedConnectionJet p (occupiedConnectionAt p)).weak 0 1 ≠ 0 :=
  actual_nonzero_weak_function_curvature originalCoordinateDirection p

def fieldEntryProbe : PhysicalFieldResponse →ₗ[ℂ] ℂ where
  toFun x := (x.1 0).1 0 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem actual_occupied_field_entry (p : CoordinatePoint) :
    fieldEntryProbe (physicalResponse (formedConnectionJet p (occupiedConnectionAt p))) = 1 := by
  norm_num [fieldEntryProbe, physicalResponse, formedConnectionJet, occupiedConnectionAt,
    functionConnectionJet, actualConstantColorPotential, constantNonabelianJet, colorX]

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def occupiedFieldSource (x : NeutralSource a s Ω n I) (p : CoordinatePoint) (hp : p ∈ Ω) :
    PhysicalSource a s Ω n I := formedSource a s Ω n I x p hp (occupiedConnectionAt p)

def zeroFieldSource (x : PhysicalSource a s Ω n I) : PhysicalSource a s Ω n I :=
  {x with response := 0}

theorem actual_field_replacement_is_existing_operation (x : PhysicalSource a s Ω n I) :
    execute a s Ω n PhysicalFieldResponse (NeutralSource a s Ω n I) (.linear 0) x =
      some (zeroFieldSource a s Ω n I x) := rfl

theorem actual_same_original_base_opposite_future_field_answers
    (x : NeutralSource a s Ω n I) (p : CoordinatePoint) (hp : p ∈ Ω) :
    let source := occupiedFieldSource a s Ω n I x p hp
    let disturbed := zeroFieldSource a s Ω n I source
    source.base = disturbed.base ∧
      (execute a s Ω n PhysicalFieldResponse (NeutralSource a s Ω n I)
        (.compare fieldEntryProbe (1/2)) source).isSome = true ∧
      (execute a s Ω n PhysicalFieldResponse (NeutralSource a s Ω n I)
        (.compare fieldEntryProbe (1/2)) disturbed).isSome = false := by
  dsimp only
  refine ⟨rfl,?_,?_⟩
  · apply (actual_response_comparison_domain a s Ω n PhysicalFieldResponse
      (NeutralSource a s Ω n I) fieldEntryProbe (1/2) _).mpr
    change (1/2 : ℝ) ≤ (fieldEntryProbe
      (physicalResponse (formedConnectionJet p (occupiedConnectionAt p)))).re
    rw [actual_occupied_field_entry]
    norm_num
  · cases verdict : (execute a s Ω n PhysicalFieldResponse (NeutralSource a s Ω n I)
        (.compare fieldEntryProbe (1/2))
        (zeroFieldSource a s Ω n I (occupiedFieldSource a s Ω n I x p hp))).isSome with
    | false => rfl
    | true =>
        have impossible := (actual_response_comparison_domain a s Ω n PhysicalFieldResponse
          (NeutralSource a s Ω n I) fieldEntryProbe (1/2) _).mp verdict
        change (1/2 : ℝ) ≤ (fieldEntryProbe 0).re at impossible
        norm_num at impossible

theorem actual_prepared_occupied_field_old_gate
    (z : GenerationPacket.EdgePhases I) (F : GenerationPacket.OriginalFamilyBasis I)
    (μ : {r : ℝ // 0<r}) (p : CoordinatePoint) (hp : p ∈ Ω) :
    gate a s Ω n PhysicalFieldResponse (NeutralSource a s Ω n I)
      (occupiedFieldSource a s Ω n I (preparedNeutralSource a s Ω n I z F μ) p hp) :=
  (actual_formed_source_old_gate a s Ω n I _ p hp _).mpr
    (prepared_neutral_source_gate a s Ω n I z F μ)

end AASCKleinGordon.StructuralSM.PhysicalOperative
