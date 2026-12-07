import SSMPhysicalOperativeRawFieldSource
import SSMPhysicalOperativeOccupiedField

/-! Explicit source formation from the existing original prepared neutral
source and actual nonzero-curvature potential functions. The original point
is an operand, not a conclusion that the domain is globally inhabited. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingRawResponseGrammar

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def originalFunctionSource (x : NeutralSource a s Ω n I) (p : CoordinatePoint)
    (hp : p ∈ Ω) (A : FormedConnectionAt p) : RawFormedFieldSource a s Ω n I :=
  ⟨fromRetained a s Ω n (neutralToRaw a s Ω n I x), x, p, hp, A⟩

theorem actual_original_function_source_projection (x : NeutralSource a s Ω n I)
    (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) :
    fieldProjection a s Ω n I (originalFunctionSource a s Ω n I x p hp A) =
      formedSource a s Ω n I x p hp A := rfl

theorem actual_original_function_source_keeps_operand (x : NeutralSource a s Ω n I)
    (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) :
    (originalFunctionSource a s Ω n I x p hp A).potential = A := rfl

def occupiedOriginalFunctionSource (z : GenerationPacket.EdgePhases I)
    (F : GenerationPacket.OriginalFamilyBasis I) (μ : {r : ℝ // 0<r})
    (p : CoordinatePoint) (hp : p ∈ Ω) : RawFormedFieldSource a s Ω n I :=
  originalFunctionSource a s Ω n I (preparedNeutralSource a s Ω n I z F μ) p hp
    (occupiedConnectionAt p)

theorem actual_occupied_function_source_gate (z : GenerationPacket.EdgePhases I)
    (F : GenerationPacket.OriginalFamilyBasis I) (μ : {r : ℝ // 0<r})
    (p : CoordinatePoint) (hp : p ∈ Ω) :
    baseGate a s Ω n (occupiedOriginalFunctionSource a s Ω n I z F μ p hp).base :=
  prepared_neutral_source_gate a s Ω n I z F μ

theorem actual_occupied_function_source_nonzero (z : GenerationPacket.EdgePhases I)
    (F : GenerationPacket.OriginalFamilyBasis I) (μ : {r : ℝ // 0<r})
    (p : CoordinatePoint) (hp : p ∈ Ω) :
    let x := occupiedOriginalFunctionSource a s Ω n I z F μ p hp
    curvature (formedConnectionJet x.point x.potential).color 0 1 ≠ 0 ∧
      curvature (formedConnectionJet x.point x.potential).weak 0 1 ≠ 0 :=
  ⟨actual_occupied_color_curvature_nonzero p, actual_occupied_weak_curvature_nonzero p⟩

theorem actual_occupied_function_source_old_probe (z : GenerationPacket.EdgePhases I)
    (F : GenerationPacket.OriginalFamilyBasis I) (μ : {r : ℝ // 0<r})
    (p : CoordinatePoint) (hp : p ∈ Ω) :
    (rawFieldExecute a s Ω n I (.compare fieldEntryProbe (1/2))
      (occupiedOriginalFunctionSource a s Ω n I z F μ p hp)).isSome = true := by
  apply (actual_raw_field_probe_domain a s Ω n I fieldEntryProbe (1/2) _).mpr
  change (1/2 : ℝ) ≤
    (fieldEntryProbe (physicalResponse (formedConnectionJet p (occupiedConnectionAt p)))).re
  rw [actual_occupied_field_entry]
  norm_num

end AASCKleinGordon.StructuralSM.PhysicalOperative
