import SSMPhysicalOperativeFunctionFormation
import SSMPhysicalOperativeProbeFailure

/-! A preprojection source retains the actual potential functions, point,
original Base, and neutral cargo.  Its jet receiver deliberately forgets
function data outside the selected point. No equivalence with the complete
original physical probe family is asserted. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingRawResponseGrammar

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

structure RawFormedFieldSource where
  base : Base a s Ω n
  neutralCargo : NeutralSource a s Ω n I
  point : CoordinatePoint
  originalPoint : point ∈ Ω
  potential : FormedConnectionAt point

def fieldProjection (x : RawFormedFieldSource a s Ω n I) : PhysicalSource a s Ω n I :=
  ⟨x.base, x.neutralCargo, physicalResponse (formedConnectionJet x.point x.potential)⟩

def rawFieldGauge (g : GlobalPhysicalGaugeFunction) (x : RawFormedFieldSource a s Ω n I) :
    RawFormedFieldSource a s Ω n I :=
  {x with potential := transformedFormedConnection x.point x.potential g}

theorem actual_function_source_jet_receiver_square (g : GlobalPhysicalGaugeFunction)
    (x : RawFormedFieldSource a s Ω n I) :
    fieldProjection a s Ω n I (rawFieldGauge a s Ω n I g x) =
      changeFrame a s Ω n (Fin 4) PhysicalConnectionRing (NeutralSource a s Ω n I)
        (physicalFrame (realizedSMFrameJet originalCoordinateDirection x.point (g.at x.point)))
        (fieldProjection a s Ω n I x) := by
  have h := actual_formed_transformation_jet x.point x.potential g
  change RawSource.mk x.base x.neutralCargo
      (physicalResponse (formedConnectionJet x.point (transformedFormedConnection x.point x.potential g))) =
    RawSource.mk x.base x.neutralCargo _
  rw [h, ← actual_physical_connection_affine_square]
  rfl

inductive RawFieldOperation where
  | legacy (operation : SourceOperation Ω n)
  | compare (form : PhysicalFieldResponse →ₗ[ℂ] ℂ) (threshold : ℝ)
  | chargeNative (form : PhysicalFieldResponse →ₗ[ℂ] ℂ)
  | gauge (function : GlobalPhysicalGaugeFunction)

def rawFieldExecute (operation : RawFieldOperation Ω n)
    (x : RawFormedFieldSource a s Ω n I) : Option (RawFormedFieldSource a s Ω n I) :=
  match operation with
  | .legacy op => (baseStep a s Ω n op x.base).map (fun base => {x with base := base})
  | .compare form threshold =>
      (baseStep a s Ω n (.old (.extend
        ((form (physicalResponse (formedConnectionJet x.point x.potential))).re - threshold)))
        x.base).map (fun base => {x with base := base})
  | .chargeNative form =>
      (baseStep a s Ω n (.native [.scale
        (form (physicalResponse (formedConnectionJet x.point x.potential)))]) x.base).map
        (fun base => {x with base := base})
  | .gauge g => some (rawFieldGauge a s Ω n I g x)

def fieldReceiverCode (p : CoordinatePoint) : RawFieldOperation Ω n →
    List (ResponseOperation Ω n PhysicalFieldResponse)
  | .legacy op => [.legacy op]
  | .compare form threshold => [.compare form threshold]
  | .chargeNative form => [.chargeNative form]
  | .gauge g => forwardWord Ω n (Fin 4) PhysicalConnectionRing
      (physicalFrame (realizedSMFrameJet originalCoordinateDirection p (g.at p)))

theorem actual_raw_field_primitive_square (operation : RawFieldOperation Ω n)
    (x : RawFormedFieldSource a s Ω n I) :
    (rawFieldExecute a s Ω n I operation x).map (fieldProjection a s Ω n I) =
      run a s Ω n PhysicalFieldResponse (NeutralSource a s Ω n I)
        (fieldReceiverCode Ω n x.point operation) (fieldProjection a s Ω n I x) := by
  cases operation with
  | legacy op =>
      simp [rawFieldExecute, fieldProjection, fieldReceiverCode, run,
        SSMOriginalReceivingRawResponseGrammar.execute,
        Option.map_map, Function.comp_def]
  | compare form threshold =>
      simp [rawFieldExecute, fieldProjection, fieldReceiverCode, run,
        SSMOriginalReceivingRawResponseGrammar.execute,
        Option.map_map, Function.comp_def]
  | chargeNative form =>
      simp [rawFieldExecute, fieldProjection, fieldReceiverCode, run,
        SSMOriginalReceivingRawResponseGrammar.execute,
        Option.map_map, Function.comp_def]
  | gauge g =>
      rw [rawFieldExecute, Option.map_some, actual_function_source_jet_receiver_square]
      exact (actual_forward_word a s Ω n (Fin 4) PhysicalConnectionRing
        (NeutralSource a s Ω n I) _ _).symm

theorem actual_raw_field_probe_domain
    (form : PhysicalFieldResponse →ₗ[ℂ] ℂ) (threshold : ℝ)
    (x : RawFormedFieldSource a s Ω n I) :
    (rawFieldExecute a s Ω n I (.compare form threshold) x).isSome = true ↔
      threshold ≤ (form (physicalResponse (formedConnectionJet x.point x.potential))).re := by
  simp [rawFieldExecute, baseStep, OperationalSR.networkOperation,
    OperationalSR.networkDataOperation, sub_nonneg]

theorem actual_raw_field_gauge_preserves_entire_base (g : GlobalPhysicalGaugeFunction)
    (x : RawFormedFieldSource a s Ω n I) :
    (rawFieldGauge a s Ω n I g x).base = x.base ∧
    (rawFieldGauge a s Ω n I g x).neutralCargo = x.neutralCargo ∧
    (rawFieldGauge a s Ω n I g x).point = x.point := ⟨rfl, rfl, rfl⟩

theorem actual_raw_field_gauge_same_eh_readout (law : LocalLaw.LocalLawParameters)
    (g : GlobalPhysicalGaugeFunction) (x : RawFormedFieldSource a s Ω n I) :
    physicalFieldReadout a s Ω n I law (fieldProjection a s Ω n I
        (rawFieldGauge a s Ω n I g x)) x.point =
      physicalFieldReadout a s Ω n I law (fieldProjection a s Ω n I x) x.point := by
  rw [actual_function_source_jet_receiver_square]
  exact actual_operative_gauge_readout_square a s Ω n I law _ _ x.point

end AASCKleinGordon.StructuralSM.PhysicalOperative
