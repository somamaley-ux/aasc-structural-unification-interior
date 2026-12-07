import SSMRetainedPreparedSource

/-! Operative source-neutral response grammar, before any response basis,
dimension, chirality, tensor decomposition, or SM label. V is a raw complex
module and M is retained raw original cargo, with no admission fields. Actual
native/old/metric primitives are retained. All linear forms and real thresholds
are syntactic raw comparison operands; their coupling executes the EXISTING
old.extend primitive. Thus response changes actual old continuation eligibility.
This is a new declared source grammar, not a claim that every mathematical
linear form has already received original physical probe standing. In particular,
no PSM3 alpha or complete original loop/probe receiver is assumed or certified.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSMOriginalReceivingRawResponseGrammar
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawProfile SSMOriginalSourceRawAdmission
attribute [local instance] Classical.propDecidable

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)

structure Base where
  native : SSMOriginalSourceRawPreparation.History
  old : NetworkSource a s Ω n

def baseGate (x : Base a s Ω n) : Prop :=
  NativeUseGate a x.native ∧ networkSound a s Ω n x.old.data

def baseStep (operation : SourceOperation Ω n) (x : Base a s Ω n) : Option (Base a s Ω n) :=
  match operation with
  | .old op => (networkOperation a s Ω n op x.old).map (fun old => {x with old := old})
  | .native word => if NativeUseGate a x.native ∧ NativeGuard a x.native word then
      some {x with native := SSMOriginalSourceRawPreparation.append x.native word} else none
  | .varyMetric K => if h : x.old.data.metric.val + K ∈ wickOriginalMetricNeighborhood Ω then
      some {x with old := {x.old with data := {x.old.data with metric := ⟨_,h⟩}}} else none

def fromRetained {I : Type} [Fintype I] (x : RawDiagramSource a s Ω n I) : Base a s Ω n :=
  ⟨x.native,x.old⟩

theorem actual_original_primitive_square {I : Type} [Fintype I]
    (operation : SourceOperation Ω n) (x : RawDiagramSource a s Ω n I) :
    baseStep a s Ω n operation (fromRetained a s Ω n x) =
      (RetainedSource.execute a s Ω n I operation x).map (fromRetained a s Ω n) := by
  cases operation with
  | old op => simp [baseStep,RetainedSource.execute,fromRetained,Option.map_map,Function.comp_def]
  | native word =>
      by_cases positive : NativeUseGate a x.native ∧ NativeGuard a x.native word
      · simp [baseStep,RetainedSource.execute,fromRetained,positive]
      · simp [baseStep,RetainedSource.execute,fromRetained,positive]
  | varyMetric K =>
      by_cases positive : x.old.data.metric.val + K ∈ wickOriginalMetricNeighborhood Ω
      · simp [baseStep,RetainedSource.execute,fromRetained,positive]
      · simp [baseStep,RetainedSource.execute,fromRetained,positive]

theorem actual_base_step_preserves_gate (operation : SourceOperation Ω n) (x y : Base a s Ω n)
    (positive : baseGate a s Ω n x) (success : baseStep a s Ω n operation x = some y) :
    baseGate a s Ω n y := by
  cases operation with
  | old op =>
      cases result : networkOperation a s Ω n op x.old with
      | none => simp [baseStep,result] at success
      | some old =>
          simp only [baseStep,result,Option.map_some,Option.some.injEq] at success
          subst y
          exact ⟨positive.1,network_operation_preserves_actual_sound_region a s Ω n op x.old old positive.2 result⟩
  | native word =>
      simp only [baseStep] at success
      split_ifs at success with admitted
      · cases success
        exact ⟨(native_gate_append_square a x.native word).mpr admitted,positive.2⟩
  | varyMetric K =>
      simp only [baseStep] at success
      split_ifs at success with admitted
      · cases success
        exact positive

variable (V M : Type) [AddCommGroup V] [Module ℂ V]

structure RawSource where
  base : Base a s Ω n
  retained : M
  response : V

inductive ResponseOperation where
  | legacy (operation : SourceOperation Ω n)
  | linear (operation : V →ₗ[ℂ] V)
  | translate (value : V)
  | compare (form : V →ₗ[ℂ] ℂ) (threshold : ℝ)
  | chargeNative (form : V →ₗ[ℂ] ℂ)

def gate (x : RawSource a s Ω n V M) : Prop := baseGate a s Ω n x.base

def execute (operation : ResponseOperation Ω n V) (x : RawSource a s Ω n V M) :
    Option (RawSource a s Ω n V M) :=
  match operation with
  | .legacy op => (baseStep a s Ω n op x.base).map (fun base => {x with base := base})
  | .linear op => some {x with response := op x.response}
  | .translate value => some {x with response := x.response + value}
  | .compare form threshold =>
      (baseStep a s Ω n (.old (.extend ((form x.response).re - threshold))) x.base).map
        (fun base => {x with base := base})
  | .chargeNative form =>
      (baseStep a s Ω n (.native [.scale (form x.response)]) x.base).map
        (fun base => {x with base := base})

theorem actual_response_comparison_domain (form : V →ₗ[ℂ] ℂ) (threshold : ℝ)
    (x : RawSource a s Ω n V M) :
    (execute a s Ω n V M (.compare form threshold) x).isSome = true ↔
      threshold ≤ (form x.response).re := by
  simp [execute,baseStep,networkOperation,networkDataOperation,sub_nonneg]

theorem actual_response_native_charge_domain (form : V →ₗ[ℂ] ℂ)
    (x : RawSource a s Ω n V M) :
    (execute a s Ω n V M (.chargeNative form) x).isSome = true ↔
      NativeUseGate a x.base.native ∧ NativeGuard a x.base.native [.scale (form x.response)] := by
  simp [execute,baseStep]

theorem actual_response_step_preserves_gate (operation : ResponseOperation Ω n V)
    (x y : RawSource a s Ω n V M) (positive : gate a s Ω n V M x)
    (success : execute a s Ω n V M operation x = some y) : gate a s Ω n V M y := by
  cases operation with
  | linear op => cases success; exact positive
  | translate value => cases success; exact positive
  | legacy op =>
      cases result : baseStep a s Ω n op x.base with
      | none => simp [execute,result] at success
      | some base =>
          simp only [execute,result,Option.map_some,Option.some.injEq] at success
          subst y
          exact actual_base_step_preserves_gate a s Ω n op x.base base positive result
  | compare form threshold =>
      cases result : baseStep a s Ω n (.old (.extend ((form x.response).re-threshold))) x.base with
      | none => simp [execute,result] at success
      | some base =>
          simp only [execute,result,Option.map_some,Option.some.injEq] at success
          subst y
          exact actual_base_step_preserves_gate a s Ω n _ x.base base positive result
  | chargeNative form =>
      cases result : baseStep a s Ω n (.native [.scale (form x.response)]) x.base with
      | none => simp [execute,result] at success
      | some base =>
          simp only [execute,result,Option.map_some,Option.some.injEq] at success
          subst y
          exact actual_base_step_preserves_gate a s Ω n _ x.base base positive result

def run : List (ResponseOperation Ω n V) → RawSource a s Ω n V M → Option (RawSource a s Ω n V M)
  | [],x => some x
  | op::rest,x => (execute a s Ω n V M op x).bind (run rest)

def firstFailure : List (ResponseOperation Ω n V) → RawSource a s Ω n V M → Option Nat
  | [],_ => none
  | op::rest,x => match execute a s Ω n V M op x with
    | none => some 0
    | some y => (firstFailure rest y).map Nat.succ

end SSMOriginalReceivingRawResponseGrammar
