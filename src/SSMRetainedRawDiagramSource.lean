import OSRNetworkLicensing
import SSMOriginalSourceRawAdmission
import SSMLocalLawParameters
import SSMChargedSMOperations
import SSMHiggsRadialPolynomial

/-! Actual raw operands for the structural-law/apparatus extension. There are
no admission or desired classifier fields. The native preparation and the old
one-particle/metric/clock source remain separately typed ports. No equality of
their quantum preparations or interacting evolution is asserted. The represented
law is computed from retained coefficients at the actual old metric operand.
Original lower-ledger admission is proved by separate receiving modules. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawProfile SSMOriginalSourceRawAdmission
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

structure RawDiagramSource (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint)
    (n : ℕ) (I : Type) [Fintype I] where
  native : History
  old : NetworkSource a s Ω n
  coefficients : ChargedSM.YukawaParameters I

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

def currentMetric (x : RawDiagramSource a s Ω n I) : MetricField :=
  originalEHActMetric x.old.data.metric.val

def chargedLaw (x : RawDiagramSource a s Ω n I) : ChargedSM.LawAlgebra I :=
  ChargedSM.chargedOperation I x.coefficients

def higgsPotential (law : LocalLaw.LocalLawParameters) (H : LocalLaw.Higgs.Doublet) : ℝ :=
  LocalLaw.Higgs.potential law.higgsLambda law.higgsV H

def sourceGate (x : RawDiagramSource a s Ω n I) : Prop :=
  NativeUseGate a x.native ∧ networkSound a s Ω n x.old.data

inductive SourceOperation (Ω : Opens CoordinatePoint) (n : ℕ) where
  | old : NetworkOperation n → SourceOperation Ω n
  | native : List Operation → SourceOperation Ω n
  | varyMetric : MetricSourceProbe Ω → SourceOperation Ω n

def execute (op : SourceOperation Ω n) (x : RawDiagramSource a s Ω n I) :
    Option (RawDiagramSource a s Ω n I) :=
  match op with
  | .old operation => (networkOperation a s Ω n operation x.old).map (fun y => {x with old := y})
  | .native word =>
      if NativeUseGate a x.native ∧ NativeGuard a x.native word then
        some {x with native := append x.native word}
      else none
  | .varyMetric K =>
      if h : x.old.data.metric.val + K ∈ wickOriginalMetricNeighborhood Ω then
        some {x with old := {x.old with data := {x.old.data with metric := ⟨_,h⟩}}}
      else none

theorem old_operation_exact (operation : NetworkOperation n)
    (x : RawDiagramSource a s Ω n I) :
    (execute a s Ω n I (.old operation) x).map RawDiagramSource.old =
      networkOperation a s Ω n operation x.old := by
  simp [execute, Option.map_map, Function.comp_def]

theorem old_operation_domain (operation : NetworkOperation n)
    (x : RawDiagramSource a s Ω n I) :
    (execute a s Ω n I (.old operation) x).isSome = true ↔
      (networkOperation a s Ω n operation x.old).isSome = true := by
  simp [execute]

theorem native_operation_domain (word : List Operation)
    (x : RawDiagramSource a s Ω n I) :
    (execute a s Ω n I (.native word) x).isSome = true ↔
      NativeUseGate a x.native ∧ NativeGuard a x.native word := by
  simp [execute]

theorem metric_operation_domain (K : MetricSourceProbe Ω)
    (x : RawDiagramSource a s Ω n I) :
    (execute a s Ω n I (.varyMetric K) x).isSome = true ↔
      x.old.data.metric.val + K ∈ wickOriginalMetricNeighborhood Ω := by
  simp [execute]

theorem every_operation_preserves_coefficients (op : SourceOperation Ω n)
    (x y : RawDiagramSource a s Ω n I) (success : execute a s Ω n I op x = some y) :
    y.coefficients = x.coefficients := by
  cases op with
  | old operation =>
      cases h : networkOperation a s Ω n operation x.old with
      | none => simp [execute,h] at success
      | some z => simp only [execute,h,Option.map_some,Option.some.injEq] at success
                  subst y
                  rfl
  | native word =>
      simp only [execute] at success
      split_ifs at success with admitted
      · cases success
        rfl
  | varyMetric K =>
      simp only [execute] at success
      split_ifs at success with admitted
      · cases success
        rfl

theorem actual_charged_law_retained (op : SourceOperation Ω n)
    (x y : RawDiagramSource a s Ω n I) (success : execute a s Ω n I op x = some y) :
    chargedLaw a s Ω n I y = chargedLaw a s Ω n I x := by
  unfold chargedLaw
  rw [every_operation_preserves_coefficients a s Ω n I op x y success]

theorem metric_operation_recomputes_actual_metric (K : MetricSourceProbe Ω)
    (x y : RawDiagramSource a s Ω n I)
    (success : execute a s Ω n I (.varyMetric K) x = some y) :
    currentMetric a s Ω n I y = originalEHActMetric (x.old.data.metric.val + K) := by
  simp only [execute] at success
  split_ifs at success with admitted
  · cases success
    rfl

theorem operation_preserves_source_gate (op : SourceOperation Ω n)
    (x y : RawDiagramSource a s Ω n I) (positive : sourceGate a s Ω n I x)
    (success : execute a s Ω n I op x = some y) : sourceGate a s Ω n I y := by
  cases op with
  | old operation =>
      cases h : networkOperation a s Ω n operation x.old with
      | none => simp [execute,h] at success
      | some z =>
          simp only [execute,h,Option.map_some,Option.some.injEq] at success
          subst y
          exact ⟨positive.1,network_operation_preserves_actual_sound_region a s Ω n
            operation x.old z positive.2 h⟩
  | native word =>
      simp only [execute] at success
      split_ifs at success with admitted
      · cases success
        exact ⟨(native_gate_append_square a x.native word).mpr admitted,positive.2⟩
  | varyMetric K =>
      simp only [execute] at success
      split_ifs at success with admitted
      · cases success
        exact positive

theorem every_successful_operation_retains_original_native_failure
    (op : SourceOperation Ω n) (x y : RawDiagramSource a s Ω n I) (index : Nat)
    (failed : failureReadout a x.native = some index)
    (success : execute a s Ω n I op x = some y) :
    failureReadout a y.native = some index := by
  cases op with
  | old operation =>
      cases h : networkOperation a s Ω n operation x.old with
      | none => simp [execute,h] at success
      | some z =>
          simp only [execute,h,Option.map_some,Option.some.injEq] at success
          subst y
          exact failed
  | native word =>
      simp only [execute] at success
      split_ifs at success with admitted
      · have impossible := admitted.1.2
        rw [failed] at impossible
        simp at impossible
  | varyMetric K =>
      simp only [execute] at success
      split_ifs at success with admitted
      · cases success
        exact failed

end AASCKleinGordon.StructuralSM.RetainedSource
