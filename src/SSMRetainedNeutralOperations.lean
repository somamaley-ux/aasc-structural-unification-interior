import SSMRetainedNeutralSource

/-! Actual old/native/metric operations on the same charged/neutral source.
The family parameters, phases and linked basis stay fixed during apparatus
operations. No new Higgs or neutral test restricts an old operation's domain. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR GenerationPacket
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def neutralExecute (op : SourceOperation Ω n) (x : NeutralSource a s Ω n I) :
    Option (NeutralSource a s Ω n I) :=
  (execute a s Ω n I op (neutralToRaw a s Ω n I x)).map
    (fun y => {x with native := y.native,old := y.old})

theorem neutral_operation_exact_raw_square (op : SourceOperation Ω n)
    (x : NeutralSource a s Ω n I) :
    (neutralExecute a s Ω n I op x).map (neutralToRaw a s Ω n I) =
      execute a s Ω n I op (neutralToRaw a s Ω n I x) := by
  unfold neutralExecute
  rw [Option.map_map]
  cases h : execute a s Ω n I op (neutralToRaw a s Ω n I x) with
  | none => rfl
  | some y =>
      simp only [Option.map_some,Option.some.injEq]
      have coefficients := every_operation_preserves_coefficients a s Ω n I op
        (neutralToRaw a s Ω n I x) y h
      cases y with
      | mk native old coeff =>
          change coeff = representedChargedParameters a s Ω n I x at coefficients
          change RawDiagramSource.mk native old (representedChargedParameters a s Ω n I x) =
            RawDiagramSource.mk native old coeff
          rw [coefficients]

def neutralSourceGate (x : NeutralSource a s Ω n I) : Prop :=
  sourceGate a s Ω n I (neutralToRaw a s Ω n I x)

theorem neutral_operation_preserves_source_gate (op : SourceOperation Ω n)
    (x y : NeutralSource a s Ω n I) (positive : neutralSourceGate a s Ω n I x)
    (success : neutralExecute a s Ω n I op x = some y) : neutralSourceGate a s Ω n I y := by
  have square := neutral_operation_exact_raw_square a s Ω n I op x
  rw [success,Option.map_some] at square
  exact operation_preserves_source_gate a s Ω n I op _ _ positive square.symm

theorem neutral_old_operation_domain_exact (op : NetworkOperation n)
    (x : NeutralSource a s Ω n I) :
    (neutralExecute a s Ω n I (.old op) x).isSome = true ↔
      (networkOperation a s Ω n op x.old).isSome = true := by
  simp [neutralExecute,old_operation_domain,neutralToRaw]

theorem all_apparatus_operations_retain_same_family_use (law : LocalLaw.LocalLawParameters)
    (op : SourceOperation Ω n) (x y : NeutralSource a s Ω n I)
    (success : neutralExecute a s Ω n I op x = some y) (expression : OriginalFamilyUse I) :
    sourceFamilyUse a s Ω n I law y expression = sourceFamilyUse a s Ω n I law x expression := by
  unfold neutralExecute at success
  cases h : execute a s Ω n I op (neutralToRaw a s Ω n I x) with
  | none => simp [h] at success
  | some z =>
      simp only [h,Option.map_some,Option.some.injEq] at success
      subst y
      rfl

theorem neutral_metric_operation_recomputes_same_operand (K : MetricSourceProbe Ω)
    (x y : NeutralSource a s Ω n I)
    (success : neutralExecute a s Ω n I (.varyMetric K) x = some y) :
    currentMetric a s Ω n I (neutralToRaw a s Ω n I y) =
      originalEHActMetric (x.old.data.metric.val + K) := by
  have square := neutral_operation_exact_raw_square a s Ω n I (.varyMetric K) x
  rw [success,Option.map_some] at square
  exact metric_operation_recomputes_actual_metric a s Ω n I K _ _ square.symm

def preparedNeutralSource (z : EdgePhases I) (F : OriginalFamilyBasis I)
    (μ : {μ : ℝ // 0 < μ}) : NeutralSource a s Ω n I :=
  let raw := preparedRawSource a s Ω n I (chargedParameters z)
  ⟨raw.native,raw.old,z,F,μ⟩

theorem prepared_neutral_source_gate (z : EdgePhases I) (F : OriginalFamilyBasis I)
    (μ : {μ : ℝ // 0 < μ}) :
    neutralSourceGate a s Ω n I (preparedNeutralSource a s Ω n I z F μ) :=
  prepared_raw_source_gate a s Ω n I (chargedParameters z)

end AASCKleinGordon.StructuralSM.RetainedSource
