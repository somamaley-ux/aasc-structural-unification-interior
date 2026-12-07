import SSMA2NeutralPathTransport
import SSMA2PhysicalGaugeFrames
import SSMOriginalReceivingR3Interfaces

/-! Original enriched source execution supplies the actual R3 interface.
The projection is the independently existing neutralToRaw and literal word;
admission and the full lower boundary square are proved from the runner.
The neutral source is retained separately; it is not recovered from the raw
projection by assertion. Physical gauge transport is then evaluated on that
same witnessed interface. No full physical FD/RPI/site coverage is inferred.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceForwardGauge
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.SourceForwardTransport
open SSMOriginalReceivingR3Interfaces SSMOriginalReceivingWholeContexts
open SSMOriginalReceivingWholeRestoration
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]
attribute [local instance] Classical.propDecidable

def neutralTrace (x : NeutralSource a s Ω n I) (word : List (SourceOperation Ω n)) :
    MixedHistory a s Ω n I := ⟨neutralToRaw a s Ω n I x, word⟩

theorem original_neutral_trace_gate_exact (x : NeutralSource a s Ω n I)
    (word : List (SourceOperation Ω n)) :
    historyGate a s Ω n I (neutralTrace a s Ω n I x word) ↔
      neutralSourceGate a s Ω n I x ∧ (sourceRun a s Ω n I word x).isSome = true := by
  unfold historyGate neutralTrace neutralSourceGate
  rw [no_failure_iff_run_some]
  have square := congrArg Option.isSome (source_run_raw_square a s Ω n I word x)
  rw [Option.isSome_map] at square
  change (sourceGate a s Ω n I (neutralToRaw a s Ω n I x) ∧
    ∃ y, runWord a s Ω n I word (neutralToRaw a s Ω n I x) = some y) ↔ _
  rw [square]
  cases runWord a s Ω n I word (neutralToRaw a s Ω n I x) <;> simp

def actualSourceInterface (x y : NeutralSource a s Ω n I)
    (first second : List (SourceOperation Ω n))
    (positive : neutralSourceGate a s Ω n I x)
    (actual : sourceRun a s Ω n I (first ++ second) x = some y) :
    Interface a s Ω n I (neutralTrace a s Ω n I x first)
      (neutralTrace a s Ω n I x (first ++ second)) where
  word := second
  endpoint := rfl
  positive := (original_neutral_trace_gate_exact a s Ω n I x _).mpr
    ⟨positive, by rw [actual]; rfl⟩

theorem original_source_interface_joint_boundary (law : LocalLaw.LocalLawParameters)
    (x y : NeutralSource a s Ω n I) (first second : List (SourceOperation Ω n))
    (positive : neutralSourceGate a s Ω n I x)
    (actual : sourceRun a s Ω n I (first ++ second) x = some y) :
    (neutralTrace a s Ω n I x (first ++ second)).original =
        (neutralTrace a s Ω n I x first).original ∧
    profile a s Ω n I law (neutralTrace a s Ω n I x (first ++ second)) =
      shiftProfile a s Ω n I second (profile a s Ω n I law (neutralTrace a s Ω n I x first)) ∧
    historyFirstFailure a s Ω n I (neutralTrace a s Ω n I x first) = none ∧
    historyFirstFailure a s Ω n I (neutralTrace a s Ω n I x (first ++ second)) = none :=
  actual_interface_joint_boundary a s Ω n I law
    (actualSourceInterface a s Ω n I x y first second positive actual)

theorem original_interface_physical_transport_square (F : LocalFrame a s Ω n I)
    (x y : NeutralSource a s Ω n I) (first second : List (SourceOperation Ω n))
    (positive : neutralSourceGate a s Ω n I x)
    (actual : sourceRun a s Ω n I (first ++ second) x = some y)
    (value : ChargedSM.LawAlgebra I) :
    partialFrameTransport a s Ω n I F (neutralTrace a s Ω n I x first) second value =
      some (lawTransport a s Ω n I F (neutralTrace a s Ω n I x first)
        (neutralTrace a s Ω n I x (first ++ second)) value) := by
  have step := actualSourceInterface a s Ω n I x y first second positive actual
  unfold partialFrameTransport
  change (if historyGate a s Ω n I (neutralTrace a s Ω n I x (first ++ second)) then _ else _) = _
  rw [if_pos step.positive]
  rfl

theorem prepared_neutral_raw_source_square (z : GenerationPacket.EdgePhases I)
    (F : GenerationPacket.OriginalFamilyBasis I) (μ : {μ : ℝ // 0 < μ}) :
    neutralToRaw a s Ω n I (preparedNeutralSource a s Ω n I z F μ) =
      preparedRawSource a s Ω n I
        (representedChargedParameters a s Ω n I (preparedNeutralSource a s Ω n I z F μ)) := rfl

theorem actual_prepared_neutral_active_interface (z : GenerationPacket.EdgePhases I)
    (F : GenerationPacket.OriginalFamilyBasis I) (μ : {μ : ℝ // 0 < μ}) :
    ActiveInterface a s Ω n I
      (neutralTrace a s Ω n I (preparedNeutralSource a s Ω n I z F μ) [])
      (neutralTrace a s Ω n I (preparedNeutralSource a s Ω n I z F μ)
        (disturbanceWord Ω n)) := by
  unfold neutralTrace
  rw [prepared_neutral_raw_source_square]
  exact actual_perturbation_active_interface a s Ω n I _

end AASCKleinGordon.StructuralSM.SourceForwardGauge
