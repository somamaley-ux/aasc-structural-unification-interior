import SSMOriginalReceivingNativeWeylLiveness
import SSMRawComparisonActualSource

/-! Actual neutral grammar -> native Weyl comparison -> internally formed
minimal root support. J is the original Schwartz label type; no finite label
alphabet or root-count input occurs. The receiving finite law ports keep the
LITERAL native/old Base from this operative source. The full original response
source remains a separate retained first projection, so its carrier/probes are
not discarded by finite root selection. This is an actual source/law extension,
not yet full original A1--A6/PSM physical admission or a proof that Weyl probes
exhaust the original Omega slot. Minimal support existence does not choose a
canonical/equivariant rich-support selector. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped SchwartzMap
namespace SSMOriginalReceivingNativeWeylRoots
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.AnonymousNeutral
open AASCKleinGordon.StructuralSM.RawComparisonReception
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open SSMOriginalReceivingRawResponseGrammar SSMOriginalReceivingNativeWeylComparison
open SSMOriginalReceivingNativeWeylLiveness
attribute [local instance] Classical.propDecidable

variable (a : Parameters)

def originalComparison : RawComparisonData Label where
  value g h := Additive.ofMul (edgePhase a g h)
  diagonal g := actual_edge_diagonal a g
  reversal g h := actual_edge_reversal a h g

theorem actual_original_comparison_live : ¬(rawComparison (originalComparison a)).doubled.IsGradient := by
  apply raw_holonomy_implies_live (originalComparison a) 0
    SSMOriginalSourceConcretePreparedWitness.mode
    (partner a SSMOriginalSourceConcretePreparedWitness.mode)
  intro zero
  have multiplicative := congrArg (fun phase : PhaseAdditive => (Additive.toMul phase : unitary ℂ)) zero
  change (edgePhase a 0 SSMOriginalSourceConcretePreparedWitness.mode *
    edgePhase a SSMOriginalSourceConcretePreparedWitness.mode (partner a SSMOriginalSourceConcretePreparedWitness.mode) *
    edgePhase a (partner a SSMOriginalSourceConcretePreparedWitness.mode) 0) *
    (edgePhase a 0 SSMOriginalSourceConcretePreparedWitness.mode *
    edgePhase a SSMOriginalSourceConcretePreparedWitness.mode (partner a SSMOriginalSourceConcretePreparedWitness.mode) *
    edgePhase a (partner a SSMOriginalSourceConcretePreparedWitness.mode) 0) = 1 at multiplicative
  exact actual_doubled_comparison_nontrivial a SSMOriginalSourceConcretePreparedWitness.mode
    SSMOriginalSourceConcretePreparedWitness.mode_nonzero (by simpa only [pow_two] using multiplicative)

abbrev NativeRoot := FormedRoot (originalComparison a) (actual_original_comparison_live a)

theorem actual_root_count_derived : Fintype.card (NativeRoot a) = 3 :=
  formed_root_count_is_output (originalComparison a) (actual_original_comparison_live a)

theorem actual_root_inclusion_preserves_original_labels :
    Function.Injective (fun i : NativeRoot a => i.val) := Subtype.val_injective

variable (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)

def receive (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ}) :
    NeutralSource a s Ω n (NativeRoot a) where
  native := x.base.native
  old := x.base.old
  phases := originalPhases (formedArchitecture (originalComparison a) (actual_original_comparison_live a))
  basis := originalFamilyBasisOfFive 1
  massScale := μ

def jointSource (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ}) :=
  (x,receive a s Ω n M x μ)

theorem actual_source_response_projection (x : RawSource a s Ω n (FockHilbert a) M)
    (μ : {μ : ℝ // 0 < μ}) : (jointSource a s Ω n M x μ).1 = x := rfl

theorem actual_source_base_readback (x : RawSource a s Ω n (FockHilbert a) M)
    (μ : {μ : ℝ // 0 < μ}) :
    fromRetained a s Ω n (neutralToRaw a s Ω n (NativeRoot a) (receive a s Ω n M x μ)) = x.base := by
  cases x
  rfl

theorem actual_received_gate_iff_original_gate (x : RawSource a s Ω n (FockHilbert a) M)
    (μ : {μ : ℝ // 0 < μ}) :
    neutralSourceGate a s Ω n (NativeRoot a) (receive a s Ω n M x μ) ↔
      gate a s Ω n (FockHilbert a) M x := Iff.rfl

theorem actual_formed_phase_is_original_operator_phase (x : RawSource a s Ω n (FockHilbert a) M)
    (μ : {μ : ℝ // 0 < μ}) (i j : NativeRoot a) :
    (receive a s Ω n M x μ).phases.value i j = weylPhase a i.val j.val := rfl

theorem actual_formed_phase_has_fixed_original_readback
    (x : RawSource a s Ω n (FockHilbert a) M) (nonzero : x.response ≠ 0)
    (μ : {μ : ℝ // 0 < μ}) (i j : NativeRoot a) :
    (receive a s Ω n M x μ).phases.value i j = phaseReadback a i.val j.val x.response :=
  (actual_phase_extracted_from_two_fixed_original_paths a i.val j.val x.response nonzero).symm

end SSMOriginalReceivingNativeWeylRoots
