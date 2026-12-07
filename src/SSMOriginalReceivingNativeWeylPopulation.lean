import SSMOriginalReceivingNativeWeylRoots

/-! Concrete population of the source response from the SAME retained
native original preparation. This module separates population from optional
extra analytic probe elaboration. Nonzero is proved by the accepted injective
finite-core embedding. No supplied standing/admission or nonzero certificate.
The native reference memory and current response are explicitly distinct ports.
No occupied-particle interpretation follows merely from nonzero. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingNativeWeylPopulation
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingRawResponseGrammar SSMOriginalReceivingNativeWeylRoots
attribute [local instance] Classical.propDecidable

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)

def preparedResponse : FockHilbert a :=
  finiteParticleCoreToFock a (SSMOriginalSourceOneModeRepair.source a SSMOriginalSourceConcretePreparedWitness.mode)

theorem actual_prepared_response_nonzero : preparedResponse a ≠ 0 := by
  intro zero
  apply SSMOriginalSourceOneModeRepair.source_nonzero a
    SSMOriginalSourceConcretePreparedWitness.mode SSMOriginalSourceConcretePreparedWitness.mode_nonzero
  exact finiteParticleCoreToFock_injective a (zero.trans (map_zero _).symm)

def preparedSource {I : Type} [Fintype I] (Y : ChargedSM.YukawaParameters I) (retained : M) :
    RawSource a s Ω n (FockHilbert a) M :=
  ⟨fromRetained a s Ω n (preparedRawSource a s Ω n I Y),retained,preparedResponse a⟩

theorem actual_prepared_source_gate {I : Type} [Fintype I]
    (Y : ChargedSM.YukawaParameters I) (retained : M) :
    gate a s Ω n (FockHilbert a) M (preparedSource a s Ω n M Y retained) :=
  prepared_raw_source_gate a s Ω n I Y

theorem actual_preparation_reference_is_same_native_original {I : Type} [Fintype I]
    (Y : ChargedSM.YukawaParameters I) (retained : M) :
    (preparedSource a s Ω n M Y retained).response =
      finiteParticleCoreToFock a (preparedSource a s Ω n M Y retained).base.native.original := rfl

theorem actual_received_prepared_source_positive {I : Type} [Fintype I]
    (Y : ChargedSM.YukawaParameters I) (retained : M) (μ : {μ : ℝ // 0 < μ}) :
    neutralSourceGate a s Ω n (NativeRoot a)
      (receive a s Ω n M (preparedSource a s Ω n M Y retained) μ) :=
  actual_prepared_source_gate a s Ω n M Y retained

end SSMOriginalReceivingNativeWeylPopulation
