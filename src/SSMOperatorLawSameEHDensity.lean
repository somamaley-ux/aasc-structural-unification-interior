import SSMOperatorLawFermionFiltration
import SSMFermionJetDensityCurrent

/-! The canonical-weight receipt for the actual same-EH kinetic density.
The admitted metric/frame and its literal volume remain fixed source
operands. No source admission or global spin/PDE conclusion is inferred. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorLaw
open GradedGauge AASCSemanticExhaustion AASCMetricConstruction
open OperatorCharge
universe u

theorem actual_same_eh_fermion_density_mem (I : Type u) [Fintype I]
    {Ω : TopologicalSpace.Opens CoordinatePoint} (H : MetricSourceProbe Ω)
    (inside : H ∈ wickOriginalMetricNeighborhood Ω) (p : CoordinatePoint)
    (A : FermionConnectionOperand I) :
    fermionLawToRaw I (fermionEHKineticDensity I H inside p A) ∈
      twiceCanonicalSpan I 8 := by
  unfold fermionEHKineticDensity
  rw [map_smul]
  exact (twiceCanonicalSpan I 8).smul_mem _ (actual_fermion_kinetic_mem I _ A)

end AASCKleinGordon.StructuralSM.OperatorLaw
