import SSMCustodialMatterRightPair
import SSMCustodialMatterFormedLimit

/-! The right action commutes with the actual reduced weak/color connection.
The equal up/down blocks are calculated from the original formed operand. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open Matrix LocalLaw GradedGauge
open RetainedSource.GaugeFactorCommutant PhysicalOperative
universe u
variable (I : Type u) [Fintype I]

theorem actual_species_row (M : ∀ f : ChiralSpecies,
    Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ)
    (x : FermionInternalIndex I → ℂ) (f : ChiralSpecies) (i : I)
    (a : ChiralGaugeIndex f) :
    (fermionSpeciesMatrix I M).mulVec x (fermionSpeciesSlot I f i a)=
      ∑ b, M f a b*x (fermionSpeciesSlot I f i b) := by
  classical
  unfold Matrix.mulVec dotProduct
  rw [← (fermionSpeciesCoordinates I).symm.sum_comp]
  simp [fermionSpeciesMatrix,fermionSpeciesSlot,Matrix.submatrix_apply,
    Matrix.blockDiagonal'_apply,Fintype.sum_sigma,Fintype.sum_prod_type]

end AASCKleinGordon.StructuralSM.CustodialMatter
