import SSMCustodialMatterConnectionAction
import SSMCustodialMatterInternalAction

/-! Equal reduced color operands yield the actual whole connection square.
The receiving theorem discharges equality from the original phase-zero target. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open Matrix LocalLaw GradedGauge CustodialScalar
open RetainedSource.GaugeFactorCommutant PhysicalOperative
universe u
variable (I : Type u) [Fintype I]

theorem internal_right_equal_species_square (R : SU2)
    (M : ∀ f : ChiralSpecies, Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ)
    (hUD : M .upConjugate=M .downConjugate)
    (x : FermionInternalIndex I → ℂ) :
    (fermionSpeciesMatrix I M).mulVec (internalRight I R x)=
      internalRight I R ((fermionSpeciesMatrix I M).mulVec x) := by
  classical
  funext k
  rcases k with ⟨i,c,w⟩ | (⟨i,w⟩ | (⟨i,c⟩ | (⟨i,c⟩ | i)))
  · change (fermionSpeciesMatrix I M).mulVec (internalRight I R x)
        (fermionSpeciesSlot I .quarkDoublet i (c,w))=
      (fermionSpeciesMatrix I M).mulVec x (fermionSpeciesSlot I .quarkDoublet i (c,w))
    rw [actual_species_row,actual_species_row]
    rfl
  · change (fermionSpeciesMatrix I M).mulVec (internalRight I R x)
        (fermionSpeciesSlot I .leptonDoublet i w)=
      (fermionSpeciesMatrix I M).mulVec x (fermionSpeciesSlot I .leptonDoublet i w)
    rw [actual_species_row,actual_species_row]
    rfl
  · change (fermionSpeciesMatrix I M).mulVec (internalRight I R x)
        (fermionSpeciesSlot I .upConjugate i c)=
      conjugateRightMatrix R 0 0 *
        ((fermionSpeciesMatrix I M).mulVec x (fermionSpeciesSlot I .upConjugate i c))+
      conjugateRightMatrix R 0 1 *
        ((fermionSpeciesMatrix I M).mulVec x (fermionSpeciesSlot I .downConjugate i c))
    rw [actual_species_row,actual_species_row,actual_species_row,← hUD]
    simp only [fermionSpeciesSlot,fermionSpeciesCoordinates,Equiv.coe_fn_symm_mk,internalRight]
    simp_rw [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  · change (fermionSpeciesMatrix I M).mulVec (internalRight I R x)
        (fermionSpeciesSlot I .downConjugate i c)=
      conjugateRightMatrix R 1 0 *
        ((fermionSpeciesMatrix I M).mulVec x (fermionSpeciesSlot I .upConjugate i c))+
      conjugateRightMatrix R 1 1 *
        ((fermionSpeciesMatrix I M).mulVec x (fermionSpeciesSlot I .downConjugate i c))
    rw [actual_species_row,actual_species_row,actual_species_row,hUD]
    simp only [fermionSpeciesSlot,fermionSpeciesCoordinates,Equiv.coe_fn_symm_mk,internalRight]
    simp_rw [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  · change (fermionSpeciesMatrix I M).mulVec (internalRight I R x)
        (fermionSpeciesSlot I .chargedConjugate i ())=
      (fermionSpeciesMatrix I M).mulVec x (fermionSpeciesSlot I .chargedConjugate i ())
    rw [actual_species_row,actual_species_row]
    rfl

theorem actual_phase_zero_internal_connection_square (R : SU2)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p)
    (mu : Fin 4) (x : FermionInternalIndex I → ℂ) :
    (fermionFormedConnection I p (phaseZeroConnection p A) mu).mulVec (internalRight I R x)=
      internalRight I R ((fermionFormedConnection I p (phaseZeroConnection p A) mu).mulVec x) :=
  internal_right_equal_species_square I R _ (actual_phase_zero_up_down_equal p A mu) x

end AASCKleinGordon.StructuralSM.CustodialMatter
