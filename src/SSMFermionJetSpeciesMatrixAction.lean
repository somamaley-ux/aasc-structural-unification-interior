import SSMFermionJetGaugeCoordinates

/-! Literal full-family block-matrix evaluation. This supplies the finite
sum square needed to connect actual component representations to the same
field generators; no image-coverage or exterior-basis premise is used. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open RetainedSource RetainedSource.GaugeFactorCommutant LocalLaw
universe u
variable (I : Type u) [Fintype I]

theorem fermion_species_matrix_action
    (M : ∀ f : ChiralSpecies,Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ)
    (v : FermionInternalIndex I → ℂ) (f : ChiralSpecies) (i : I) (x : ChiralGaugeIndex f) :
    (fermionSpeciesMatrix I M).mulVec v (fermionSpeciesSlot I f i x)=
      ∑ y : ChiralGaugeIndex f,M f x y*v (fermionSpeciesSlot I f i y) := by
  classical
  change (∑ b : FermionInternalIndex I,
    fermionSpeciesMatrix I M (fermionSpeciesSlot I f i x) b*v b)=_
  rw [← (fermionSpeciesCoordinates I).symm.sum_comp (fun b : FermionInternalIndex I =>
    fermionSpeciesMatrix I M (fermionSpeciesSlot I f i x) b*v b)]
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type]
  change (∑ g : ChiralSpecies,∑ j : I,∑ y : ChiralGaugeIndex g,
    fermionSpeciesMatrix I M (fermionSpeciesSlot I f i x) (fermionSpeciesSlot I g j y)*
      v (fermionSpeciesSlot I g j y))=_
  rw [Finset.sum_eq_single f]
  · simp_rw [fermion_species_matrix_entry]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h;simp [Ne.symm h]
    · intro h;exact False.elim (h (Finset.mem_univ i))
  · intro g _ h
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro y _
    rw [fermion_species_matrix_other I _ f g (Ne.symm h),zero_mul]
  · intro h;exact False.elim (h (Finset.mem_univ f))

end AASCKleinGordon.StructuralSM.GradedGauge
