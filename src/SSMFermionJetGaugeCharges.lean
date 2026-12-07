import SSMFermionJetGaugeCoordinates

/-! The Hermitian potential is derived from the ACTUAL unitary-curve
derivative. Its phase is fixed: T=-i dρ for the forward representation,
while the inverse coordinate-pullback derivative is -i T. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open RetainedSource RetainedSource.GaugeFactorCommutant RetainedSource.GaugeTori
open ActualGauge LocalLaw
universe u
variable (I : Type u)

theorem fermion_species_matrix_smul (z : ℂ)
    (M : ∀ f : ChiralSpecies, Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ) :
    fermionSpeciesMatrix I (fun f => z • M f)=z • fermionSpeciesMatrix I M := by
  classical
  ext a b
  simp only [fermionSpeciesMatrix,Matrix.submatrix_apply,Matrix.blockDiagonal'_apply,
    Matrix.of_apply,Matrix.smul_apply]
  split_ifs <;> simp_all

theorem fermion_species_matrix_hermitian
    (M : ∀ f : ChiralSpecies, Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ)
    (h : ∀ f,(M f).IsHermitian) : (fermionSpeciesMatrix I M).IsHermitian := by
  classical
  ext a b
  obtain ⟨⟨f,i,x⟩,rfl⟩ := (fermionSpeciesCoordinates I).symm.surjective a
  obtain ⟨⟨g,j,y⟩,rfl⟩ := (fermionSpeciesCoordinates I).symm.surjective b
  change star (fermionSpeciesMatrix I M (fermionSpeciesSlot I g j y) (fermionSpeciesSlot I f i x))=
    fermionSpeciesMatrix I M (fermionSpeciesSlot I f i x) (fermionSpeciesSlot I g j y)
  by_cases hfg : f=g
  · subst g
    rw [fermion_species_matrix_entry,fermion_species_matrix_entry]
    by_cases hij : i=j
    · subst j
      simp only [ite_true]
      exact congrArg (fun N => N x y) (h f)
    · simp [hij,Ne.symm hij]
  · rw [fermion_species_matrix_other I _ g f (Ne.symm hfg),
      fermion_species_matrix_other I _ f g hfg,star_zero]

def fermionHyperchargeGenerator :
    Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ :=
  fermionSpeciesMatrix I (fun f => Matrix.diagonal (fun _ => (hypercharge f : ℂ)))

theorem fermion_hypercharge_generator_hermitian : (fermionHyperchargeGenerator I).IsHermitian := by
  apply fermion_species_matrix_hermitian
  intro f
  ext x y
  by_cases hxy : x=y
  · subst y;simp [Matrix.conjTranspose_apply,Matrix.diagonal]
  · simp [Matrix.conjTranspose_apply,Matrix.diagonal,hxy,Ne.symm hxy]

theorem fermion_hypercharge_infinitesimal_is_i_generator :
    fermionActualHyperchargeInfinitesimal I=Complex.I • fermionHyperchargeGenerator I := by
  change fermionSpeciesMatrix I actualHyperchargeInfinitesimal=
    Complex.I • fermionSpeciesMatrix I (fun f => Matrix.diagonal (fun _ => (hypercharge f : ℂ)))
  rw [← fermion_species_matrix_smul]
  congr 1
  funext f
  ext x y
  simp [actualHyperchargeInfinitesimal,Matrix.diagonal,Matrix.smul_apply,mul_comm]

theorem fermion_hypercharge_generator_is_minus_i_infinitesimal :
    fermionHyperchargeGenerator I=(-Complex.I) • fermionActualHyperchargeInfinitesimal I := by
  rw [fermion_hypercharge_infinitesimal_is_i_generator,smul_smul]
  simp [Complex.I_mul_I]

theorem fermion_actual_hypercharge_potential_entry_derivative
    (a b : FermionInternalIndex I) :
    HasDerivAt (fun t : ℝ => fermionActualGaugeMatrix I (1,1,phase t) a b)
      (Complex.I*fermionHyperchargeGenerator I a b) 0 := by
  simpa only [fermion_hypercharge_infinitesimal_is_i_generator,Matrix.smul_apply,smul_eq_mul]
    using fermion_actual_hypercharge_entry_derivative I a b

theorem fermion_actual_inverse_hypercharge_potential_entry_derivative
    (a b : FermionInternalIndex I) :
    HasDerivAt (fun t : ℝ => fermionActualGaugeMatrix I ((1,1,phase t)⁻¹) a b)
      (-Complex.I*fermionHyperchargeGenerator I a b) 0 := by
  simpa only [fermion_hypercharge_infinitesimal_is_i_generator,Matrix.smul_apply,
    smul_eq_mul,neg_mul] using fermion_actual_inverse_hypercharge_entry_derivative I a b

theorem fermion_hypercharge_generator_anchor (f : ChiralSpecies) (i : I) :
    fermionHyperchargeGenerator I (fermionSpeciesSlot I f i (chiralGaugeAnchor f))
      (fermionSpeciesSlot I f i (chiralGaugeAnchor f))=(hypercharge f : ℂ) := by
  rw [fermionHyperchargeGenerator,fermion_species_matrix_entry]
  simp

theorem fermion_hypercharge_generator_anchor_nonzero (f : ChiralSpecies) (i : I) :
    fermionHyperchargeGenerator I (fermionSpeciesSlot I f i (chiralGaugeAnchor f))
      (fermionSpeciesSlot I f i (chiralGaugeAnchor f))≠0 := by
  rw [fermion_hypercharge_generator_anchor]
  cases f <;> norm_num [hypercharge]

end AASCKleinGordon.StructuralSM.GradedGauge
