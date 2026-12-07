import SSMFermionJetGaugeCharges
import SSMRetainedAllSpeciesGaugeInfinitesimals

/-! Full five-species nonabelian torus potentials derived from actual
unitary group curves. Inactive factors and the contragredient color signs
are inherited from proved representation calculations, not set to zero
to manufacture the desired current. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open RetainedSource RetainedSource.GaugeFactorCommutant RetainedSource.GaugeTori
open ActualGauge LocalLaw
universe u
variable (I : Type u)

theorem fermion_species_matrix_path_derivative (G : ℝ → SMGroup)
    (D : ∀ f : ChiralSpecies,Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ)
    (hd : ∀ f x y,HasDerivAt (fun t : ℝ => actualChiralCoordinateMatrix f (G t) x y)
      (D f x y) 0) (a b : FermionInternalIndex I) :
    HasDerivAt (fun t : ℝ => fermionActualGaugeMatrix I (G t) a b)
      (fermionSpeciesMatrix I D a b) 0 := by
  obtain ⟨⟨f,i,x⟩,rfl⟩ := (fermionSpeciesCoordinates I).symm.surjective a
  obtain ⟨⟨g,j,y⟩,rfl⟩ := (fermionSpeciesCoordinates I).symm.surjective b
  change HasDerivAt
    (fun t : ℝ => fermionSpeciesMatrix I (fun f => actualChiralCoordinateMatrix f (G t))
      (fermionSpeciesSlot I f i x) (fermionSpeciesSlot I g j y))
    (fermionSpeciesMatrix I D (fermionSpeciesSlot I f i x) (fermionSpeciesSlot I g j y)) 0
  classical
  by_cases hfg : f=g
  · subst g
    simp_rw [fermion_species_matrix_entry]
    by_cases hij : i=j
    · simp only [hij,ite_true];exact hd f x y
    · simp only [hij,ite_false];exact hasDerivAt_const 0 0
  · simp_rw [fermion_species_matrix_other I _ f g hfg]
    exact hasDerivAt_const 0 0

def fermionRealWeightGenerator (w : ∀ f : ChiralSpecies,ChiralGaugeIndex f → ℝ) :
    Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ :=
  fermionSpeciesMatrix I (fun f => Matrix.diagonal (fun k => (w f k : ℂ)))

theorem fermion_real_weight_generator_hermitian
    (w : ∀ f : ChiralSpecies,ChiralGaugeIndex f → ℝ) :
    (fermionRealWeightGenerator I w).IsHermitian := by
  apply fermion_species_matrix_hermitian
  intro f
  ext x y
  by_cases hxy : x=y
  · subst y;simp [Matrix.conjTranspose_apply,Matrix.diagonal]
  · simp [Matrix.conjTranspose_apply,Matrix.diagonal,hxy,Ne.symm hxy]

theorem fermion_species_weight_infinitesimal_is_i_generator
    (w : ∀ f : ChiralSpecies,ChiralGaugeIndex f → ℝ) :
    fermionSpeciesMatrix I (fun f => Matrix.diagonal (fun k => (w f k : ℂ)*Complex.I))=
      Complex.I • fermionRealWeightGenerator I w := by
  change fermionSpeciesMatrix I _=Complex.I • fermionSpeciesMatrix I _
  rw [← fermion_species_matrix_smul]
  congr 1
  funext f
  ext x y
  simp [Matrix.diagonal,Matrix.smul_apply,mul_comm]

def fermionColorGenerator := fermionRealWeightGenerator I speciesColorWeight
def fermionWeakGenerator := fermionRealWeightGenerator I speciesWeakWeight

theorem fermion_color_generator_hermitian : (fermionColorGenerator I).IsHermitian :=
  fermion_real_weight_generator_hermitian I _

theorem fermion_weak_generator_hermitian : (fermionWeakGenerator I).IsHermitian :=
  fermion_real_weight_generator_hermitian I _

theorem fermion_actual_color_potential_entry_derivative (a b : FermionInternalIndex I) :
    HasDerivAt (fun t : ℝ => fermionActualGaugeMatrix I (colorTorus t,1,1) a b)
      (Complex.I*fermionColorGenerator I a b) 0 := by
  have h := fermion_species_matrix_path_derivative I (fun t => (colorTorus t,1,1))
    actualColorInfinitesimal actual_all_species_color_matrix_derivative a b
  change HasDerivAt _ (fermionSpeciesMatrix I
    (fun f => Matrix.diagonal (fun k => (speciesColorWeight f k : ℂ)*Complex.I)) a b) 0 at h
  rw [fermion_species_weight_infinitesimal_is_i_generator] at h
  simpa only [Matrix.smul_apply,smul_eq_mul,fermionColorGenerator] using h

theorem fermion_actual_weak_potential_entry_derivative (a b : FermionInternalIndex I) :
    HasDerivAt (fun t : ℝ => fermionActualGaugeMatrix I (1,weakTorus t,1) a b)
      (Complex.I*fermionWeakGenerator I a b) 0 := by
  have h := fermion_species_matrix_path_derivative I (fun t => (1,weakTorus t,1))
    actualWeakInfinitesimal actual_all_species_weak_matrix_derivative a b
  change HasDerivAt _ (fermionSpeciesMatrix I
    (fun f => Matrix.diagonal (fun k => (speciesWeakWeight f k : ℂ)*Complex.I)) a b) 0 at h
  rw [fermion_species_weight_infinitesimal_is_i_generator] at h
  simpa only [Matrix.smul_apply,smul_eq_mul,fermionWeakGenerator] using h

theorem fermion_actual_inverse_color_potential_entry_derivative (a b : FermionInternalIndex I) :
    HasDerivAt (fun t : ℝ => fermionActualGaugeMatrix I ((colorTorus t,1,1)⁻¹) a b)
      (-Complex.I*fermionColorGenerator I a b) 0 := by
  have h := (fermion_actual_color_potential_entry_derivative I a b).scomp_of_eq (0:ℝ)
    ((hasDerivAt_id (0:ℝ)).neg) (by simp)
  simpa [Function.comp_def,actual_color_torus_negative_is_group_inverse] using h

theorem fermion_actual_inverse_weak_potential_entry_derivative (a b : FermionInternalIndex I) :
    HasDerivAt (fun t : ℝ => fermionActualGaugeMatrix I ((1,weakTorus t,1)⁻¹) a b)
      (-Complex.I*fermionWeakGenerator I a b) 0 := by
  have h := (fermion_actual_weak_potential_entry_derivative I a b).scomp_of_eq (0:ℝ)
    ((hasDerivAt_id (0:ℝ)).neg) (by simp)
  simpa [Function.comp_def,actual_weak_torus_negative_is_group_inverse] using h

theorem fermion_color_generator_anchor (i : I) :
    fermionColorGenerator I (fermionSpeciesSlot I .quarkDoublet i (0,0))
      (fermionSpeciesSlot I .quarkDoublet i (0,0))=1 := by
  rw [fermionColorGenerator,fermionRealWeightGenerator,fermion_species_matrix_entry]
  norm_num [speciesColorWeight,colorWeights]

theorem fermion_weak_generator_anchor (i : I) :
    fermionWeakGenerator I (fermionSpeciesSlot I .quarkDoublet i (0,0))
      (fermionSpeciesSlot I .quarkDoublet i (0,0))=1 := by
  rw [fermionWeakGenerator,fermionRealWeightGenerator,fermion_species_matrix_entry]
  norm_num [speciesWeakWeight,weakWeights]

end AASCKleinGordon.StructuralSM.GradedGauge
