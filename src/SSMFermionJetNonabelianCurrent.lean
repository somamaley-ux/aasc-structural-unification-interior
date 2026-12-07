import SSMFermionJetWeylSpin
import SSMFermionJetNonabelianCharges
import SSMFermionJetVariationalReader

/-! Actual nonabelian current coefficients of the full received load.
The real/h.c. law is varied along the Hermitian generators computed from
actual color and weak group curves, with the dual-color signs retained. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open RetainedSource RetainedSource.GaugeFactorCommutant RetainedSource.GaugeTori LocalLaw
universe u
variable (I : Type u) [Fintype I]

def fermionRealWeightCurrent (w : ∀ f : ChiralSpecies,ChiralGaugeIndex f → ℝ) : FermionJetLaw I :=
  fermionRealCurrent I fermionWeylBarSigma
    (fermionTemporalPotential I (fermionRealWeightGenerator I w))

theorem fermion_real_weight_current_coefficient
    (w : ∀ f : ChiralSpecies,ChiralGaugeIndex f → ℝ)
    (f : ChiralSpecies) (i : I) (x : ChiralGaugeIndex f) :
    fermionCurrentCoefficient I (fermionSpeciesSlot I f i x,0) (fermionSpeciesSlot I f i x,0)
      (fermionRealWeightCurrent I w)=(w f x : ℂ) := by
  rw [fermionRealWeightCurrent,fermion_temporal_real_current_coefficient I _
    (fermion_real_weight_generator_hermitian I w)]
  rw [fermionRealWeightGenerator,fermion_species_matrix_entry]
  simp

theorem fermion_real_weight_current_nonzero
    (w : ∀ f : ChiralSpecies,ChiralGaugeIndex f → ℝ)
    (f : ChiralSpecies) (i : I) (x : ChiralGaugeIndex f) (hx : w f x≠0) :
    fermionRealWeightCurrent I w≠0 := by
  intro hz
  have h := fermion_real_weight_current_coefficient I w f i x
  rw [hz] at h
  have e : (w f x : ℂ)=0 := by
    simpa [fermionCurrentCoefficient,ChargedPolynomial.readOddPair] using h.symm
  exact hx (Complex.ofReal_eq_zero.mp e)

def fermionColorCurrent := fermionRealWeightCurrent I speciesColorWeight
def fermionWeakCurrent := fermionRealWeightCurrent I speciesWeakWeight

theorem fermion_color_current_coefficient (f : ChiralSpecies) (i : I) (x : ChiralGaugeIndex f) :
    fermionCurrentCoefficient I (fermionSpeciesSlot I f i x,0) (fermionSpeciesSlot I f i x,0)
      (fermionColorCurrent I)=(speciesColorWeight f x : ℂ) :=
  fermion_real_weight_current_coefficient I _ f i x

theorem fermion_weak_current_coefficient (f : ChiralSpecies) (i : I) (x : ChiralGaugeIndex f) :
    fermionCurrentCoefficient I (fermionSpeciesSlot I f i x,0) (fermionSpeciesSlot I f i x,0)
      (fermionWeakCurrent I)=(speciesWeakWeight f x : ℂ) :=
  fermion_real_weight_current_coefficient I _ f i x

theorem fermion_color_current_nonzero (i : I) : fermionColorCurrent I≠0 :=
  fermion_real_weight_current_nonzero I _ .quarkDoublet i (0,0) (by norm_num [speciesColorWeight,colorWeights])

theorem fermion_weak_current_nonzero (i : I) : fermionWeakCurrent I≠0 :=
  fermion_real_weight_current_nonzero I _ .quarkDoublet i (0,0) (by norm_num [speciesWeakWeight,weakWeights])

theorem fermion_neutral_left_lepton_has_weak_current (i : I) :
    fermionCurrentCoefficient I (fermionSpeciesSlot I .leptonDoublet i (0 : Fin 2),0)
      (fermionSpeciesSlot I .leptonDoublet i (0 : Fin 2),0) (fermionWeakCurrent I)=1 := by
  rw [fermion_weak_current_coefficient]
  norm_num [speciesWeakWeight,weakWeights]

theorem fermion_real_weight_current_is_actual_variation
    (A : FermionConnectionOperand I) (w : ∀ f : ChiralSpecies,ChiralGaugeIndex f → ℝ)
    (f : ChiralSpecies) (i : I) (x : ChiralGaugeIndex f) (t : ℝ) :
    HasDerivAt (fun r : ℝ => fermionCurrentCoefficient I
      (fermionSpeciesSlot I f i x,0) (fermionSpeciesSlot I f i x,0)
      (fermionRealKinetic I fermionWeylBarSigma
        (A+(r:ℂ) • fermionTemporalPotential I (fermionRealWeightGenerator I w)))) (w f x : ℂ) t := by
  have h := fermion_real_kinetic_reader_hasDerivAt I fermionWeylBarSigma A
    (fermionTemporalPotential I (fermionRealWeightGenerator I w)) fermion_weyl_bar_sigma_hermitian
    (fermion_temporal_potential_hermitian I _ (fermion_real_weight_generator_hermitian I w))
    (fermionSpeciesSlot I f i x,0) (fermionSpeciesSlot I f i x,0) t
  simpa [fermionWeylBarSigma,RetainedSource.FlatWeyl.barSigma,fermionTemporalPotential,
    Fin.sum_univ_succ,fermionRealWeightGenerator,fermion_species_matrix_entry] using h

end AASCKleinGordon.StructuralSM.GradedGauge
