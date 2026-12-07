import SSMFermionJetActualCurve
import SSMFermionJetSpeciesMatrixLaws
import SSMPhysicalSmoothGaugeInverseDerivatives

/-! Actual smooth group functions realize the coefficient data of the
whole finite-family first-jet action. At arbitrary group value the inverse
row derivative is Vᴴ; only the identity corollary uses −V. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.GradedGauge
open RetainedSource RetainedSource.GaugeTori RetainedSource.GaugeFactorCommutant
open ActualGauge LocalLaw PhysicalConnection
universe u
variable (I : Type u) [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def fermionSmoothGaugeVelocity (p v : E) (g : SMGaugeFunctionAt p) :
    Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ :=
  fermionSpeciesMatrix I (actualSmoothGaugeVelocity p v g)

omit [Fintype I] in
theorem actual_fermion_smooth_inverse_entry (p v : E) (g : SMGaugeFunctionAt p)
    (a b : FermionInternalIndex I) :
    HasDerivAt (fun t : ℝ => fermionActualGaugeMatrix I
      (g.value (actualGaugeCoordinateLine p v t))⁻¹ a b)
      ((fermionSmoothGaugeVelocity I p v g).conjTranspose a b) 0 := by
  classical
  unfold fermionSmoothGaugeVelocity
  rw [fermion_species_matrix_conjTranspose]
  obtain ⟨⟨f,i,x⟩,rfl⟩ := (fermionSpeciesCoordinates I).symm.surjective a
  obtain ⟨⟨f',j,y⟩,rfl⟩ := (fermionSpeciesCoordinates I).symm.surjective b
  change HasDerivAt (fun t => fermionSpeciesMatrix I
    (fun f => actualChiralCoordinateMatrix f (g.value (actualGaugeCoordinateLine p v t))⁻¹)
      (fermionSpeciesSlot I f i x) (fermionSpeciesSlot I f' j y))
    (fermionSpeciesMatrix I (fun f => (actualSmoothGaugeVelocity p v g f).conjTranspose)
      (fermionSpeciesSlot I f i x) (fermionSpeciesSlot I f' j y)) 0
  by_cases hff : f=f'
  · subst f'
    by_cases hij : i=j
    · subst j
      simpa only [fermion_species_matrix_entry,ite_true] using
        actual_smooth_inverse_chiral_coordinate_line p v g f x y
    · simp only [fermion_species_matrix_entry,hij,ite_false]
      exact hasDerivAt_const 0 0
  · simp only [fermion_species_matrix_other I _ f f' hff]
    exact hasDerivAt_const 0 0

def fermionSmoothFirstCorrection (p : E) (g : SMGaugeFunctionAt p) (directions : Fin 4 → E) :
    Fin 4 → Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ :=
  fun mu => (fermionSmoothGaugeVelocity I p (directions mu) g).conjTranspose

omit [Fintype I] in
theorem actual_fermion_smooth_correction_is_derivative (p : E) (g : SMGaugeFunctionAt p)
    (directions : Fin 4 → E) (mu : Fin 4) (a b : FermionInternalIndex I) :
    HasDerivAt (fun t : ℝ => fermionActualGaugeMatrix I
      (g.value (actualGaugeCoordinateLine p (directions mu) t))⁻¹ a b)
      (fermionSmoothFirstCorrection I p g directions mu a b) 0 :=
  actual_fermion_smooth_inverse_entry I p (directions mu) g a b

omit [Fintype I] in
theorem actual_fermion_smooth_identity_generator_hermitian (p v : E) (g : SMGaugeFunctionAt p)
    (identity : g.value p=1) :
    ((-Complex.I) • fermionSmoothGaugeVelocity I p v g).IsHermitian := by
  unfold fermionSmoothGaugeVelocity
  rw [← fermion_species_matrix_smul]
  exact fermion_species_matrix_hermitian I _
    (fun f => actual_smooth_identity_generator_hermitian p v g identity f)

end AASCKleinGordon.StructuralSM.GradedGauge
