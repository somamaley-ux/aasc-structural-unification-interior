import SSMFermionJetGaugeCoordinates
import SSMRetainedActualGaugeCurveDerivatives

/-! The actual differentiated representation on the entire fixed finite
family carrier. Inputs are only derivatives of raw SU3/SU2/U1 entries;
no field-action derivative or covariance certificate is received. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open RetainedSource RetainedSource.GaugeTori RetainedSource.GaugeFactorCommutant
open ActualGauge LocalLaw
universe u
variable (I : Type u) [Fintype I]

def fermionActualGaugeVelocity (g : SMGroup)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ) :
    Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ :=
  fermionSpeciesMatrix I (explicitGaugeCurveVelocity g dC dW dz)

omit [Fintype I] in
theorem actual_fermion_full_curve_entry (g : ℝ → SMGroup) (t : ℝ)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ)
    (hC : ∀ i j,HasDerivAt (fun u => (g u).1.val i j) (dC i j) t)
    (hW : ∀ i j,HasDerivAt (fun u => (g u).2.1.val i j) (dW i j) t)
    (hz : HasDerivAt (fun u => ((g u).2.2:ℂ)) dz t)
    (a b : FermionInternalIndex I) :
    HasDerivAt (fun u => fermionActualGaugeMatrix I (g u) a b)
      (fermionActualGaugeVelocity I (g t) dC dW dz a b) t := by
  classical
  obtain ⟨⟨f,i,x⟩,rfl⟩ := (fermionSpeciesCoordinates I).symm.surjective a
  obtain ⟨⟨f',j,y⟩,rfl⟩ := (fermionSpeciesCoordinates I).symm.surjective b
  change HasDerivAt (fun u => fermionSpeciesMatrix I (fun f => actualChiralCoordinateMatrix f (g u))
    (fermionSpeciesSlot I f i x) (fermionSpeciesSlot I f' j y))
    (fermionSpeciesMatrix I (explicitGaugeCurveVelocity (g t) dC dW dz)
      (fermionSpeciesSlot I f i x) (fermionSpeciesSlot I f' j y)) t
  by_cases hff : f=f'
  · subst f'
    by_cases hij : i=j
    · subst j
      simpa only [fermion_species_matrix_entry,ite_true] using
        actual_full_gauge_curve_derivative g t dC dW dz hC hW hz f x y
    · simp only [fermion_species_matrix_entry,hij,ite_false]
      exact hasDerivAt_const t 0
  · simp only [fermion_species_matrix_other I _ f f' hff]
    exact hasDerivAt_const t 0

end AASCKleinGordon.StructuralSM.GradedGauge
