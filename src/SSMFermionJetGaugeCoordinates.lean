import SSMFermionJetCoordinates
import SSMRetainedGaugeInfinitesimalMatrices
import SSMRetainedActualTorusInverseGroups

/-! Actual five-species/family gauge matrices on the SAME internal indices
used by the universal fermion jets. The blocks are formed from the already
constructed physical representations, before forming any current. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open RetainedSource RetainedSource.GaugeFactorCommutant RetainedSource.GaugeTori
open ActualGauge LocalLaw
universe u
variable (I : Type u)
local instance : DecidableEq I := Classical.decEq I

abbrev FermionSpeciesCoordinate := Σ f : ChiralSpecies, I × ChiralGaugeIndex f

def fermionSpeciesCoordinates : FermionInternalIndex I ≃ FermionSpeciesCoordinate I where
  toFun
    | .inl (i,c,w) => ⟨.quarkDoublet,i,(c,w)⟩
    | .inr (.inl (i,w)) => ⟨.leptonDoublet,i,w⟩
    | .inr (.inr (.inl (i,c))) => ⟨.upConjugate,i,c⟩
    | .inr (.inr (.inr (.inl (i,c)))) => ⟨.downConjugate,i,c⟩
    | .inr (.inr (.inr (.inr i))) => ⟨.chargedConjugate,i,()⟩
  invFun
    | ⟨.quarkDoublet,i,(c,w)⟩ => .inl (i,c,w)
    | ⟨.leptonDoublet,i,w⟩ => .inr (.inl (i,w))
    | ⟨.upConjugate,i,c⟩ => .inr (.inr (.inl (i,c)))
    | ⟨.downConjugate,i,c⟩ => .inr (.inr (.inr (.inl (i,c))))
    | ⟨.chargedConjugate,i,_⟩ => .inr (.inr (.inr (.inr i)))
  left_inv := by
    rintro (⟨i,c,w⟩|x)
    · rfl
    · rcases x with (⟨i,w⟩|x)
      · rfl
      · rcases x with (⟨i,c⟩|x)
        · rfl
        · rcases x with (⟨i,c⟩|i) <;> rfl
  right_inv := by
    rintro ⟨f,i,x⟩
    cases f <;> cases x <;> rfl

def fermionSpeciesSlot (f : ChiralSpecies) (i : I) (x : ChiralGaugeIndex f) :
    FermionInternalIndex I := (fermionSpeciesCoordinates I).symm ⟨f,i,x⟩

def fermionSpeciesMatrix
    (M : ∀ f : ChiralSpecies, Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ) :
    Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ := by
  classical
  exact (Matrix.blockDiagonal' (fun f => Matrix.of
    (fun a b : I × ChiralGaugeIndex f => if a.1=b.1 then M f a.2 b.2 else 0))).submatrix
      (fermionSpeciesCoordinates I) (fermionSpeciesCoordinates I)

theorem fermion_species_matrix_entry
    (M : ∀ f : ChiralSpecies, Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ)
    (f : ChiralSpecies) (i j : I) (x y : ChiralGaugeIndex f) :
    fermionSpeciesMatrix I M (fermionSpeciesSlot I f i x) (fermionSpeciesSlot I f j y)=
      if i=j then M f x y else 0 := by
  classical
  simp [fermionSpeciesMatrix,fermionSpeciesSlot,Matrix.submatrix_apply]

theorem fermion_species_matrix_other
    (M : ∀ f : ChiralSpecies, Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ)
    (f g : ChiralSpecies) (h : f≠g) (i j : I)
    (x : ChiralGaugeIndex f) (y : ChiralGaugeIndex g) :
    fermionSpeciesMatrix I M (fermionSpeciesSlot I f i x) (fermionSpeciesSlot I g j y)=0 := by
  classical
  simp [fermionSpeciesMatrix,fermionSpeciesSlot,Matrix.submatrix_apply,
    Matrix.blockDiagonal'_apply,h]

def fermionActualGaugeMatrix (g : SMGroup) :
    Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ :=
  fermionSpeciesMatrix I (fun f => actualChiralCoordinateMatrix f g)

def fermionActualHyperchargeInfinitesimal :
    Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ :=
  fermionSpeciesMatrix I actualHyperchargeInfinitesimal

theorem fermion_actual_hypercharge_entry_derivative
    (a b : FermionInternalIndex I) :
    HasDerivAt (fun t : ℝ => fermionActualGaugeMatrix I (1,1,phase t) a b)
      (fermionActualHyperchargeInfinitesimal I a b) 0 := by
  obtain ⟨⟨f,i,x⟩,rfl⟩ := (fermionSpeciesCoordinates I).symm.surjective a
  obtain ⟨⟨g,j,y⟩,rfl⟩ := (fermionSpeciesCoordinates I).symm.surjective b
  change HasDerivAt
    (fun t : ℝ => fermionSpeciesMatrix I (fun f => actualChiralCoordinateMatrix f (1,1,phase t))
      (fermionSpeciesSlot I f i x) (fermionSpeciesSlot I g j y))
    (fermionSpeciesMatrix I actualHyperchargeInfinitesimal
      (fermionSpeciesSlot I f i x) (fermionSpeciesSlot I g j y)) 0
  classical
  by_cases hfg : f=g
  · subst g
    simp_rw [fermion_species_matrix_entry]
    by_cases hij : i=j
    · simp only [hij,ite_true]
      exact actual_hypercharge_matrix_entry_derivative f x y
    · simp only [hij,ite_false]
      exact hasDerivAt_const 0 0
  · simp_rw [fermion_species_matrix_other I _ f g hfg]
    exact hasDerivAt_const 0 0

theorem fermion_actual_inverse_hypercharge_entry_derivative
    (a b : FermionInternalIndex I) :
    HasDerivAt (fun t : ℝ => fermionActualGaugeMatrix I ((1,1,phase t)⁻¹) a b)
      (-fermionActualHyperchargeInfinitesimal I a b) 0 := by
  have h := (fermion_actual_hypercharge_entry_derivative I a b).scomp_of_eq (0:ℝ)
    ((hasDerivAt_id (0:ℝ)).neg) (by simp)
  simpa [Function.comp_def,actual_phase_negative_is_group_inverse] using h

end AASCKleinGordon.StructuralSM.GradedGauge
