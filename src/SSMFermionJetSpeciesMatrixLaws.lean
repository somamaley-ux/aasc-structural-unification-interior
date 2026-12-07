import SSMFermionJetGaugeCharges

/-! Exact algebra of the actual species/family block constructor. This
transports proved physical matrix laws to the SAME full internal carrier;
it does not receive a full-field invariance certificate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open RetainedSource RetainedSource.GaugeFactorCommutant LocalLaw
universe u
variable (I : Type u) [Fintype I]
local instance : DecidableEq I := Classical.decEq I

theorem fermion_species_matrix_multiply
    (M N : ∀ f : ChiralSpecies,Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ) :
    fermionSpeciesMatrix I M*fermionSpeciesMatrix I N=
      fermionSpeciesMatrix I (fun f => M f*N f) := by
  classical
  change (Matrix.blockDiagonal' (fun f =>
      (Matrix.blockDiagonal (fun _ : I => M f)).submatrix Prod.swap Prod.swap)).submatrix
      (fermionSpeciesCoordinates I) (fermionSpeciesCoordinates I)*
    (Matrix.blockDiagonal' (fun f =>
      (Matrix.blockDiagonal (fun _ : I => N f)).submatrix Prod.swap Prod.swap)).submatrix
      (fermionSpeciesCoordinates I) (fermionSpeciesCoordinates I)=_
  rw [Matrix.submatrix_mul_equiv,← Matrix.blockDiagonal'_mul]
  apply congrArg (fun F : ∀ f : ChiralSpecies,
    Matrix (I × ChiralGaugeIndex f) (I × ChiralGaugeIndex f) ℂ =>
      (Matrix.blockDiagonal' F).submatrix (fermionSpeciesCoordinates I) (fermionSpeciesCoordinates I))
  funext f
  change (Matrix.blockDiagonal (fun _ : I => M f)).submatrix Prod.swap Prod.swap*
    (Matrix.blockDiagonal (fun _ : I => N f)).submatrix Prod.swap Prod.swap=
      (Matrix.blockDiagonal (fun _ : I => M f*N f)).submatrix Prod.swap Prod.swap
  calc
    _=((Matrix.blockDiagonal (fun _ : I => M f))*(Matrix.blockDiagonal (fun _ : I => N f))).submatrix
        Prod.swap Prod.swap := Matrix.submatrix_mul_equiv _ _
          (Equiv.prodComm I (ChiralGaugeIndex f)) (Equiv.prodComm I (ChiralGaugeIndex f))
          (Equiv.prodComm I (ChiralGaugeIndex f))
    _=_ := congrArg (fun P => P.submatrix Prod.swap Prod.swap)
      (Matrix.blockDiagonal_mul (fun _ : I => M f) (fun _ : I => N f)).symm

omit [Fintype I] in
theorem fermion_species_matrix_one :
    fermionSpeciesMatrix I (fun _ => 1)=(1 : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) := by
  classical
  ext a b
  obtain ⟨⟨f,i,x⟩,rfl⟩ := (fermionSpeciesCoordinates I).symm.surjective a
  obtain ⟨⟨g,j,y⟩,rfl⟩ := (fermionSpeciesCoordinates I).symm.surjective b
  change fermionSpeciesMatrix I (fun _ => 1) (fermionSpeciesSlot I f i x) (fermionSpeciesSlot I g j y)=_
  by_cases hfg : f=g
  · subst g
    rw [fermion_species_matrix_entry]
    by_cases hij : i=j <;> by_cases hxy : x=y <;>
      simp [Matrix.one_apply,hij,hxy]
  · rw [fermion_species_matrix_other I _ f g hfg]
    simp [hfg]

omit [Fintype I] in
theorem fermion_species_matrix_conjTranspose
    (M : ∀ f : ChiralSpecies,Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ) :
    (fermionSpeciesMatrix I M).conjTranspose=fermionSpeciesMatrix I (fun f => (M f).conjTranspose) := by
  classical
  change ((Matrix.blockDiagonal' (fun f =>
    (Matrix.blockDiagonal (fun _ : I => M f)).submatrix Prod.swap Prod.swap)).submatrix
      (fermionSpeciesCoordinates I) (fermionSpeciesCoordinates I)).conjTranspose=_
  simp only [Matrix.conjTranspose_submatrix,Matrix.blockDiagonal'_conjTranspose,
    Matrix.blockDiagonal_conjTranspose]
  rfl

theorem fermion_species_matrix_unitary
    (M : ∀ f : ChiralSpecies,Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ)
    (h : ∀ f,(M f).conjTranspose*M f=1) :
    (fermionSpeciesMatrix I M).conjTranspose*fermionSpeciesMatrix I M=1 := by
  rw [fermion_species_matrix_conjTranspose,fermion_species_matrix_multiply]
  simp_rw [h]
  exact fermion_species_matrix_one I

end AASCKleinGordon.StructuralSM.GradedGauge
