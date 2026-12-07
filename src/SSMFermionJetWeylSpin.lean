import SSMFermionJetRealKinetic
import SSMRetainedFlatWeylEH

/-! An explicit declared inertial Weyl spin convention and exact temporal
current probes. This fixes a convention, not a preferred metric or a
vierbein/spacetime realization theorem. Actual gauge specialization uses
the independently constructed represented infinitesimal matrices. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u

def fermionWeylBarSigma : FermionSpinConvention :=
  RetainedSource.FlatWeyl.barSigma

theorem fermion_weyl_bar_sigma_hermitian (mu : Fin 4) :
    (fermionWeylBarSigma mu).IsHermitian := by
  simpa only [fermionWeylBarSigma,Matrix.star_eq_conjTranspose] using
    RetainedSource.FlatWeyl.bar_sigma_hermitian mu

variable (I : Type u) [Fintype I]

def fermionTemporalPotential
    (M : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) : FermionConnectionOperand I :=
  fun mu => if mu=0 then M else 0

omit [Fintype I] in
theorem fermion_temporal_potential_hermitian
    (M : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) (hM : M.IsHermitian)
    (mu : Fin 4) : (fermionTemporalPotential I M mu).IsHermitian := by
  by_cases h : mu=0
  · simpa [fermionTemporalPotential,h] using hM
  · simp [fermionTemporalPotential,h]

theorem fermion_temporal_current_coefficient
    (M : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ)
    (a b : FermionInternalIndex I) :
    fermionCurrentCoefficient I (a,0) (b,0)
      (fermionCurrentOfDirection I fermionWeylBarSigma (fermionTemporalPotential I M))=M a b := by
  rw [fermion_current_actual_coefficient]
  simp [fermionWeylBarSigma,RetainedSource.FlatWeyl.barSigma,fermionTemporalPotential,Fin.sum_univ_succ]

theorem fermion_temporal_current_nonzero
    (M : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ)
    (a b : FermionInternalIndex I) (h : M a b≠0) :
    fermionCurrentOfDirection I fermionWeylBarSigma (fermionTemporalPotential I M)≠0 := by
  intro hz
  have e := fermion_temporal_current_coefficient I M a b
  rw [hz] at e
  exact h (by simpa [fermionCurrentCoefficient,ChargedPolynomial.readOddPair] using e.symm)

theorem fermion_temporal_real_current_coefficient
    (M : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) (hM : M.IsHermitian)
    (a b : FermionInternalIndex I) :
    fermionCurrentCoefficient I (a,0) (b,0)
      (fermionRealCurrent I fermionWeylBarSigma (fermionTemporalPotential I M))=M a b := by
  rw [fermion_real_current_actual_coefficient I fermionWeylBarSigma _
    fermion_weyl_bar_sigma_hermitian (fermion_temporal_potential_hermitian I M hM)]
  simp [fermionWeylBarSigma,RetainedSource.FlatWeyl.barSigma,fermionTemporalPotential,Fin.sum_univ_succ]

theorem fermion_temporal_real_current_nonzero
    (M : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) (hM : M.IsHermitian)
    (a b : FermionInternalIndex I) (h : M a b≠0) :
    fermionRealCurrent I fermionWeylBarSigma (fermionTemporalPotential I M)≠0 := by
  intro hz
  have e := fermion_temporal_real_current_coefficient I M hM a b
  rw [hz] at e
  exact h (by simpa [fermionCurrentCoefficient,ChargedPolynomial.readOddPair] using e.symm)

end AASCKleinGordon.StructuralSM.GradedGauge
