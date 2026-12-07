import SSMFermionJetRealKinetic
import Mathlib.Analysis.Complex.RealDeriv

/-! Actual ordinary real derivatives of the existing finite coefficient
reader. No norm or point evaluation on an exterior algebra is postulated.
The result differentiates an actual complex-valued polynomial readout. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u) [Fintype I]

omit [Fintype I] in
theorem fermion_current_coefficient_add (a b : FermionSpinIndex I) (x y : FermionJetLaw I) :
    fermionCurrentCoefficient I a b (x+y)=
      fermionCurrentCoefficient I a b x+fermionCurrentCoefficient I a b y := by
  simp only [fermionCurrentCoefficient,ChargedPolynomial.readOddPair,map_add,
    Matrix.add_apply,MvPolynomial.coeff_add]

omit [Fintype I] in
theorem fermion_current_coefficient_smul (a b : FermionSpinIndex I) (z : ℂ) (x : FermionJetLaw I) :
    fermionCurrentCoefficient I a b (z • x)=z*fermionCurrentCoefficient I a b x := by
  have hs : z • x=(algebraMap ℂ ChargedSM.EvenPolynomial z) • x :=
    (IsScalarTower.algebraMap_smul ChargedSM.EvenPolynomial z x).symm
  simp only [fermionCurrentCoefficient,ChargedPolynomial.readOddPair,hs,map_smul,
    Matrix.smul_apply,smul_eq_mul]
  simp

theorem fermion_kinetic_reader_hasDerivAt (sigma : FermionSpinConvention)
    (A B : FermionConnectionOperand I) (a b : FermionSpinIndex I) (t : ℝ) :
    HasDerivAt (fun r : ℝ => fermionCurrentCoefficient I a b
      (fermionKineticHalf I sigma (A+(r:ℂ) • B)))
      (∑ mu,sigma mu a.2 b.2*B mu a.1 b.1) t := by
  simp_rw [fermion_kinetic_potential_variation,fermion_current_coefficient_add,
    fermion_current_coefficient_smul,fermion_current_actual_coefficient]
  simpa using ((hasDerivAt_id t).ofReal_comp).mul_const (∑ mu,sigma mu a.2 b.2*B mu a.1 b.1)

theorem fermion_real_kinetic_reader_hasDerivAt (sigma : FermionSpinConvention)
    (A B : FermionConnectionOperand I) (hs : ∀ mu,(sigma mu).IsHermitian)
    (hB : ∀ mu,(B mu).IsHermitian) (a b : FermionSpinIndex I) (t : ℝ) :
    HasDerivAt (fun r : ℝ => fermionCurrentCoefficient I a b
      (fermionRealKinetic I sigma (A+(r:ℂ) • B)))
      (∑ mu,sigma mu a.2 b.2*B mu a.1 b.1) t := by
  simp_rw [fermion_real_kinetic_connection_variation,fermion_current_coefficient_add,
    fermion_current_coefficient_smul,fermion_real_current_actual_coefficient I sigma B hs hB]
  simpa using ((hasDerivAt_id t).ofReal_comp).mul_const (∑ mu,sigma mu a.2 b.2*B mu a.1 b.1)

end AASCKleinGordon.StructuralSM.GradedGauge
