import SSMFermionJetCoordinates

/-! Actual finite polynomial covariant derivative and gauge-potential
variation. The spin matrices are explicit operands of the fixed source
spin convention. A represented Hermitian potential uses D=d-iA.
Actual SM infinitesimal specialization is a separate theorem, not an input
certificate calling an arbitrary matrix a gauge derivative. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u) [Fintype I]

abbrev FermionSpinConvention := Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
abbrev FermionConnectionOperand := Fin 4 → Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ
abbrev FermionDerivativeOperand := Fin 4 → FermionSpinIndex I → FermionJetLaw I

def fermionRawDerivative : FermionDerivativeOperand I :=
  fun mu a => fermionFieldGenerator I a (some mu)

def fermionConnectionDirection (A : FermionConnectionOperand I) : FermionDerivativeOperand I :=
  fun mu a => ∑ k,(-Complex.I*A mu a.1 k) • fermionFieldGenerator I (k,a.2) none

def fermionCovariantDerivative (A : FermionConnectionOperand I) : FermionDerivativeOperand I :=
  fermionRawDerivative I+fermionConnectionDirection I A

theorem fermion_connection_direction_add (A B : FermionConnectionOperand I) :
    fermionConnectionDirection I (A+B)=fermionConnectionDirection I A+fermionConnectionDirection I B := by
  funext mu a
  simp [fermionConnectionDirection,mul_add,add_smul,Finset.sum_add_distrib]

theorem fermion_connection_direction_smul (z : ℂ) (A : FermionConnectionOperand I) :
    fermionConnectionDirection I (z • A)=z • fermionConnectionDirection I A := by
  funext mu a
  simp only [fermionConnectionDirection,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

theorem fermion_covariant_connection_variation (A B : FermionConnectionOperand I) (z : ℂ) :
    fermionCovariantDerivative I (A+z • B)=
      fermionCovariantDerivative I A+z • fermionConnectionDirection I B := by
  rw [fermionCovariantDerivative,fermion_connection_direction_add,fermion_connection_direction_smul]
  exact (add_assoc _ _ _).symm

def fermionKineticOfDerivative (sigma : FermionSpinConvention) (D : FermionDerivativeOperand I) :
    FermionJetLaw I :=
  Complex.I • ∑ mu,∑ k,∑ s,∑ t,sigma mu s t •
    (fermionConjugateGenerator I (k,s) none*D mu (k,t))

theorem fermion_kinetic_derivative_add (sigma : FermionSpinConvention)
    (D E : FermionDerivativeOperand I) :
    fermionKineticOfDerivative I sigma (D+E)=
      fermionKineticOfDerivative I sigma D+fermionKineticOfDerivative I sigma E := by
  simp only [fermionKineticOfDerivative,Pi.add_apply,mul_add,smul_add,Finset.sum_add_distrib]

theorem fermion_kinetic_derivative_smul (sigma : FermionSpinConvention)
    (z : ℂ) (D : FermionDerivativeOperand I) :
    fermionKineticOfDerivative I sigma (z • D)=z • fermionKineticOfDerivative I sigma D := by
  simp only [fermionKineticOfDerivative,Pi.smul_apply,mul_smul_comm,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro mu _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  ring

def fermionKineticHalf (sigma : FermionSpinConvention) (A : FermionConnectionOperand I) :
    FermionJetLaw I := fermionKineticOfDerivative I sigma (fermionCovariantDerivative I A)

def fermionCurrentOfDirection (sigma : FermionSpinConvention) (B : FermionConnectionOperand I) :
    FermionJetLaw I := fermionKineticOfDerivative I sigma (fermionConnectionDirection I B)

theorem fermion_kinetic_potential_variation (sigma : FermionSpinConvention)
    (A B : FermionConnectionOperand I) (z : ℂ) :
    fermionKineticHalf I sigma (A+z • B)=
      fermionKineticHalf I sigma A+z • fermionCurrentOfDirection I sigma B := by
  unfold fermionKineticHalf fermionCurrentOfDirection
  rw [fermion_covariant_connection_variation,fermion_kinetic_derivative_add,fermion_kinetic_derivative_smul]

def fermionCurrentMatrix (sigma : FermionSpinConvention) (B : FermionConnectionOperand I) :
    Matrix (FermionSpinIndex I) (FermionSpinIndex I) ℂ :=
  fun a b => ∑ mu,sigma mu a.2 b.2*B mu a.1 b.1

theorem fermion_kinetic_phase_cancellation (a b : ℂ) :
    Complex.I*(a*(-Complex.I*b))=a*b := by
  calc
    Complex.I*(a*(-Complex.I*b))=-(Complex.I*Complex.I)*(a*b) := by ring
    _=a*b := by rw [Complex.I_mul_I];ring

theorem fermion_current_finite_reordering
    (f : Fin 4 → FermionInternalIndex I → FermionInternalIndex I → Fin 2 → Fin 2 → FermionJetLaw I) :
    (∑ mu,∑ k,∑ s,∑ t,∑ l,f mu k l s t)=
      ∑ k,∑ s,∑ l,∑ t,∑ mu,f mu k l s t := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  calc
    (∑ mu,∑ t,∑ l,f mu k l s t)=∑ t,∑ l,∑ mu,f mu k l s t := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
    _=∑ l,∑ t,∑ mu,f mu k l s t := Finset.sum_comm

theorem fermion_current_actual_bilinear (sigma : FermionSpinConvention)
    (B : FermionConnectionOperand I) :
    fermionCurrentOfDirection I sigma B=fermionCurrentBilinear I (fermionCurrentMatrix I sigma B) := by
  unfold fermionCurrentOfDirection fermionKineticOfDerivative fermionConnectionDirection
    fermionCurrentBilinear fermionCurrentMatrix
  simp only [Finset.mul_sum,mul_smul_comm,Finset.smul_sum,smul_smul,
    fermion_kinetic_phase_cancellation,Fintype.sum_prod_type,Finset.sum_smul]
  exact fermion_current_finite_reordering I _

theorem fermion_current_actual_coefficient (sigma : FermionSpinConvention)
    (B : FermionConnectionOperand I) (a b : FermionSpinIndex I) :
    fermionCurrentCoefficient I a b (fermionCurrentOfDirection I sigma B)=
      ∑ mu,sigma mu a.2 b.2*B mu a.1 b.1 := by
  rw [fermion_current_actual_bilinear,fermion_current_bilinear_coefficient]
  rfl

theorem fermion_current_nonzero_of_actual_coefficient (sigma : FermionSpinConvention)
    (B : FermionConnectionOperand I) (a b : FermionSpinIndex I)
    (h : (∑ mu,sigma mu a.2 b.2*B mu a.1 b.1)≠0) :
    fermionCurrentOfDirection I sigma B≠0 := by
  rw [fermion_current_actual_bilinear]
  exact fermion_current_bilinear_nonzero I _ a b h

end AASCKleinGordon.StructuralSM.GradedGauge
