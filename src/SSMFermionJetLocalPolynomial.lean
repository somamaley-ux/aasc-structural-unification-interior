import SSMFermionJetCovariantRows

/-! Whole ordered polynomial covariance of the actual first-jet kinetic
expression. The matrix hypotheses are inverse/unitarity laws, not a
received invariance statement. Actual representation and smooth-function
realization are attached separately. No scalar Grassmann evaluation. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u v
variable {K : Type u} [Fintype K] {V : Type v} [Ring V] [Algebra ℂ V]

def fermionValuedKinetic (sigma : FermionSpinConvention) (bar : K × Fin 2 → V)
    (D : Fin 4 → K × Fin 2 → V) : V :=
  Complex.I • ∑ mu,∑ s,∑ t,sigma mu s t • ∑ k,bar (k,s)*D mu (k,t)

variable [DecidableEq K]

theorem fermion_valued_kinetic_unitary_square (sigma : FermionSpinConvention)
    (R : Matrix K K ℂ) (unitary : R.conjTranspose*R=1)
    (bar : K × Fin 2 → V) (D : Fin 4 → K × Fin 2 → V) :
    fermionValuedKinetic sigma
      (fun a => fermionRowApply (R.map star) (fun k => bar (k,a.2)) a.1)
      (fun mu a => fermionRowApply R (fun k => D mu (k,a.2)) a.1)=
        fermionValuedKinetic sigma bar D := by
  unfold fermionValuedKinetic
  simp_rw [fermion_unitary_bilinear_square R unitary]

variable (I : Type u) [Fintype I]
local instance : DecidableEq I := Classical.decEq I

theorem fermion_valued_kinetic_actual_square (sigma : FermionSpinConvention)
    (D : FermionDerivativeOperand I) :
    fermionValuedKinetic sigma (fun a => fermionConjugateGenerator I a none) D=
      fermionKineticOfDerivative I sigma D := by
  unfold fermionValuedKinetic fermionKineticOfDerivative
  congr 1
  apply Finset.sum_congr rfl
  intro mu _
  simp only [Finset.smul_sum]
  calc
    _=∑ s,∑ k,∑ t,sigma mu s t • (fermionConjugateGenerator I (k,s) none*D mu (k,t)) := by
      apply Finset.sum_congr rfl
      intro s _
      exact Finset.sum_comm
    _=_ := Finset.sum_comm

/-- Explicit first-jet product-rule fields and the transformed connection
have the same whole kinetic polynomial. Both intermediate terms remain
in the displayed expression. -/
theorem fermion_local_kinetic_polynomial_square (sigma : FermionSpinConvention)
    (R S : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ)
    (C : FermionConnectionOperand I) (inverse : S*R=1) (unitary : R.conjTranspose*R=1)
    (A : FermionConnectionOperand I) :
    fermionValuedKinetic sigma
      (fun a => fermionRowApply (R.map star) (fun k => fermionConjugateGenerator I (k,a.2) none) a.1)
      (fun mu a =>
        (fermionRowApply R (fun k => fermionRawDerivative I mu (k,a.2))+
          fermionRowApply (C mu) (fun k => fermionFieldGenerator I (k,a.2) none)+
          (-Complex.I) • fermionRowApply (fermionTransformedPotential R S (C mu) (A mu))
            (fermionRowApply R (fun k => fermionFieldGenerator I (k,a.2) none))) a.1)=
      fermionKineticHalf I sigma A := by
  simp_rw [fermion_covariant_first_row_square R S _ _ inverse]
  have eqD (mu : Fin 4) (s : Fin 2) :
      (fun k => fermionRawDerivative I mu (k,s))+
        (-Complex.I) • fermionRowApply (A mu) (fun k => fermionFieldGenerator I (k,s) none)=
        fun k => fermionCovariantDerivative I A mu (k,s) := by
    funext k
    simp only [fermionCovariantDerivative,fermionConnectionDirection,Pi.add_apply,
      Pi.smul_apply,fermionRowApply,Finset.smul_sum,smul_smul]
  simp_rw [eqD]
  exact (fermion_valued_kinetic_unitary_square sigma R unitary
    (fun a => fermionConjugateGenerator I a none) (fermionCovariantDerivative I A)).trans
      (fermion_valued_kinetic_actual_square I sigma (fermionCovariantDerivative I A))

end AASCKleinGordon.StructuralSM.GradedGauge
