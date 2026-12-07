import SSMFermionJetKinetic
import SSMFermionJetConjugation

/-! Actual h.c. completion and current coefficient. The independent
conjugate slots and product reversal are retained. Hermitian coefficient
matrices give self-conjugate currents, not a Grassmann scalar evaluation. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u) [Fintype I]

omit [Fintype I] in
theorem fermion_conjugate_field_conjugation (a : FermionSpinIndex I) :
    oddConjugateIndex I (fermionConjugateFieldIndex I a)=fermionFieldIndex I a := by
  have h := congrArg (oddConjugateIndex I) (fermion_field_conjugation I a)
  rw [oddConjugateIndex_involutive I] at h
  exact h.symm

omit [Fintype I] in
theorem fermion_jet_hc_field (a : FermionSpinIndex I) (j : FermionJetSlot) :
    actualFermionJetHc I (fermionFieldGenerator I a j)=fermionConjugateGenerator I a j := by
  rw [fermionFieldGenerator,actual_fermion_jet_hc_odd,fermion_field_conjugation]
  rfl

omit [Fintype I] in
theorem fermion_jet_hc_conjugate_field (a : FermionSpinIndex I) (j : FermionJetSlot) :
    actualFermionJetHc I (fermionConjugateGenerator I a j)=fermionFieldGenerator I a j := by
  rw [fermionConjugateGenerator,actual_fermion_jet_hc_odd,fermion_conjugate_field_conjugation]
  rfl

theorem fermion_current_hc_matrix
    (M : Matrix (FermionSpinIndex I) (FermionSpinIndex I) ℂ) :
    actualFermionJetHc I (fermionCurrentBilinear I M)=fermionCurrentBilinear I M.conjTranspose := by
  unfold fermionCurrentBilinear
  rw [actual_fermion_jet_hc_sum]
  simp_rw [actual_fermion_jet_hc_sum,actual_fermion_jet_hc_smul,actual_fermion_jet_hc_mul,
    fermion_jet_hc_field,fermion_jet_hc_conjugate_field]
  rw [Finset.sum_comm]
  rfl

theorem fermion_current_hermitian_self_conjugate
    (M : Matrix (FermionSpinIndex I) (FermionSpinIndex I) ℂ) (h : M.IsHermitian) :
    actualFermionJetHc I (fermionCurrentBilinear I M)=fermionCurrentBilinear I M := by
  rw [fermion_current_hc_matrix,h]

def fermionRealCompletion (x : FermionJetLaw I) : FermionJetLaw I :=
  (1/2 : ℂ) • (x+actualFermionJetHc I x)

omit [Fintype I] in
theorem fermion_real_completion_self_conjugate (x : FermionJetLaw I) :
    actualFermionJetHc I (fermionRealCompletion I x)=fermionRealCompletion I x := by
  simp only [fermionRealCompletion,actual_fermion_jet_hc_smul,actual_fermion_jet_hc_add,
    actual_fermion_jet_hc_involutive I x]
  simp only [star_div₀,star_one,star_ofNat]
  rw [add_comm]

omit [Fintype I] in
theorem fermion_real_completion_of_self_conjugate (x : FermionJetLaw I)
    (h : actualFermionJetHc I x=x) : fermionRealCompletion I x=x := by
  rw [fermionRealCompletion,h,← two_smul ℂ,smul_smul]
  norm_num

def fermionRealKinetic (sigma : FermionSpinConvention) (A : FermionConnectionOperand I) :
    FermionJetLaw I := fermionRealCompletion I (fermionKineticHalf I sigma A)

def fermionRealCurrent (sigma : FermionSpinConvention) (B : FermionConnectionOperand I) :
    FermionJetLaw I := fermionRealCompletion I (fermionCurrentOfDirection I sigma B)

theorem fermion_real_kinetic_connection_variation (sigma : FermionSpinConvention)
    (A B : FermionConnectionOperand I) (t : ℝ) :
    fermionRealKinetic I sigma (A+(t : ℂ) • B)=
      fermionRealKinetic I sigma A+(t : ℂ) • fermionRealCurrent I sigma B := by
  unfold fermionRealKinetic fermionRealCurrent fermionRealCompletion
  rw [fermion_kinetic_potential_variation]
  simp only [actual_fermion_jet_hc_add,actual_fermion_jet_hc_smul,Complex.star_def,Complex.conj_ofReal]
  module

omit [Fintype I] in
theorem fermion_current_matrix_hermitian (sigma : FermionSpinConvention)
    (B : FermionConnectionOperand I) (hs : ∀ mu,(sigma mu).IsHermitian)
    (hB : ∀ mu,(B mu).IsHermitian) : (fermionCurrentMatrix I sigma B).IsHermitian := by
  ext a b
  change star (∑ mu,sigma mu b.2 a.2*B mu b.1 a.1)=∑ mu,sigma mu a.2 b.2*B mu a.1 b.1
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro mu _
  have hs' : star (sigma mu b.2 a.2)=sigma mu a.2 b.2 := congrArg (fun M => M a.2 b.2) (hs mu)
  have hB' : star (B mu b.1 a.1)=B mu a.1 b.1 := congrArg (fun M => M a.1 b.1) (hB mu)
  rw [star_mul,hs',hB',mul_comm]

theorem fermion_real_current_actual_coefficient (sigma : FermionSpinConvention)
    (B : FermionConnectionOperand I) (hs : ∀ mu,(sigma mu).IsHermitian)
    (hB : ∀ mu,(B mu).IsHermitian) (a b : FermionSpinIndex I) :
    fermionCurrentCoefficient I a b (fermionRealCurrent I sigma B)=
      ∑ mu,sigma mu a.2 b.2*B mu a.1 b.1 := by
  unfold fermionRealCurrent
  rw [fermion_current_actual_bilinear,fermion_real_completion_of_self_conjugate]
  · exact fermion_current_bilinear_coefficient I _ a b
  · exact fermion_current_hermitian_self_conjugate I _ (fermion_current_matrix_hermitian I sigma B hs hB)

theorem fermion_real_current_nonzero (sigma : FermionSpinConvention)
    (B : FermionConnectionOperand I) (hs : ∀ mu,(sigma mu).IsHermitian)
    (hB : ∀ mu,(B mu).IsHermitian) (a b : FermionSpinIndex I)
    (h : (∑ mu,sigma mu a.2 b.2*B mu a.1 b.1)≠0) : fermionRealCurrent I sigma B≠0 := by
  intro hz
  have e := fermion_real_current_actual_coefficient I sigma B hs hB a b
  rw [hz] at e
  exact h (by simpa [fermionCurrentCoefficient,ChargedPolynomial.readOddPair] using e.symm)

end AASCKleinGordon.StructuralSM.GradedGauge
