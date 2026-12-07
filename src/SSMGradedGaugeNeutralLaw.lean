import SSMGradedGaugeNeutralWeak

/-! A literal same-L,H Weinberg field polynomial in the retained law algebra.
The normalization 1/2 is the declared Majorana/Weyl convention. This extends
the minimal renormalizable target by a D5 operator, without any new odd node. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u
variable (I : Type u) [Fintype I]

def lhOriginalVector (i : I) (s : Fin 2) : OddIndex I →₀ ChargedSM.EvenPolynomial :=
  ChargedSM.higgs 1 • Finsupp.single (originalLeptonIndex I i 0 s) 1 -
    ChargedSM.higgs 0 • Finsupp.single (originalLeptonIndex I i 1 s) 1

def lhOriginalElement (i : I) (s : Fin 2) : ChargedSM.LawAlgebra I :=
  ExteriorAlgebra.ι ChargedSM.EvenPolynomial (lhOriginalVector I i s)

omit [Fintype I] in
theorem lh_original_literal (i : I) (s : Fin 2) :
    lhOriginalElement I i s=
      ChargedSM.higgs 1 • ChargedPolynomial.odd ChargedSM.EvenPolynomial
        (originalLeptonIndex I i 0 s) -
      ChargedSM.higgs 0 • ChargedPolynomial.odd ChargedSM.EvenPolynomial
        (originalLeptonIndex I i 1 s) := by
  unfold lhOriginalElement lhOriginalVector
  rw [map_sub,map_smul,map_smul]
  rfl

omit [Fintype I] in
theorem lh_original_epsilon_sum (i : I) (s : Fin 2) :
    lhOriginalElement I i s=∑ a : Fin 2,∑ b : Fin 2,ChargedSM.epsilon a b •
      (ChargedSM.higgs b • ChargedPolynomial.odd ChargedSM.EvenPolynomial
        (originalLeptonIndex I i a s)) := by
  rw [lh_original_literal]
  simp [Fin.sum_univ_succ,ChargedSM.epsilon,sub_eq_add_neg]

theorem lh_original_tensor_square (i : I) (s : Fin 2) :
    chargedTensorEquiv I (lhOriginalElement I i s)=lhTensorElement I i s := by
  classical
  change exteriorTensorEquiv ChargedSM.EvenPolynomial (OddIndex I)
    (lhOriginalElement I i s)=_
  rw [lh_original_literal]
  simp only [map_sub,map_smul,exterior_tensor_odd]
  rw [lh_tensor_literal]
  simp [Fin.sum_univ_succ,ChargedSM.epsilon,ChargedSM.higgs,
    TensorProduct.smul_tmul',TensorProduct.neg_tmul,sub_eq_add_neg]

theorem actual_lh_original_invariant (i : I) (s : Fin 2) (g : ActualGauge.SMGroup) :
    actualRetainedLawAction I g (lhOriginalElement I i s)=lhOriginalElement I i s := by
  apply (chargedTensorEquiv I).injective
  rw [actual_retained_law_action_square,lh_original_tensor_square]
  exact actual_lh_tensor_invariant I i s g

omit [Fintype I] in
theorem lh_original_anticommute (i j : I) (s t : Fin 2) :
    lhOriginalElement I i s*lhOriginalElement I j t +
      lhOriginalElement I j t*lhOriginalElement I i s=0 :=
  ExteriorAlgebra.ι_add_mul_swap _ _

def neutralOriginalPair (i j : I) : ChargedSM.LawAlgebra I :=
  lhOriginalElement I i 0*lhOriginalElement I j 1 -
    lhOriginalElement I i 1*lhOriginalElement I j 0

omit [Fintype I] in
theorem neutral_original_pair_spin_sum (i j : I) :
    neutralOriginalPair I i j=
      ∑ s : Fin 2,∑ t : Fin 2,ChargedSM.epsilon s t •
        (lhOriginalElement I i s*lhOriginalElement I j t) := by
  simp [neutralOriginalPair,Fin.sum_univ_succ,ChargedSM.epsilon,sub_eq_add_neg]

omit [Fintype I] in
theorem neutral_original_pair_symmetric (i j : I) :
    neutralOriginalPair I i j=neutralOriginalPair I j i := by
  have h1 : lhOriginalElement I j 0*lhOriginalElement I i 1=
      -(lhOriginalElement I i 1*lhOriginalElement I j 0) :=
    eq_neg_of_add_eq_zero_left (lh_original_anticommute I j i 0 1)
  have h2 : lhOriginalElement I j 1*lhOriginalElement I i 0=
      -(lhOriginalElement I i 0*lhOriginalElement I j 1) :=
    eq_neg_of_add_eq_zero_left (lh_original_anticommute I j i 1 0)
  rw [neutralOriginalPair,neutralOriginalPair,h1,h2]
  abel

def neutralWeinbergOperation (κ : I → I → ℂ) : ChargedSM.LawAlgebra I :=
  (1/2 : ℂ) • ∑ i : I,∑ j : I,κ i j • neutralOriginalPair I i j

theorem actual_neutral_pair_invariant (i j : I) (g : ActualGauge.SMGroup) :
    actualRetainedLawAction I g (neutralOriginalPair I i j)=neutralOriginalPair I i j := by
  simp only [neutralOriginalPair,map_sub,map_mul,actual_lh_original_invariant]

theorem actual_neutral_weinberg_invariant (κ : I → I → ℂ) (g : ActualGauge.SMGroup) :
    actualRetainedLawAction I g (neutralWeinbergOperation I κ)=neutralWeinbergOperation I κ := by
  simp only [neutralWeinbergOperation,map_smul,map_sum,actual_neutral_pair_invariant]

theorem neutral_weinberg_literal_spin (κ : I → I → ℂ) :
    neutralWeinbergOperation I κ=(1/2 : ℂ) •
      ∑ i : I,∑ j : I,κ i j •
        ∑ s : Fin 2,∑ t : Fin 2,ChargedSM.epsilon s t •
          (lhOriginalElement I i s*lhOriginalElement I j t) := by
  simp only [neutralWeinbergOperation,neutral_original_pair_spin_sum]

theorem neutral_weinberg_literal_four_slot (κ : I → I → ℂ) :
    neutralWeinbergOperation I κ=(1/2 : ℂ) •
      ∑ i : I,∑ j : I,κ i j •
        ∑ s : Fin 2,∑ t : Fin 2,ChargedSM.epsilon s t •
          ∑ a : Fin 2,∑ b : Fin 2,∑ c : Fin 2,∑ d : Fin 2,
            (ChargedSM.epsilon a b • (ChargedSM.higgs b •
              ChargedPolynomial.odd ChargedSM.EvenPolynomial (originalLeptonIndex I i a s))) *
            (ChargedSM.epsilon c d • (ChargedSM.higgs d •
              ChargedPolynomial.odd ChargedSM.EvenPolynomial (originalLeptonIndex I j c t))) := by
  rw [neutral_weinberg_literal_spin]
  simp only [lh_original_epsilon_sum]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]

end AASCKleinGordon.StructuralSM.GradedGauge
