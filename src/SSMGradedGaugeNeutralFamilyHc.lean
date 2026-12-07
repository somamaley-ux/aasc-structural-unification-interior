import SSMGradedGaugeNeutralFamilyCovariance
import SSMGradedGaugeRealLaw

/-! The constructed LL/Lbar family substitution respects actual h.c. on
the whole algebra, so the original neutral family square extends to the real
D5 law. This is not the five-unitary charged Dirac family action. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u) [Fintype I]

theorem lepton_family_hc_generator (U : Matrix I I ℂ) (k : OddIndex I) :
    actualRetainedHc I (leptonFamilyLawMap I U (ChargedPolynomial.odd ChargedSM.EvenPolynomial k))=
      leptonFamilyLawMap I U (actualRetainedHc I (ChargedPolynomial.odd ChargedSM.EvenPolynomial k)) := by
  rcases k with (⟨k,b⟩|⟨k,b⟩)
  · rcases k with (q|⟨i,a,s⟩)
    · rw [lepton_family_quark_generator,actual_retained_hc_odd]
      change ChargedPolynomial.odd ChargedSM.EvenPolynomial (.inl (.inl q,!b))=
        leptonFamilyLawMap I U (ChargedPolynomial.odd ChargedSM.EvenPolynomial (.inl (.inl q,!b)))
      exact (lepton_family_quark_generator I U q (!b)).symm
    · cases b
      · change actualRetainedHc I
          (leptonFamilyLawMap I U (ChargedPolynomial.odd ChargedSM.EvenPolynomial
            (originalLeptonIndex I i a s)))=_
        rw [lepton_family_original_generator,actual_retained_hc_sum,actual_retained_hc_odd]
        simp only [actual_retained_hc_smul,actual_retained_hc_odd,oddConjugateIndex,
          originalLeptonIndex,Bool.not_false,lepton_family_conjugate_generator]
      · rw [lepton_family_conjugate_generator,actual_retained_hc_sum,actual_retained_hc_odd]
        simp only [actual_retained_hc_smul,actual_retained_hc_odd,oddConjugateIndex,
          star_star]
        exact (lepton_family_original_generator I U i a s).symm
  · rw [lepton_family_right_generator,actual_retained_hc_odd]
    change ChargedPolynomial.odd ChargedSM.EvenPolynomial (.inr (k,!b))=
      leptonFamilyLawMap I U (ChargedPolynomial.odd ChargedSM.EvenPolynomial (.inr (k,!b)))
    exact (lepton_family_right_generator I U (k,!b)).symm

theorem lepton_family_hc_commutes (U : Matrix I I ℂ) (x : ChargedSM.LawAlgebra I) :
    actualRetainedHc I (leptonFamilyLawMap I U x)=leptonFamilyLawMap I U (actualRetainedHc I x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap p =>
    rw [AlgHom.commutes,actual_retained_hc_coefficient,
      AlgHom.commutes]
  | ι m =>
    induction m using Finsupp.induction_linear with
    | zero => simp only [map_zero,actual_retained_hc_zero]
    | add m n hm hn => simp only [map_add,actual_retained_hc_add,hm,hn]
    | single k p =>
      have h : ExteriorAlgebra.ι ChargedSM.EvenPolynomial (Finsupp.single k p)=
          p • ChargedPolynomial.odd ChargedSM.EvenPolynomial k := by
        rw [ChargedPolynomial.odd,← map_smul]
        congr 1
        simp
      rw [h,map_smul,actual_retained_hc_coefficient_smul,
        actual_retained_hc_coefficient_smul,map_smul,lepton_family_hc_generator]
  | mul x y hx hy => simp only [map_mul,actual_retained_hc_mul,hx,hy]
  | add x y hx hy => simp only [map_add,actual_retained_hc_add,hx,hy]

theorem original_real_neutral_field_family_square [DecidableEq I]
    (U : unitary (Matrix I I ℂ)) (κ : Matrix I I ℂ) :
    leptonFamilyLawMap I (U : Matrix I I ℂ)
      (realNeutralWeinbergOperation I (originalKappaRebase I U κ))=
        realNeutralWeinbergOperation I κ := by
  rw [realNeutralWeinbergOperation,realLawCompletion,map_add,
    ← lepton_family_hc_commutes,original_neutral_field_family_square]
  rfl

end AASCKleinGordon.StructuralSM.GradedGauge
