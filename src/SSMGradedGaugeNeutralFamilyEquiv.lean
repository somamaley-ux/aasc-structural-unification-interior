import SSMGradedGaugeNeutralFamilySubstitution

/-! Actual inverse/composition for the declared LL/Lbar family substitution.
Unitary source basis changes therefore act by algebra equivalences, not by a
postselected family of polynomial images. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u) [Fintype I]

theorem family_row_composition {M : Type*} [AddCommGroup M] [Module ℂ M]
    (U V : Matrix I I ℂ) (x : I → M) (i : I) :
    (∑ j : I,U i j • ∑ p : I,V j p • x p)=∑ p : I,(U*V) i p • x p := by
  simp only [Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
  exact Finset.sum_comm

theorem family_conjugate_product_entry (U V : Matrix I I ℂ) (i p : I) :
    star ((U*V) i p)=∑ j : I,star (U i j)*star (V j p) := by
  change (starRingEnd ℂ) (∑ j : I,U i j*V j p)=_
  rw [map_sum]
  simp only [map_mul]
  rfl

theorem family_row_conjugate_composition {M : Type*} [AddCommGroup M] [Module ℂ M]
    (U V : Matrix I I ℂ) (x : I → M) (i : I) :
    (∑ j : I,star (U i j) • ∑ p : I,star (V j p) • x p)=
      ∑ p : I,star ((U*V) i p) • x p := by
  simp only [Finset.smul_sum,smul_smul,family_conjugate_product_entry,Finset.sum_smul]
  exact Finset.sum_comm

theorem lepton_family_generator_composition (U V : Matrix I I ℂ) (k : OddIndex I) :
    leptonFamilyLawMap I V
      (leptonFamilyLawMap I U (ChargedPolynomial.odd ChargedSM.EvenPolynomial k))=
        leptonFamilyLawMap I (U*V) (ChargedPolynomial.odd ChargedSM.EvenPolynomial k) := by
  rcases k with (⟨k,b⟩|r)
  · rcases k with (q|⟨i,a,s⟩)
    · rw [lepton_family_quark_generator,lepton_family_quark_generator,lepton_family_quark_generator]
    · cases b
      · change leptonFamilyLawMap I V
          (leptonFamilyLawMap I U (ChargedPolynomial.odd ChargedSM.EvenPolynomial
            (originalLeptonIndex I i a s)))=_
        rw [lepton_family_original_generator,map_sum]
        simp only [lepton_family_complex_smul,lepton_family_original_generator]
        change (∑ j : I,U i j • ∑ p : I,V j p •
          ChargedPolynomial.odd ChargedSM.EvenPolynomial (originalLeptonIndex I p a s))=
          leptonFamilyLawMap I (U*V)
            (ChargedPolynomial.odd ChargedSM.EvenPolynomial (originalLeptonIndex I i a s))
        rw [lepton_family_original_generator]
        exact family_row_composition I U V
          (fun p => ChargedPolynomial.odd ChargedSM.EvenPolynomial (originalLeptonIndex I p a s)) i
      · rw [lepton_family_conjugate_generator,map_sum]
        simp only [lepton_family_complex_smul,lepton_family_conjugate_generator]
        exact family_row_conjugate_composition I U V _ i
  · rw [lepton_family_right_generator,lepton_family_right_generator,lepton_family_right_generator]

theorem lepton_family_law_composition (U V : Matrix I I ℂ) :
    (leptonFamilyLawMap I V).comp (leptonFamilyLawMap I U)=leptonFamilyLawMap I (U*V) := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro m
  change leptonFamilyLawMap I V (leptonFamilyLawMap I U (ExteriorAlgebra.ι ChargedSM.EvenPolynomial m))=
    leptonFamilyLawMap I (U*V) (ExteriorAlgebra.ι ChargedSM.EvenPolynomial m)
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single k r =>
    have h : ExteriorAlgebra.ι ChargedSM.EvenPolynomial (Finsupp.single k r)=
        r • ChargedPolynomial.odd ChargedSM.EvenPolynomial k := by
      rw [ChargedPolynomial.odd,← map_smul]
      congr 1;simp
    rw [h,map_smul,map_smul,map_smul,lepton_family_generator_composition]

variable [DecidableEq I]

theorem lepton_family_generator_identity (k : OddIndex I) :
    leptonFamilyLawMap I (1 : Matrix I I ℂ) (ChargedPolynomial.odd ChargedSM.EvenPolynomial k)=
      ChargedPolynomial.odd ChargedSM.EvenPolynomial k := by
  rcases k with (⟨k,b⟩|r)
  · rcases k with (q|⟨i,a,s⟩)
    · exact lepton_family_quark_generator I 1 q b
    · cases b
      · rw [show (.inl (.inr (i,a,s),false) : OddIndex I)=originalLeptonIndex I i a s from rfl,
          lepton_family_original_generator]
        simp [Matrix.one_apply]
      · rw [lepton_family_conjugate_generator]
        simp [Matrix.one_apply]
  · exact lepton_family_right_generator I 1 r

theorem lepton_family_law_identity :
    leptonFamilyLawMap I (1 : Matrix I I ℂ)=AlgHom.id ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra I) := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro m
  change leptonFamilyLawMap I 1 (ExteriorAlgebra.ι ChargedSM.EvenPolynomial m)=
    ExteriorAlgebra.ι ChargedSM.EvenPolynomial m
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single k r =>
    have h : ExteriorAlgebra.ι ChargedSM.EvenPolynomial (Finsupp.single k r)=
        r • ChargedPolynomial.odd ChargedSM.EvenPolynomial k := by
      rw [ChargedPolynomial.odd,← map_smul]
      congr 1;simp
    rw [h,map_smul,lepton_family_generator_identity]

def leptonFamilyLawEquiv (U : unitary (Matrix I I ℂ)) :
    ChargedSM.LawAlgebra I ≃ₐ[ChargedSM.EvenPolynomial] ChargedSM.LawAlgebra I :=
  AlgEquiv.ofAlgHom (leptonFamilyLawMap I (U : Matrix I I ℂ))
    (leptonFamilyLawMap I (star (U : Matrix I I ℂ)))
    (by rw [lepton_family_law_composition,Unitary.coe_star_mul_self,lepton_family_law_identity])
    (by
      have hU : (U : Matrix I I ℂ)*star (U : Matrix I I ℂ)=1 := U.property.2
      rw [lepton_family_law_composition,hU,lepton_family_law_identity])

theorem lepton_family_equiv_apply (U : unitary (Matrix I I ℂ)) (x : ChargedSM.LawAlgebra I) :
    leptonFamilyLawEquiv I U x=leptonFamilyLawMap I (U : Matrix I I ℂ) x := rfl

theorem lepton_family_equiv_inverse_apply (U : unitary (Matrix I I ℂ)) (x : ChargedSM.LawAlgebra I) :
    (leptonFamilyLawEquiv I U).symm x=leptonFamilyLawMap I (star (U : Matrix I I ℂ)) x := rfl

end AASCKleinGordon.StructuralSM.GradedGauge
