import SSMGradedGaugeNeutralLaw

/-! A constructed family substitution in the SAME exterior algebra. Rows of
U act on the original L generators; conjugate rows act on the independent
conjugate L generators. No covariance identity is a structure field. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u) [Fintype I]

def leptonFamilyImage (U : Matrix I I ℂ) :
    OddIndex I → (OddIndex I →₀ ChargedSM.EvenPolynomial)
  | .inl (.inr (i,a,s),b) => ∑ j : I,
      (algebraMap ℂ ChargedSM.EvenPolynomial (if b then star (U i j) else U i j)) •
        Finsupp.single (.inl (.inr (j,a,s),b)) 1
  | k => Finsupp.single k 1

def leptonFamilyLinear (U : Matrix I I ℂ) :
    (OddIndex I →₀ ChargedSM.EvenPolynomial) →ₗ[ChargedSM.EvenPolynomial]
      (OddIndex I →₀ ChargedSM.EvenPolynomial) :=
  Finsupp.linearCombination ChargedSM.EvenPolynomial (leptonFamilyImage I U)

def leptonFamilyLawMap (U : Matrix I I ℂ) :
    ChargedSM.LawAlgebra I →ₐ[ChargedSM.EvenPolynomial] ChargedSM.LawAlgebra I :=
  ExteriorAlgebra.map (leptonFamilyLinear I U)

theorem lepton_family_complex_smul (U : Matrix I I ℂ) (c : ℂ) (x : ChargedSM.LawAlgebra I) :
    leptonFamilyLawMap I U (c • x)=c • leptonFamilyLawMap I U x :=
  map_smul ((leptonFamilyLawMap I U).restrictScalars ℂ) c x

theorem lepton_family_original_generator (U : Matrix I I ℂ) (i : I) (a s : Fin 2) :
    leptonFamilyLawMap I U
      (ChargedPolynomial.odd ChargedSM.EvenPolynomial (originalLeptonIndex I i a s))=
      ∑ j : I,(U i j) •
        ChargedPolynomial.odd ChargedSM.EvenPolynomial (originalLeptonIndex I j a s) := by
  simp only [ChargedPolynomial.odd,leptonFamilyLawMap,ExteriorAlgebra.map_apply_ι,
    leptonFamilyLinear,Finsupp.linearCombination_single,one_smul,
    leptonFamilyImage,originalLeptonIndex,Bool.false_eq_true,reduceIte,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  exact IsScalarTower.algebraMap_smul ChargedSM.EvenPolynomial (U i j) _

theorem lepton_family_conjugate_generator (U : Matrix I I ℂ) (i : I) (a s : Fin 2) :
    leptonFamilyLawMap I U
      (ChargedPolynomial.odd ChargedSM.EvenPolynomial (.inl (.inr (i,a,s),true)))=
      ∑ j : I,star (U i j) •
        ChargedPolynomial.odd ChargedSM.EvenPolynomial (.inl (.inr (j,a,s),true)) := by
  simp only [ChargedPolynomial.odd,leptonFamilyLawMap,ExteriorAlgebra.map_apply_ι,
    leptonFamilyLinear,Finsupp.linearCombination_single,one_smul,
    leptonFamilyImage,reduceIte,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  exact IsScalarTower.algebraMap_smul ChargedSM.EvenPolynomial (star (U i j)) _

theorem lepton_family_quark_generator (U : Matrix I I ℂ) (q : ChargedSM.QComponent I) (b : Bool) :
    leptonFamilyLawMap I U
      (ChargedPolynomial.odd ChargedSM.EvenPolynomial (.inl (.inl q,b)))=
      ChargedPolynomial.odd ChargedSM.EvenPolynomial (.inl (.inl q,b)) := by
  simp [ChargedPolynomial.odd,leptonFamilyLawMap,leptonFamilyLinear,leptonFamilyImage]

theorem lepton_family_right_generator (U : Matrix I I ℂ) (r : ChargedSM.RightOdd I) :
    leptonFamilyLawMap I U (ChargedPolynomial.odd ChargedSM.EvenPolynomial (.inr r))=
      ChargedPolynomial.odd ChargedSM.EvenPolynomial (.inr r) := by
  simp [ChargedPolynomial.odd,leptonFamilyLawMap,leptonFamilyLinear,leptonFamilyImage]

theorem lepton_family_lh (U : Matrix I I ℂ) (i : I) (s : Fin 2) :
    leptonFamilyLawMap I U (lhOriginalElement I i s)=
      ∑ j : I,(U i j) • lhOriginalElement I j s := by
  rw [lh_original_literal]
  rw [map_sub,map_smul,map_smul,lepton_family_original_generator,
    lepton_family_original_generator,Finset.smul_sum,Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [lh_original_literal,smul_sub,
    smul_comm (ChargedSM.higgs 1) (U i j),
    smul_comm (ChargedSM.higgs 0) (U i j)]

theorem lepton_family_neutral_pair (U : Matrix I I ℂ) (i j : I) :
    leptonFamilyLawMap I U (neutralOriginalPair I i j)=
      ∑ p : I,∑ q : I,(U i p*U j q) • neutralOriginalPair I p q := by
  have hp (X Y : I → ChargedSM.LawAlgebra I) :
      (∑ p : I,U i p • X p)*(∑ q : I,U j q • Y q)=
        ∑ p : I,∑ q : I,(U i p*U j q) • (X p*Y q) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [neutralOriginalPair,map_sub,map_mul,map_mul,lepton_family_lh,
    lepton_family_lh,lepton_family_lh,lepton_family_lh,hp,hp]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [neutralOriginalPair,smul_sub]

end AASCKleinGordon.StructuralSM.GradedGauge
