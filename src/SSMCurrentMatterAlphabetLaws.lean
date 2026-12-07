import SSMCurrentMatterAlphabet

/-! Recompute the entire charged and neutral retained polynomial after a
single family-alphabet pullback. No uniform packet is rebuilt in a different
enumeration;the actual coefficients have BOTH indices pulled along mark.
No covariance/equality of the desired laws is a premise. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASCKleinGordon.StructuralSM.CurrentMatter
open ActualLawReception GradedGauge

variable {T I : Type} [Fintype T] [Fintype I]

def leftOddAlphabetEquiv (mark : T ≃ I) : ChargedSM.LeftOdd T ≃ ChargedSM.LeftOdd I :=
  Equiv.prodCongr (leftAlphabetEquiv mark) (Equiv.refl Bool)

def rightOddAlphabetEquiv (mark : T ≃ I) : ChargedSM.RightOdd T ≃ ChargedSM.RightOdd I :=
  Equiv.prodCongr (rightAlphabetEquiv mark) (Equiv.refl Bool)

def pullbackYukawa (mark : T ≃ I) (Y : ChargedSM.YukawaParameters I) : ChargedSM.YukawaParameters T where
  up i j := Y.up (mark i) (mark j)
  down i j := Y.down (mark i) (mark j)
  chargedLepton i j := Y.chargedLepton (mark i) (mark j)

omit [Fintype T] [Fintype I] in
theorem actual_charged_coefficient_alphabet (mark : T ≃ I) (Y : ChargedSM.YukawaParameters I)
    (l : ChargedSM.LeftOdd T) (r : ChargedSM.RightOdd T) :
    ChargedSM.coefficient T (pullbackYukawa mark Y) l r=
      ChargedSM.coefficient I Y (leftOddAlphabetEquiv mark l) (rightOddAlphabetEquiv mark r) := by
  rcases l with ⟨l,bl⟩
  rcases r with ⟨r,br⟩
  rcases l with q | l
  · rcases q with ⟨i,c,a,s⟩
    rcases r with u | r
    · rcases u with ⟨j,d,t⟩; cases bl <;> cases br <;> rfl
    · rcases r with d | e
      · rcases d with ⟨j,d,t⟩; cases bl <;> cases br <;> rfl
      · rcases e with ⟨j,t⟩; cases bl <;> cases br <;> rfl
  · rcases l with ⟨i,a,s⟩
    rcases r with u | r
    · rcases u with ⟨j,d,t⟩; cases bl <;> cases br <;> rfl
    · rcases r with d | e
      · rcases d with ⟨j,d,t⟩; cases bl <;> cases br <;> rfl
      · rcases e with ⟨j,t⟩; cases bl <;> cases br <;> rfl

theorem actual_alphabet_charged_operation (mark : T ≃ I) (Y : ChargedSM.YukawaParameters I) :
    alphabetFieldEquiv mark (ChargedSM.chargedOperation T (pullbackYukawa mark Y))=
      ChargedSM.chargedOperation I Y := by
  classical
  unfold ChargedSM.chargedOperation ChargedPolynomial.chargedSum
  simp only [map_sum,map_smul,map_mul,actual_alphabet_generator,actual_charged_coefficient_alphabet]
  change (∑ l : ChargedSM.LeftOdd T,∑ r : ChargedSM.RightOdd T,
    ChargedSM.coefficient I Y (leftOddAlphabetEquiv mark l) (rightOddAlphabetEquiv mark r) •
      (ChargedPolynomial.odd ChargedSM.EvenPolynomial (Sum.inl (leftOddAlphabetEquiv mark l) : GradedGauge.OddIndex I) *
       ChargedPolynomial.odd ChargedSM.EvenPolynomial (Sum.inr (rightOddAlphabetEquiv mark r) : GradedGauge.OddIndex I)))=_
  calc
    _=∑ l : ChargedSM.LeftOdd T,∑ r : ChargedSM.RightOdd I,
        ChargedSM.coefficient I Y (leftOddAlphabetEquiv mark l) r •
          (ChargedPolynomial.odd ChargedSM.EvenPolynomial (Sum.inl (leftOddAlphabetEquiv mark l) : GradedGauge.OddIndex I) *
           ChargedPolynomial.odd ChargedSM.EvenPolynomial (Sum.inr r : GradedGauge.OddIndex I)) := by
      apply Finset.sum_congr rfl
      intro l _
      exact Equiv.sum_comp (rightOddAlphabetEquiv mark) (fun r : ChargedSM.RightOdd I =>
        ChargedSM.coefficient I Y (leftOddAlphabetEquiv mark l) r •
          (ChargedPolynomial.odd ChargedSM.EvenPolynomial (Sum.inl (leftOddAlphabetEquiv mark l) : GradedGauge.OddIndex I) *
           ChargedPolynomial.odd ChargedSM.EvenPolynomial (Sum.inr r : GradedGauge.OddIndex I)))
    _=_ := Equiv.sum_comp (leftOddAlphabetEquiv mark) (fun l : ChargedSM.LeftOdd I =>
      ∑ r : ChargedSM.RightOdd I, ChargedSM.coefficient I Y l r •
        (ChargedPolynomial.odd ChargedSM.EvenPolynomial (Sum.inl l : GradedGauge.OddIndex I) *
         ChargedPolynomial.odd ChargedSM.EvenPolynomial (Sum.inr r : GradedGauge.OddIndex I)))

omit [Fintype T] [Fintype I] in
theorem actual_alphabet_complex_smul (mark : T ≃ I) (c : ℂ) (x : ChargedSM.LawAlgebra T) :
    alphabetFieldEquiv mark (c • x)=c • alphabetFieldEquiv mark x :=
  map_smul ((alphabetFieldEquiv mark).restrictScalars ℂ) c x

omit [Fintype T] [Fintype I] in
theorem actual_alphabet_lh (mark : T ≃ I) (i : T) (s : Fin 2) :
    alphabetFieldEquiv mark (lhOriginalElement T i s)=lhOriginalElement I (mark i) s := by
  rw [lh_original_literal,lh_original_literal,map_sub,map_smul,map_smul,
    actual_alphabet_generator,actual_alphabet_generator]
  rfl

omit [Fintype T] [Fintype I] in
theorem actual_alphabet_neutral_pair (mark : T ≃ I) (i j : T) :
    alphabetFieldEquiv mark (neutralOriginalPair T i j)=neutralOriginalPair I (mark i) (mark j) := by
  simp only [neutralOriginalPair,map_sub,map_mul,actual_alphabet_lh]

def pullbackWeinberg (mark : T ≃ I) (κ : I → I → ℂ) : T → T → ℂ :=
  fun i j => κ (mark i) (mark j)

theorem actual_alphabet_neutral_operation (mark : T ≃ I) (κ : I → I → ℂ) :
    alphabetFieldEquiv mark (neutralWeinbergOperation T (pullbackWeinberg mark κ))=
      neutralWeinbergOperation I κ := by
  classical
  unfold neutralWeinbergOperation pullbackWeinberg
  simp only [actual_alphabet_complex_smul,map_sum,actual_alphabet_neutral_pair]
  apply congrArg (fun z : ChargedSM.LawAlgebra I => (1/2 : ℂ) • z)
  calc
    (∑ i : T,∑ j : T,κ (mark i) (mark j) • neutralOriginalPair I (mark i) (mark j))=
        ∑ i : T,∑ j : I,κ (mark i) j • neutralOriginalPair I (mark i) j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp mark (fun j : I => κ (mark i) j • neutralOriginalPair I (mark i) j)
    _=(∑ i : I,∑ j : I,κ i j • neutralOriginalPair I i j) :=
      Equiv.sum_comp mark (fun i : I => ∑ j : I,κ i j • neutralOriginalPair I i j)

omit [Fintype T] [Fintype I] in
theorem actual_pullback_dirac_convention (mark : T ≃ I) (Y : ChargedSM.YukawaParameters I) :
    diracToChiralYukawa T (pullbackYukawa mark Y)=pullbackYukawa mark (diracToChiralYukawa I Y) := rfl

theorem actual_alphabet_physical_charged_law (mark : T ≃ I) (Y : ChargedSM.YukawaParameters I) :
    alphabetFieldEquiv mark (physicalChargedLaw T (pullbackYukawa mark Y))=physicalChargedLaw I Y := by
  unfold physicalChargedLaw realChargedOperation realLawCompletion
  rw [actual_pullback_dirac_convention,map_add,actual_alphabet_hc_square]
  simp only [actual_alphabet_charged_operation]

theorem actual_alphabet_real_neutral_law (mark : T ≃ I) (κ : I → I → ℂ) :
    alphabetFieldEquiv mark (realNeutralWeinbergOperation T (pullbackWeinberg mark κ))=
      realNeutralWeinbergOperation I κ := by
  unfold realNeutralWeinbergOperation realLawCompletion
  rw [map_add,actual_alphabet_hc_square]
  simp only [actual_alphabet_neutral_operation]

end AASCKleinGordon.StructuralSM.CurrentMatter
