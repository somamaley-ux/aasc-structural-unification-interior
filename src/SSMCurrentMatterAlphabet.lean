import SSMCurrentMatterSourcePorts

/-! Actual cross-alphabet retained field equivalence. Every family leg changes
through one bijection while color,weak,spin,conjugate slots and the even Higgs
coefficient ring are preserved. This constructs the field map before any
whole-law square;it is not an assumed family covariance certificate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASCKleinGordon.StructuralSM.CurrentMatter
open ActualLawReception GradedGauge

variable {T I : Type}

def leftAlphabetEquiv (mark : T ≃ I) : ChargedSM.LeftComponent T ≃ ChargedSM.LeftComponent I :=
  Equiv.sumCongr (Equiv.prodCongr mark (Equiv.refl (Fin 3 × Fin 2 × Fin 2)))
    (Equiv.prodCongr mark (Equiv.refl (Fin 2 × Fin 2)))

def rightAlphabetEquiv (mark : T ≃ I) : ChargedSM.RightComponent T ≃ ChargedSM.RightComponent I :=
  Equiv.sumCongr (Equiv.prodCongr mark (Equiv.refl (Fin 3 × Fin 2)))
    (Equiv.sumCongr (Equiv.prodCongr mark (Equiv.refl (Fin 3 × Fin 2)))
      (Equiv.prodCongr mark (Equiv.refl (Fin 2))))

def nativeOddAlphabetEquiv (mark : T ≃ I) : GradedGauge.OddIndex T ≃ GradedGauge.OddIndex I :=
  Equiv.sumCongr (Equiv.prodCongr (leftAlphabetEquiv mark) (Equiv.refl Bool))
    (Equiv.prodCongr (rightAlphabetEquiv mark) (Equiv.refl Bool))

def alphabetLinear (mark : T ≃ I) :
    (GradedGauge.OddIndex T →₀ ChargedSM.EvenPolynomial) ≃ₗ[ChargedSM.EvenPolynomial]
      (GradedGauge.OddIndex I →₀ ChargedSM.EvenPolynomial) :=
  Finsupp.domLCongr (nativeOddAlphabetEquiv mark)

def alphabetFieldEquiv (mark : T ≃ I) : ChargedSM.LawAlgebra T ≃ₐ[ChargedSM.EvenPolynomial]
    ChargedSM.LawAlgebra I :=
  AlgEquiv.ofAlgHom (ExteriorAlgebra.map (alphabetLinear mark).toLinearMap)
    (ExteriorAlgebra.map (alphabetLinear mark).symm.toLinearMap)
    (by apply ExteriorAlgebra.hom_ext; ext x; simp)
    (by apply ExteriorAlgebra.hom_ext; ext x; simp)

theorem actual_alphabet_generator (mark : T ≃ I) (k : GradedGauge.OddIndex T) :
    alphabetFieldEquiv mark (ChargedPolynomial.odd ChargedSM.EvenPolynomial k)=
      ChargedPolynomial.odd ChargedSM.EvenPolynomial (nativeOddAlphabetEquiv mark k) := by
  simp [alphabetFieldEquiv,alphabetLinear,ChargedPolynomial.odd]

theorem actual_alphabet_coefficient (mark : T ≃ I) (r : ChargedSM.EvenPolynomial) :
    alphabetFieldEquiv mark (algebraMap ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra T) r)=
      algebraMap ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra I) r :=
  (alphabetFieldEquiv mark).commutes r

theorem actual_alphabet_conjugate_index (mark : T ≃ I) (k : GradedGauge.OddIndex T) :
    nativeOddAlphabetEquiv mark (oddConjugateIndex T k)=
      oddConjugateIndex I (nativeOddAlphabetEquiv mark k) := by
  rcases k with ⟨k,b⟩ | ⟨k,b⟩
  · cases k <;> rfl
  · rcases k with k | k
    · rfl
    · cases k <;> rfl

theorem actual_alphabet_left_cell_generator (mark : T ≃ I) (kind : MatterKind)
    (i : T) (c : LeftColor kind) (s : Fin 2) (b : Bool) :
    alphabetFieldEquiv mark (leftField T kind i c s b)=leftField I kind (mark i) c s b := by
  unfold leftField
  rw [actual_alphabet_generator]
  cases kind <;> rfl

theorem actual_alphabet_right_cell_generator (mark : T ≃ I) (kind : MatterKind)
    (i : T) (c : RightColor kind) (s : Fin 2) (b : Bool) :
    alphabetFieldEquiv mark (rightField T kind i c s b)=rightField I kind (mark i) c s b := by
  unfold rightField
  rw [actual_alphabet_generator]
  cases kind with
  | neutralWeak => exact Empty.elim c
  | colorlessCharged => rfl
  | coloredUp => rfl
  | coloredDown => rfl

theorem actual_alphabet_hc_square (mark : T ≃ I) (x : ChargedSM.LawAlgebra T) :
    alphabetFieldEquiv mark (actualRetainedHc T x)=actualRetainedHc I (alphabetFieldEquiv mark x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [actual_retained_hc_coefficient,actual_alphabet_coefficient,
      actual_alphabet_coefficient,actual_retained_hc_coefficient]
  | ι m =>
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,actual_retained_hc_add,hx,hy]
    | single k r =>
      have hs : Finsupp.single k r=r • Finsupp.single k (1 : ChargedSM.EvenPolynomial) := by simp
      rw [hs,map_smul]
      change alphabetFieldEquiv mark (actualRetainedHc T (r • ChargedPolynomial.odd ChargedSM.EvenPolynomial k))=
        actualRetainedHc I (alphabetFieldEquiv mark (r • ChargedPolynomial.odd ChargedSM.EvenPolynomial k))
      rw [actual_retained_hc_coefficient_smul,map_smul,actual_retained_hc_odd,
        actual_alphabet_generator,map_smul,actual_alphabet_generator,
        actual_retained_hc_coefficient_smul,actual_retained_hc_odd,actual_alphabet_conjugate_index]
  | mul x y hx hy => simp only [map_mul,actual_retained_hc_mul,hx,hy]
  | add x y hx hy => simp only [map_add,actual_retained_hc_add,hx,hy]

end AASCKleinGordon.StructuralSM.CurrentMatter
