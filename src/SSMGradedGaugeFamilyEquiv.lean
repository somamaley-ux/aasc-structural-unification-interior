import SSMGradedGaugeFamilyAlgebra

/-! Composition and inverse for the actual five-family substitution on the
whole retained exterior law. Every gauge/spin/tag coordinate stays explicit. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

theorem full_family_generator_composition (F G : GenerationPacket.OriginalFamilyBasis I)
    (k : OddIndex I) :
    fullFamilyLawMap I G (fullFamilyLawMap I F (ChargedPolynomial.odd ChargedSM.EvenPolynomial k))=
      fullFamilyLawMap I (familyBasisProduct I F G) (ChargedPolynomial.odd ChargedSM.EvenPolynomial k) := by
  rw [full_family_generator,map_sum,full_family_generator]
  simp only [full_family_complex_smul,full_family_generator,odd_family_replace_unitary,
    odd_family_replace_member,odd_family_replace_replace,odd_family_unitary_product]
  exact family_row_composition I _ _ _ _

theorem full_family_law_composition (F G : GenerationPacket.OriginalFamilyBasis I) :
    (fullFamilyLawMap I G).comp (fullFamilyLawMap I F)=
      fullFamilyLawMap I (familyBasisProduct I F G) := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro m
  change fullFamilyLawMap I G (fullFamilyLawMap I F (ExteriorAlgebra.ι ChargedSM.EvenPolynomial m))=
    fullFamilyLawMap I (familyBasisProduct I F G) (ExteriorAlgebra.ι ChargedSM.EvenPolynomial m)
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single k r =>
    have h : ExteriorAlgebra.ι ChargedSM.EvenPolynomial (Finsupp.single k r)=
        r • ChargedPolynomial.odd ChargedSM.EvenPolynomial k := by
      rw [ChargedPolynomial.odd,← map_smul]
      congr 1;simp
    rw [h,map_smul,map_smul,map_smul,full_family_generator_composition]

theorem odd_family_unitary_one (k : OddIndex I) :
    oddFamilyUnitary I (familyBasisOne I) k=1 := by
  have h : familyBasisUnitary I (familyBasisOne I) (oddFamilyKind k)=1 := by
    cases oddFamilyKind k <;> rfl
  unfold oddFamilyUnitary
  rw [h]
  split
  · apply Subtype.ext
    ext i j
    rw [dual_basis_unitary_entry]
    simp [Matrix.one_apply]
  · rfl

theorem full_family_generator_identity (k : OddIndex I) :
    fullFamilyLawMap I (familyBasisOne I) (ChargedPolynomial.odd ChargedSM.EvenPolynomial k)=
      ChargedPolynomial.odd ChargedSM.EvenPolynomial k := by
  rw [full_family_generator,odd_family_unitary_one]
  simp [Matrix.one_apply,odd_family_replace_self]

theorem full_family_law_identity :
    fullFamilyLawMap I (familyBasisOne I)=
      AlgHom.id ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra I) := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro m
  change fullFamilyLawMap I (familyBasisOne I) (ExteriorAlgebra.ι ChargedSM.EvenPolynomial m)=
    ExteriorAlgebra.ι ChargedSM.EvenPolynomial m
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single k r =>
    have h : ExteriorAlgebra.ι ChargedSM.EvenPolynomial (Finsupp.single k r)=
        r • ChargedPolynomial.odd ChargedSM.EvenPolynomial k := by
      rw [ChargedPolynomial.odd,← map_smul]
      congr 1;simp
    rw [h,map_smul,full_family_generator_identity]

theorem family_basis_inverse_left (F : GenerationPacket.OriginalFamilyBasis I) :
    familyBasisProduct I (familyBasisInverse I F) F=familyBasisOne I := by
  cases F
  simp [familyBasisProduct,familyBasisInverse,familyBasisOne]

theorem family_basis_inverse_right (F : GenerationPacket.OriginalFamilyBasis I) :
    familyBasisProduct I F (familyBasisInverse I F)=familyBasisOne I := by
  cases F
  simp [familyBasisProduct,familyBasisInverse,familyBasisOne]

def fullFamilyLawEquiv (F : GenerationPacket.OriginalFamilyBasis I) :
    ChargedSM.LawAlgebra I ≃ₐ[ChargedSM.EvenPolynomial] ChargedSM.LawAlgebra I :=
  AlgEquiv.ofAlgHom (fullFamilyLawMap I F) (fullFamilyLawMap I (familyBasisInverse I F))
    (by rw [full_family_law_composition,family_basis_inverse_left,full_family_law_identity])
    (by rw [full_family_law_composition,family_basis_inverse_right,full_family_law_identity])

theorem full_family_equiv_apply (F : GenerationPacket.OriginalFamilyBasis I)
    (x : ChargedSM.LawAlgebra I) : fullFamilyLawEquiv I F x=fullFamilyLawMap I F x := rfl

theorem full_family_equiv_inverse_apply (F : GenerationPacket.OriginalFamilyBasis I)
    (x : ChargedSM.LawAlgebra I) :
    (fullFamilyLawEquiv I F).symm x=fullFamilyLawMap I (familyBasisInverse I F) x := rfl

end AASCKleinGordon.StructuralSM.GradedGauge
