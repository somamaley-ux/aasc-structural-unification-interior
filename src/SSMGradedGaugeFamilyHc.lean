import SSMGradedGaugeFamilyAlgebra

/-! The actual five-family substitutions respect the retained antilinear,
order-reversing h.c. on the entire exterior algebra. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

theorem full_family_hc_generator (F : GenerationPacket.OriginalFamilyBasis I) (k : OddIndex I) :
    actualRetainedHc I (fullFamilyLawMap I F (ChargedPolynomial.odd ChargedSM.EvenPolynomial k))=
      fullFamilyLawMap I F (actualRetainedHc I (ChargedPolynomial.odd ChargedSM.EvenPolynomial k)) := by
  rw [full_family_generator,actual_retained_hc_sum,actual_retained_hc_odd,full_family_generator]
  simp only [actual_retained_hc_smul,actual_retained_hc_odd,
    odd_family_conjugate_member,odd_family_unitary_conjugate,
    dual_basis_unitary_entry,odd_family_conjugate_replace]

theorem full_family_hc_commutes (F : GenerationPacket.OriginalFamilyBasis I)
    (x : ChargedSM.LawAlgebra I) :
    actualRetainedHc I (fullFamilyLawMap I F x)=fullFamilyLawMap I F (actualRetainedHc I x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap p =>
    rw [AlgHom.commutes,actual_retained_hc_coefficient,AlgHom.commutes]
  | ι m =>
    induction m using Finsupp.induction_linear with
    | zero => simp only [map_zero,actual_retained_hc_zero]
    | add m n hm hn => simp only [map_add,actual_retained_hc_add,hm,hn]
    | single k p =>
      have h : ExteriorAlgebra.ι ChargedSM.EvenPolynomial (Finsupp.single k p)=
          p • ChargedPolynomial.odd ChargedSM.EvenPolynomial k := by
        rw [ChargedPolynomial.odd,← map_smul]
        congr 1;simp
      rw [h,map_smul,actual_retained_hc_coefficient_smul,
        actual_retained_hc_coefficient_smul,map_smul,full_family_hc_generator]
  | mul x y hx hy => simp only [map_mul,actual_retained_hc_mul,hx,hy]
  | add x y hx hy => simp only [map_add,actual_retained_hc_add,hx,hy]

theorem full_family_real_completion (F : GenerationPacket.OriginalFamilyBasis I)
    (x : ChargedSM.LawAlgebra I) :
    fullFamilyLawMap I F (x+actualRetainedHc I x)=
      fullFamilyLawMap I F x+actualRetainedHc I (fullFamilyLawMap I F x) := by
  rw [map_add,full_family_hc_commutes]

end AASCKleinGordon.StructuralSM.GradedGauge
