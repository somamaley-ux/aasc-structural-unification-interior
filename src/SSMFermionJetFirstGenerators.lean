import SSMFermionJetFirstHc

/-! Exact images of the SAME universal field/derivative generators under
whole first-jet substitution. The inverse-group coefficient row follows
from the original representation comparison, not a free action premise. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u
variable (I : Type u) [Fintype I]
attribute [local irreducible] fermionJetTensorEquiv actualFermionFirstTensorEquiv
  actualFermionRowFirstLawEquiv fermionJetFirstEquiv

def fermionJetOddLinear : (FermionJetIndex (OddIndex I) →₀ ℂ) →ₗ[ℂ] FermionJetLaw I :=
  Finsupp.linearCombination ℂ (ChargedPolynomial.odd ChargedSM.EvenPolynomial)

omit [Fintype I] in
theorem fermion_jet_odd_linear_single (k : FermionJetIndex (OddIndex I)) :
    fermionJetOddLinear I (Finsupp.single k 1)=ChargedPolynomial.odd ChargedSM.EvenPolynomial k := by
  simp [fermionJetOddLinear]

omit [Fintype I] in
theorem fermion_jet_odd_linear_tensor (x : FermionJetIndex (OddIndex I) →₀ ℂ) :
    fermionJetTensorEquiv I (fermionJetOddLinear I x)=
      (1 : ChargedSM.EvenPolynomial) ⊗ₜ[ℂ] ExteriorAlgebra.ι ℂ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,TensorProduct.tmul_add]
  | single k r =>
    have hs : Finsupp.single k r=r • Finsupp.single k (1:ℂ) := by simp
    rw [hs,map_smul,map_smul,map_smul,TensorProduct.tmul_smul,fermion_jet_odd_linear_single]
    apply congrArg (fun x => r • x)
    unfold fermionJetTensorEquiv
    exact exterior_tensor_odd ChargedSM.EvenPolynomial _ k

theorem actual_fermion_first_odd_linear (g : ActualGauge.SMGroup)
    (C : FermionConnectionOperand I) (x : FermionJetIndex (OddIndex I) →₀ ℂ) :
    actualFermionRowFirstLawEquiv I g C (fermionJetOddLinear I x)=
      fermionJetOddLinear I (fermionJetFirstEquiv ℂ (OddIndex I)
        (freeCoordinateDualRepresentation (OddIndex I) (physicalOddRepresentation I) g)
          (fun mu => fermionOddRowLinear I (C mu)) x) := by
  apply (fermionJetTensorEquiv I).injective
  rw [actual_fermion_row_first_tensor_square,fermion_jet_odd_linear_tensor,
    fermion_jet_odd_linear_tensor]
  change actualFermionFirstTensorEquiv I g (fun mu => fermionOddRowLinear I (C mu))
    ((1 : ChargedSM.EvenPolynomial) ⊗ₜ[ℂ] ExteriorAlgebra.ι ℂ x)=_
  unfold actualFermionFirstTensorEquiv
  change polynomialAut _ (1 : ChargedSM.EvenPolynomial) ⊗ₜ[ℂ]
    exteriorAut _ (ExteriorAlgebra.ι ℂ x)=_
  rw [map_one,exterior_aut_generator]

theorem actual_fermion_first_field_value (g : ActualGauge.SMGroup)
    (C : FermionConnectionOperand I) (a : FermionInternalIndex I) (s : Fin 2) :
    actualFermionRowFirstLawEquiv I g C (fermionFieldGenerator I (a,s) none)=
      ∑ b,fermionActualGaugeMatrix I g⁻¹ a b • fermionFieldGenerator I (b,s) none := by
  change actualFermionRowFirstLawEquiv I g C
    (ChargedPolynomial.odd ChargedSM.EvenPolynomial (fermionFieldIndex I (a,s),none))=_
  rw [← fermion_jet_odd_linear_single]
  rw [← fermion_jet_insert_single,actual_fermion_first_odd_linear,
    fermion_jet_first_equiv_value,actual_fermion_dual_field_basis]
  simp only [map_sum,map_smul,fermion_jet_insert_single,fermion_jet_odd_linear_single,fermionFieldGenerator]


theorem actual_fermion_first_field_derivative (g : ActualGauge.SMGroup)
    (C : FermionConnectionOperand I) (mu : Fin 4) (a : FermionInternalIndex I) (s : Fin 2) :
    actualFermionRowFirstLawEquiv I g C (fermionFieldGenerator I (a,s) (some mu))=
      (∑ b,fermionActualGaugeMatrix I g⁻¹ a b • fermionFieldGenerator I (b,s) (some mu))+
        ∑ b,C mu a b • fermionFieldGenerator I (b,s) none := by
  change actualFermionRowFirstLawEquiv I g C
    (ChargedPolynomial.odd ChargedSM.EvenPolynomial (fermionFieldIndex I (a,s),some mu))=_
  rw [← fermion_jet_odd_linear_single]
  rw [← fermion_jet_insert_single,actual_fermion_first_odd_linear,
    fermion_jet_first_equiv_derivative,actual_fermion_dual_field_basis,fermion_odd_row_field]
  simp only [map_add,map_sum,map_smul,fermion_jet_insert_single,fermion_jet_odd_linear_single,fermionFieldGenerator]


theorem actual_fermion_first_conjugate_value (g : ActualGauge.SMGroup)
    (C : FermionConnectionOperand I) (a : FermionInternalIndex I) (s : Fin 2) :
    actualFermionRowFirstLawEquiv I g C (fermionConjugateGenerator I (a,s) none)=
      ∑ b,star (fermionActualGaugeMatrix I g⁻¹ a b) • fermionConjugateGenerator I (b,s) none := by
  change actualFermionRowFirstLawEquiv I g C
    (ChargedPolynomial.odd ChargedSM.EvenPolynomial (fermionConjugateFieldIndex I (a,s),none))=_
  rw [← fermion_jet_odd_linear_single]
  rw [← fermion_jet_insert_single,actual_fermion_first_odd_linear,
    fermion_jet_first_equiv_value,actual_fermion_dual_conjugate_basis]
  simp only [map_sum,map_smul,fermion_jet_insert_single,fermion_jet_odd_linear_single,fermionConjugateGenerator]


end AASCKleinGordon.StructuralSM.GradedGauge
