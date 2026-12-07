import SSMCustodialMatterFirstJetAction
import SSMCustodialMatterGeneratorRows
import SSMFermionJetFirstGenerators

/-! Exact whole-jet images of the original fields and all four derivative
slots, from the derived inverse-coordinate rows. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open Matrix CustodialScalar GradedGauge
open scoped TensorProduct
universe u
variable (I : Type u) [Fintype I]
attribute [local irreducible] fermionJetTensorEquiv rightFirstTensor rightFirstLaw fermionJetFirstEquiv

theorem actual_right_first_odd_linear (R : SU2) (x : FermionJetIndex (OddIndex I) →₀ ℂ) :
    rightFirstLaw I R (fermionJetOddLinear I x)=
      fermionJetOddLinear I (fermionJetFirstEquiv ℂ (OddIndex I) (oddRightFree I R) (fun _ => 0) x) := by
  apply (fermionJetTensorEquiv I).injective
  rw [actual_right_first_tensor_square,fermion_jet_odd_linear_tensor,fermion_jet_odd_linear_tensor]
  change rightFirstTensor I R ((1 : ChargedSM.EvenPolynomial) ⊗ₜ[ℂ] ExteriorAlgebra.ι ℂ x)=_
  unfold rightFirstTensor
  change evenPolynomialRight R (1 : ChargedSM.EvenPolynomial) ⊗ₜ[ℂ]
    exteriorAut _ (ExteriorAlgebra.ι ℂ x)=_
  rw [map_one,exterior_aut_generator]

theorem actual_right_first_field (R : SU2) (a : FermionInternalIndex I)
    (s : Fin 2) (j : FermionJetSlot) :
    rightFirstLaw I R (fermionFieldGenerator I (a,s) j)=
      ∑ b,internalRightMatrix I R⁻¹ a b • fermionFieldGenerator I (b,s) j := by
  change rightFirstLaw I R (ChargedPolynomial.odd ChargedSM.EvenPolynomial (fermionFieldIndex I (a,s),j))=_
  rw [← fermion_jet_odd_linear_single,← fermion_jet_insert_single,actual_right_first_odd_linear]
  cases j with
  | none =>
    rw [fermion_jet_first_equiv_value,actual_right_dual_field_basis]
    simp only [map_sum,map_smul,fermion_jet_insert_single,fermion_jet_odd_linear_single,fermionFieldGenerator]
  | some mu =>
    rw [fermion_jet_first_equiv_derivative,actual_right_dual_field_basis]
    simp only [LinearMap.zero_apply,map_zero,add_zero,map_sum,map_smul,
      fermion_jet_insert_single,fermion_jet_odd_linear_single,fermionFieldGenerator]

theorem actual_right_first_conjugate (R : SU2) (a : FermionInternalIndex I)
    (s : Fin 2) (j : FermionJetSlot) :
    rightFirstLaw I R (fermionConjugateGenerator I (a,s) j)=
      ∑ b,star (internalRightMatrix I R⁻¹ a b) • fermionConjugateGenerator I (b,s) j := by
  change rightFirstLaw I R (ChargedPolynomial.odd ChargedSM.EvenPolynomial (fermionConjugateFieldIndex I (a,s),j))=_
  rw [← fermion_jet_odd_linear_single,← fermion_jet_insert_single,actual_right_first_odd_linear]
  cases j with
  | none =>
    rw [fermion_jet_first_equiv_value,actual_right_dual_conjugate_basis]
    simp only [map_sum,map_smul,fermion_jet_insert_single,fermion_jet_odd_linear_single,fermionConjugateGenerator]
  | some mu =>
    rw [fermion_jet_first_equiv_derivative,actual_right_dual_conjugate_basis]
    simp only [LinearMap.zero_apply,map_zero,add_zero,map_sum,map_smul,
      fermion_jet_insert_single,fermion_jet_odd_linear_single,fermionConjugateGenerator]

end AASCKleinGordon.StructuralSM.CustodialMatter
