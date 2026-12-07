import SSMOperatorChargeSelection
import SSMGradedGaugePhysicalHc

/-! The actual old charged algebra, conservatively included in the accepted
SAME-H common first jets and then in all ordered derivatives.  These maps
retain the entire old algebra; no scalar valuation of odd fields is used. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorLaw
open GradedGauge CommonBosonicJet OperatorCharge
open scoped TensorProduct
universe u

def evenValueRename : ChargedSM.EvenPolynomial →ₐ[ℂ] EvenJetPolynomial :=
  MvPolynomial.rename (fun k => (.inl k, []))

theorem common_even_old_polynomial (p : ChargedSM.EvenPolynomial) :
    commonEvenInclude (BosonicJet.oldEvenInclude p) = evenValueRename p := by
  have h : commonEvenInclude.comp BosonicJet.oldEvenIncludeAlg = evenValueRename := by
    apply MvPolynomial.algHom_ext
    intro k
    simpa [evenValueRename] using common_even_value_generator k
  exact AlgHom.congr_fun h p

def originalLawToRaw (I : Type u) : ChargedSM.LawAlgebra I →ₐ[ℂ] LocalJetAlgebra I :=
  (commonInclude I).comp ((commonFermionLawInclude I).comp
    ((fermionJetLawInclude I).restrictScalars ℂ))

theorem original_law_common_square (I : Type u) (x : ChargedSM.LawAlgebra I) :
    originalLawToRaw I x =
      commonInclude I (commonFermionLawInclude I (fermionJetLawInclude I x)) := rfl

theorem original_law_to_raw_injective (I : Type u) :
    Function.Injective (originalLawToRaw I) := by
  intro x y h
  exact fermion_jet_law_injective I
    (actual_common_fermion_law_include_injective I (common_include_injective I h))

theorem original_to_raw_coefficient (I : Type u) (p : ChargedSM.EvenPolynomial) :
    originalLawToRaw I (algebraMap ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra I) p) =
      evenValueRename p ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddJet I →₀ ℂ)) := by
  rw [original_law_common_square, fermion_jet_same_even_coefficient]
  change commonInclude I (commonTensorInclude I
    (exteriorTensorEquiv ChargedSM.EvenPolynomial (FermionJetIndex (OddIndex I))
      (algebraMap ChargedSM.EvenPolynomial _ p))) = _
  rw [exterior_tensor_coefficient, actual_same_coefficient_and_all_odd_jets]
  simp only [commonInclude, Algebra.TensorProduct.map_tmul, map_one,
    common_even_old_polynomial]

theorem original_to_raw_odd (I : Type u) (k : OddIndex I) :
    originalLawToRaw I (ChargedPolynomial.odd ChargedSM.EvenPolynomial k) =
      oddGenerator I (k, []) := by
  rw [original_law_common_square]
  change commonInclude I (commonTensorInclude I
    (exteriorTensorEquiv ChargedSM.EvenPolynomial (FermionJetIndex (OddIndex I))
      (fermionJetExteriorInclude ChargedSM.EvenPolynomial (OddIndex I)
        (ChargedPolynomial.odd ChargedSM.EvenPolynomial k)))) = _
  rw [fermion_jet_include_generator, exterior_tensor_odd,
    actual_same_coefficient_and_all_odd_jets]
  simp [commonInclude, firstOddExteriorInclude, ChargedPolynomial.odd,
    first_odd_insert_single, slotWord, oddGenerator]

end AASCKleinGordon.StructuralSM.OperatorLaw
