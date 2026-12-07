import SSMCustodialFamilyConnection
import SSMCustodialFamilyConjugation
import SSMFermionJetFirstGenerators

/-! Actual family matrix rows on every original and conjugate field and
all four derivative slots. Rows are computed from the same free substitution;
there is no supplied field covariance or kinetic-invariance certificate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialFamilyReception
open GradedGauge Matrix LocalLaw
open RetainedSource.GaugeFactorCommutant
open scoped TensorProduct
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

theorem actual_family_free_field_basis (F : GenerationPacket.OriginalFamilyBasis I)
    (a : FermionInternalIndex I) (s : Fin 2) :
    familyFreeEquiv I F (Finsupp.single (fermionFieldIndex I (a,s)) 1)=
      ∑ b : FermionInternalIndex I,internalFamilyMatrix I F a b •
        Finsupp.single (fermionFieldIndex I (b,s)) 1 := by
  obtain ⟨⟨f,i,k⟩,rfl⟩ := (fermionSpeciesCoordinates I).symm.surjective a
  rw [actual_family_free_equiv_single]
  calc
    _=∑ j : I,(speciesFamilyUnitary I F f : Matrix I I ℂ) i j •
        Finsupp.single (fermionFieldIndex I (fermionSpeciesSlot I f j k,s)) 1 := by
      cases f <;> rfl
    _=_ := (actual_internal_family_matrix_species_row I F f i k
      (fun b => Finsupp.single (fermionFieldIndex I (b,s)) (1 : ℂ))).symm

theorem actual_family_free_conjugate_basis (F : GenerationPacket.OriginalFamilyBasis I)
    (a : FermionInternalIndex I) (s : Fin 2) :
    familyFreeEquiv I F (Finsupp.single (fermionConjugateFieldIndex I (a,s)) 1)=
      ∑ b : FermionInternalIndex I,star (internalFamilyMatrix I F a b) •
        Finsupp.single (fermionConjugateFieldIndex I (b,s)) 1 := by
  have h := congrArg (familyConjugateFree I) (actual_family_free_field_basis I F a s)
  change conjugateFreeSwap (oddConjugateIndex I)
    (familyFreeEquiv I F (Finsupp.single (fermionFieldIndex I (a,s)) 1))=_ at h
  rw [actual_family_free_conjugate] at h
  rw [map_sum] at h
  simp only [map_smulₛₗ] at h
  change familyFreeEquiv I F
      (conjugateFreeSwap (oddConjugateIndex I) (Finsupp.single (fermionFieldIndex I (a,s)) 1))=
    ∑ b : FermionInternalIndex I,star (internalFamilyMatrix I F a b) •
      conjugateFreeSwap (oddConjugateIndex I) (Finsupp.single (fermionFieldIndex I (b,s)) 1) at h
  simpa only [conjugate_free_swap_single,star_one,fermion_field_conjugation] using h

theorem actual_family_first_odd_linear (F : GenerationPacket.OriginalFamilyBasis I)
    (x : FermionJetIndex (OddIndex I) →₀ ℂ) :
    familyFirstLawEquiv I F (fermionJetOddLinear I x)=
      fermionJetOddLinear I (familyFirstFree I F x) := by
  apply (fermionJetTensorEquiv I).injective
  rw [actual_family_first_tensor_square,fermion_jet_odd_linear_tensor,fermion_jet_odd_linear_tensor]
  change (1 : ChargedSM.EvenPolynomial) ⊗ₜ[ℂ]
      exteriorAut (familyFirstFree I F) (ExteriorAlgebra.ι ℂ x)=_
  rw [exterior_aut_generator]

theorem actual_family_first_field (F : GenerationPacket.OriginalFamilyBasis I)
    (a : FermionInternalIndex I) (s : Fin 2) (j : FermionJetSlot) :
    familyFirstLawEquiv I F (fermionFieldGenerator I (a,s) j)=
      ∑ b : FermionInternalIndex I,internalFamilyMatrix I F a b •
        fermionFieldGenerator I (b,s) j := by
  change familyFirstLawEquiv I F
    (ChargedPolynomial.odd ChargedSM.EvenPolynomial (fermionFieldIndex I (a,s),j))=_
  rw [← fermion_jet_odd_linear_single,← fermion_jet_insert_single,actual_family_first_odd_linear]
  cases j with
  | none =>
    rw [actual_family_first_value,actual_family_free_field_basis]
    simp only [map_sum,map_smul,fermion_jet_insert_single,fermion_jet_odd_linear_single,
      fermionFieldGenerator]
  | some mu =>
    rw [actual_family_first_derivative,actual_family_free_field_basis]
    simp only [map_sum,map_smul,fermion_jet_insert_single,fermion_jet_odd_linear_single,
      fermionFieldGenerator]

theorem actual_family_first_conjugate (F : GenerationPacket.OriginalFamilyBasis I)
    (a : FermionInternalIndex I) (s : Fin 2) (j : FermionJetSlot) :
    familyFirstLawEquiv I F (fermionConjugateGenerator I (a,s) j)=
      ∑ b : FermionInternalIndex I,star (internalFamilyMatrix I F a b) •
        fermionConjugateGenerator I (b,s) j := by
  change familyFirstLawEquiv I F
    (ChargedPolynomial.odd ChargedSM.EvenPolynomial (fermionConjugateFieldIndex I (a,s),j))=_
  rw [← fermion_jet_odd_linear_single,← fermion_jet_insert_single,actual_family_first_odd_linear]
  cases j with
  | none =>
    rw [actual_family_first_value,actual_family_free_conjugate_basis]
    simp only [map_sum,map_smul,fermion_jet_insert_single,fermion_jet_odd_linear_single,
      fermionConjugateGenerator]
  | some mu =>
    rw [actual_family_first_derivative,actual_family_free_conjugate_basis]
    simp only [map_sum,map_smul,fermion_jet_insert_single,fermion_jet_odd_linear_single,
      fermionConjugateGenerator]

end AASCKleinGordon.StructuralSM.CustodialFamilyReception
