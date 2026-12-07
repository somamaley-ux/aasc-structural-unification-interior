import SSMCustodialFamilyInternalUnitary
import SSMCustodialMatterConnectionCommutation

/-! A constant family substitution commutes with every actual species gauge
operand. The formed receiving square follows without assuming a commutant or
kinetic conclusion and without changing the source's positive couplings. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialFamilyReception
open GradedGauge Matrix LocalLaw PhysicalOperative CustodialMatter
open RetainedSource.GaugeFactorCommutant
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

def speciesFamilyUnitary (F : GenerationPacket.OriginalFamilyBasis I) :
    ChiralSpecies → unitary (Matrix I I ℂ)
  | .quarkDoublet => F.quarkLeft
  | .leptonDoublet => F.leptonLeft
  | .upConjugate => GenerationPacket.dualBasisUnitary F.upRight
  | .downConjugate => GenerationPacket.dualBasisUnitary F.downRight
  | .chargedConjugate => GenerationPacket.dualBasisUnitary F.chargedRight

theorem actual_internal_family_species (F : GenerationPacket.OriginalFamilyBasis I)
    (f : ChiralSpecies) (i : I) (k : ChiralGaugeIndex f)
    (x : FermionInternalIndex I → ℂ) :
    internalFamily I F x (fermionSpeciesSlot I f i k)=
      ∑ j : I,(speciesFamilyUnitary I F f : Matrix I I ℂ) i j*
        x (fermionSpeciesSlot I f j k) := by
  cases f <;> rfl

omit [DecidableEq I] in
theorem actual_family_finite_row_expand {B : Type*} [Fintype B] [DecidableEq B]
    {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (c : I → ℂ) (beta : I → B) (x : B → V) :
    (∑ b : B,(∑ j : I,c j*((Pi.single b (1 : ℂ) : B → ℂ) (beta j))) • x b)=
      ∑ j : I,c j • x (beta j) := by
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [Pi.single_apply,eq_comm]

theorem actual_internal_family_matrix_species_row
    {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (F : GenerationPacket.OriginalFamilyBasis I) (f : ChiralSpecies)
    (i : I) (k : ChiralGaugeIndex f) (x : FermionInternalIndex I → V) :
    (∑ b : FermionInternalIndex I,internalFamilyMatrix I F (fermionSpeciesSlot I f i k) b • x b)=
      ∑ j : I,(speciesFamilyUnitary I F f : Matrix I I ℂ) i j •
        x (fermionSpeciesSlot I f j k) := by
  change (∑ b : FermionInternalIndex I,
    internalFamily I F (Pi.single b 1) (fermionSpeciesSlot I f i k) • x b)=_
  simp_rw [actual_internal_family_species]
  exact actual_family_finite_row_expand I _ _ x

theorem actual_family_species_connection_square (F : GenerationPacket.OriginalFamilyBasis I)
    (M : ∀ f : ChiralSpecies,Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ)
    (x : FermionInternalIndex I → ℂ) :
    (fermionSpeciesMatrix I M).mulVec (internalFamily I F x)=
      internalFamily I F ((fermionSpeciesMatrix I M).mulVec x) := by
  have h (f : ChiralSpecies) (i : I) (k : ChiralGaugeIndex f) :
      (fermionSpeciesMatrix I M).mulVec (internalFamily I F x) (fermionSpeciesSlot I f i k)=
        internalFamily I F ((fermionSpeciesMatrix I M).mulVec x) (fermionSpeciesSlot I f i k) := by
    rw [actual_species_row,actual_internal_family_species]
    simp_rw [actual_internal_family_species,actual_species_row]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  funext k
  rcases k with ⟨i,c,a⟩ | (⟨i,a⟩ | (⟨i,c⟩ | (⟨i,c⟩ | i)))
  · exact h .quarkDoublet i (c,a)
  · exact h .leptonDoublet i a
  · exact h .upConjugate i c
  · exact h .downConjugate i c
  · exact h .chargedConjugate i ()

theorem actual_family_species_matrices_commute (F : GenerationPacket.OriginalFamilyBasis I)
    (M : ∀ f : ChiralSpecies,Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ) :
    fermionSpeciesMatrix I M*internalFamilyMatrix I F=
      internalFamilyMatrix I F*fermionSpeciesMatrix I M := by
  ext a b
  have h := actual_family_species_connection_square I F M (Pi.single b 1)
  simp_rw [← actual_internal_family_matrix_action] at h
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec] at h
  simpa only [Matrix.mulVec_single_one] using congrFun h a

theorem actual_family_formed_connection_commutes (F : GenerationPacket.OriginalFamilyBasis I)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p) (mu : Fin 4) :
    fermionFormedConnection I p A mu*internalFamilyMatrix I F=
      internalFamilyMatrix I F*fermionFormedConnection I p A mu :=
  actual_family_species_matrices_commute I F _

theorem actual_family_internal_inverse_star (F : GenerationPacket.OriginalFamilyBasis I) :
    internalFamilyMatrix I F*(internalFamilyMatrix I F).conjTranspose=1 :=
  Matrix.mem_unitaryGroup_iff.mp (actual_internal_family_matrix_unitary I F)

theorem actual_family_internal_star_inverse (F : GenerationPacket.OriginalFamilyBasis I) :
    (internalFamilyMatrix I F).conjTranspose*internalFamilyMatrix I F=1 :=
  Matrix.mem_unitaryGroup_iff'.mp (actual_internal_family_matrix_unitary I F)

theorem actual_family_formed_transformed_potential (F : GenerationPacket.OriginalFamilyBasis I)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p) (mu : Fin 4) :
    fermionTransformedPotential (internalFamilyMatrix I F)
        (internalFamilyMatrix I F).conjTranspose 0 (fermionFormedConnection I p A mu)=
      fermionFormedConnection I p A mu := by
  unfold fermionTransformedPotential
  rw [Matrix.zero_mul,smul_zero,sub_zero,← actual_family_formed_connection_commutes,
    Matrix.mul_assoc,actual_family_internal_inverse_star,Matrix.mul_one]

end AASCKleinGordon.StructuralSM.CustodialFamilyReception
