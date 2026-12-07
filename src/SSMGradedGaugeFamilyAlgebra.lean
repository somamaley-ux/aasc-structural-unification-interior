import SSMGradedGaugeFamilyCoordinates
import SSMGradedGaugeNeutralFamilyEquiv

/-! Actual five-unitary row substitutions on every retained odd generator.
The right all-left singlets receive conjugate rows. H and Hbar are fixed.
This constructs data before any charged/neutral covariance assertion. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

theorem dual_basis_unitary_entry (U : unitary (Matrix I I ℂ)) (i j : I) :
    (GenerationPacket.dualBasisUnitary U : Matrix I I ℂ) i j=star ((U : Matrix I I ℂ) i j) := by
  rw [GenerationPacket.dualBasisUnitary_coe]
  rfl

theorem dual_basis_unitary_involutive : Function.Involutive
    (GenerationPacket.dualBasisUnitary (I:=I)) := by
  intro U
  apply Subtype.ext
  ext i j
  rw [dual_basis_unitary_entry,dual_basis_unitary_entry,star_star]

theorem dual_basis_unitary_product (U V : unitary (Matrix I I ℂ)) :
    GenerationPacket.dualBasisUnitary (U*V)=
      GenerationPacket.dualBasisUnitary U*GenerationPacket.dualBasisUnitary V := by
  apply Subtype.ext
  ext i j
  rw [dual_basis_unitary_entry]
  change star (((U : Matrix I I ℂ)*(V : Matrix I I ℂ)) i j)=
    ((GenerationPacket.dualBasisUnitary U : Matrix I I ℂ)*
      (GenerationPacket.dualBasisUnitary V : Matrix I I ℂ)) i j
  rw [Matrix.mul_apply]
  exact family_conjugate_product_entry I _ _ i j

def familyBasisProduct (F G : GenerationPacket.OriginalFamilyBasis I) :
    GenerationPacket.OriginalFamilyBasis I where
  quarkLeft := F.quarkLeft*G.quarkLeft
  upRight := F.upRight*G.upRight
  downRight := F.downRight*G.downRight
  leptonLeft := F.leptonLeft*G.leptonLeft
  chargedRight := F.chargedRight*G.chargedRight

def familyBasisOne : GenerationPacket.OriginalFamilyBasis I where
  quarkLeft := 1
  upRight := 1
  downRight := 1
  leptonLeft := 1
  chargedRight := 1

def familyBasisInverse (F : GenerationPacket.OriginalFamilyBasis I) :
    GenerationPacket.OriginalFamilyBasis I where
  quarkLeft := F.quarkLeft⁻¹
  upRight := F.upRight⁻¹
  downRight := F.downRight⁻¹
  leptonLeft := F.leptonLeft⁻¹
  chargedRight := F.chargedRight⁻¹

theorem family_basis_unitary_product (F G : GenerationPacket.OriginalFamilyBasis I)
    (k : ChiralFamilyKind) :
    familyBasisUnitary I (familyBasisProduct I F G) k=
      familyBasisUnitary I F k*familyBasisUnitary I G k := by cases k <;> rfl

theorem odd_family_unitary_product (F G : GenerationPacket.OriginalFamilyBasis I) (k : OddIndex I) :
    oddFamilyUnitary I (familyBasisProduct I F G) k=oddFamilyUnitary I F k*oddFamilyUnitary I G k := by
  by_cases h : oddFamilyDual k
  · simp [oddFamilyUnitary,h,family_basis_unitary_product,dual_basis_unitary_product]
  · simp [oddFamilyUnitary,h,family_basis_unitary_product]

theorem odd_family_unitary_conjugate (F : GenerationPacket.OriginalFamilyBasis I) (k : OddIndex I) :
    oddFamilyUnitary I F (oddConjugateIndex I k)=
      GenerationPacket.dualBasisUnitary (oddFamilyUnitary I F k) := by
  cases h : oddFamilyDual k <;>
    simp [oddFamilyUnitary,odd_family_conjugate_dual,odd_family_conjugate_kind,h,
      (dual_basis_unitary_involutive I) _]

def fullFamilyImage (F : GenerationPacket.OriginalFamilyBasis I) (k : OddIndex I) :
    OddIndex I →₀ ChargedSM.EvenPolynomial :=
  ∑ j : I,(algebraMap ℂ ChargedSM.EvenPolynomial
    ((oddFamilyUnitary I F k : Matrix I I ℂ) (oddFamilyMember k) j)) •
      Finsupp.single (oddFamilyReplace k j) 1

def fullFamilyLinear (F : GenerationPacket.OriginalFamilyBasis I) :
    (OddIndex I →₀ ChargedSM.EvenPolynomial) →ₗ[ChargedSM.EvenPolynomial]
      (OddIndex I →₀ ChargedSM.EvenPolynomial) :=
  Finsupp.linearCombination ChargedSM.EvenPolynomial (fullFamilyImage I F)

def fullFamilyLawMap (F : GenerationPacket.OriginalFamilyBasis I) :
    ChargedSM.LawAlgebra I →ₐ[ChargedSM.EvenPolynomial] ChargedSM.LawAlgebra I :=
  ExteriorAlgebra.map (fullFamilyLinear I F)

theorem full_family_generator (F : GenerationPacket.OriginalFamilyBasis I) (k : OddIndex I) :
    fullFamilyLawMap I F (ChargedPolynomial.odd ChargedSM.EvenPolynomial k)=
      ∑ j : I,((oddFamilyUnitary I F k : Matrix I I ℂ) (oddFamilyMember k) j) •
        ChargedPolynomial.odd ChargedSM.EvenPolynomial (oddFamilyReplace k j) := by
  simp only [fullFamilyLawMap,ChargedPolynomial.odd,ExteriorAlgebra.map_apply_ι,
    fullFamilyLinear,Finsupp.linearCombination_single,one_smul,fullFamilyImage,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  exact IsScalarTower.algebraMap_smul ChargedSM.EvenPolynomial _ _

theorem full_family_complex_smul (F : GenerationPacket.OriginalFamilyBasis I)
    (c : ℂ) (x : ChargedSM.LawAlgebra I) :
    fullFamilyLawMap I F (c • x)=c • fullFamilyLawMap I F x :=
  map_smul ((fullFamilyLawMap I F).restrictScalars ℂ) c x

end AASCKleinGordon.StructuralSM.GradedGauge
