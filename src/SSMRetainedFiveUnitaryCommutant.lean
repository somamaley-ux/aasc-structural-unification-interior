import SSMRetainedFiveChiralCommutant
import SSMRetainedChiralKineticForm

/-! The unitary factors in the massless five-species commutant are derived
from the explicit canonical kinetic Hermitian form. This target remains
separate from the positive Weinberg law and original physical licensing. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open LocalLaw ActualGauge InvariantTrilinears
open scoped Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

theorem actual_family_mix_same_species (F : ChiralSpecies → Matrix I I ℂ)
    (f : ChiralSpecies) (i j : I) (v : ChiralGaugeCarrier f) :
    fiveChiralFamilyMix F (chiralFamilyInsert f i v) f j = F f j i • v := by
  simp [fiveChiralFamilyMix,chiralFamilyInsert,LinearMap.coe_single,Pi.single_apply]

theorem actual_family_mix_other_species (F : ChiralSpecies → Matrix I I ℂ)
    (f g : ChiralSpecies) (different : f ≠ g) (i j : I) (v : ChiralGaugeCarrier f) :
    fiveChiralFamilyMix F (chiralFamilyInsert f i v) g j = 0 := by
  simp [fiveChiralFamilyMix,chiralFamilyInsert,LinearMap.coe_single,different]

theorem actual_mixed_unit_probe_pair (F : ChiralSpecies → Matrix I I ℂ)
    (f : ChiralSpecies) (i j : I) :
    chiralKineticForm
      (fiveChiralFamilyMix F (chiralFamilyInsert f i (chiralUnitProbe f)))
      (fiveChiralFamilyMix F (chiralFamilyInsert f j (chiralUnitProbe f))) =
      ∑ k : I,star (F f k i) * F f k j := by
  unfold chiralKineticForm
  rw [Finset.sum_eq_single f]
  · simp only [actual_family_mix_same_species,actual_chiral_hermitian_smul,
      actual_chiral_probe_norm_one,mul_one]
  · intro g _ different
    simp only [actual_family_mix_other_species F f g (Ne.symm different),
      actual_chiral_hermitian_zero_left,Finset.sum_const_zero]
  · intro missing
    exact False.elim (missing (Finset.mem_univ f))

theorem actual_family_unitarity_recovered_from_kinetic
    (F : ChiralSpecies → Matrix I I ℂ)
    (preserves : ∀ x y : ChiralFamilyCarrier I,
      chiralKineticForm (fiveChiralFamilyMix F x) (fiveChiralFamilyMix F y) =
        chiralKineticForm x y) (f : ChiralSpecies) :
    F f ∈ Matrix.unitaryGroup I ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  have equation := preserves (chiralFamilyInsert f i (chiralUnitProbe f))
    (chiralFamilyInsert f j (chiralUnitProbe f))
  rw [actual_mixed_unit_probe_pair,actual_kinetic_form_single,
    actual_chiral_probe_norm_one] at equation
  simpa [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.one_apply] using equation

theorem actual_unitary_family_scalar_form (F : Matrix.unitaryGroup I ℂ) (x y : I → ℂ) :
    ∑ i,star (F.val.mulVec x i) * F.val.mulVec y i = ∑ i,star (x i) * y i := by
  have star_action : (fun i => star (F.val.mulVec x i)) =
      Matrix.vecMul (fun i => star (x i)) F.val.conjTranspose := by
    funext i
    simp [Matrix.mulVec,Matrix.vecMul,dotProduct,star_sum,star_mul,mul_comm]
  change (fun i => star (F.val.mulVec x i)) ⬝ᵥ F.val.mulVec y =
    (fun i => star (x i)) ⬝ᵥ y
  rw [star_action,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]
  have product := Matrix.mem_unitaryGroup_iff'.mp F.prop
  rw [Matrix.star_eq_conjTranspose] at product
  rw [product,Matrix.vecMul_one]

omit [DecidableEq I] in
theorem actual_family_mix_coordinate (F : ChiralSpecies → Matrix I I ℂ)
    (x : ChiralFamilyCarrier I) (f : ChiralSpecies) (i : I) (k : ChiralGaugeIndex f) :
    chiralGaugeCoordinates f (fiveChiralFamilyMix F x f i) k =
      (F f).mulVec (fun j => chiralGaugeCoordinates f (x f j) k) i := by
  simp [fiveChiralFamilyMix,Matrix.mulVec,dotProduct,map_sum,map_smul,smul_eq_mul]

theorem actual_five_unitary_family_preserves_kinetic
    (F : ChiralSpecies → Matrix.unitaryGroup I ℂ) (x y : ChiralFamilyCarrier I) :
    chiralKineticForm (fiveChiralFamilyMix (fun f => (F f).val) x)
      (fiveChiralFamilyMix (fun f => (F f).val) y) = chiralKineticForm x y := by
  unfold chiralKineticForm chiralHermitian
  apply Finset.sum_congr rfl
  intro f _
  simp only [actual_family_mix_coordinate]
  rw [Finset.sum_comm]
  calc
    (∑ k,∑ i,star ((F f).val.mulVec (fun j => chiralGaugeCoordinates f (x f j) k) i) *
        (F f).val.mulVec (fun j => chiralGaugeCoordinates f (y f j) k) i) =
      ∑ k,∑ i,star (chiralGaugeCoordinates f (x f i) k) *
        chiralGaugeCoordinates f (y f i) k := by
          apply Finset.sum_congr rfl
          intro k _
          exact actual_unitary_family_scalar_form (F f) _ _
    _ = _ := Finset.sum_comm

theorem actual_maximal_gauge_kinetic_commutant_constructs_five_unitaries
    (M : ChiralFamilyCarrier I →ₗ[ℂ] ChiralFamilyCarrier I)
    (commutes : ∀ g : SMGroup,
      M.comp (chiralFamilyAction I g) = (chiralFamilyAction I g).comp M)
    (preserves : ∀ x y : ChiralFamilyCarrier I,
      chiralKineticForm (M x) (M y) = chiralKineticForm x y) :
    ∃ F : ChiralSpecies → Matrix.unitaryGroup I ℂ,
      M = fiveChiralFamilyMix (fun f => (F f).val) := by
  obtain ⟨F,formed⟩ := actual_full_gauge_intertwiner_constructs_five_family_matrices M commutes
  refine ⟨fun f => ⟨F f,actual_family_unitarity_recovered_from_kinetic F ?_ f⟩,formed⟩
  intro x y
  rw [← formed]
  exact preserves x y

omit [DecidableEq I] in
theorem actual_family_mix_commutes_with_gauge (F : ChiralSpecies → Matrix I I ℂ)
    (g : SMGroup) :
    (fiveChiralFamilyMix F).comp (chiralFamilyAction I g) =
      (chiralFamilyAction I g).comp (fiveChiralFamilyMix F) := by
  apply LinearMap.ext
  intro x
  funext f j
  simp [fiveChiralFamilyMix,chiralFamilyAction,map_sum,map_smul]

def chiralMultiplicityIdentityKinetic
    (K : (f : ChiralSpecies) → ChiralGaugeCarrier f →ₗ[ℂ] ChiralGaugeCarrier f) :
    ChiralFamilyCarrier I →ₗ[ℂ] ChiralFamilyCarrier I where
  toFun x f i := K f (x f i)
  map_add' x y := by ext f i;exact map_add _ _ _
  map_smul' c x := by ext f i;exact map_smul _ _ _

omit [DecidableEq I] in
theorem actual_family_mix_commutes_with_multiplicity_identity_kinetic
    (F : ChiralSpecies → Matrix I I ℂ)
    (K : (f : ChiralSpecies) → ChiralGaugeCarrier f →ₗ[ℂ] ChiralGaugeCarrier f) :
    (fiveChiralFamilyMix F).comp (chiralMultiplicityIdentityKinetic K) =
      (chiralMultiplicityIdentityKinetic K).comp (fiveChiralFamilyMix F) := by
  apply LinearMap.ext
  intro x
  funext f j
  simp [fiveChiralFamilyMix,chiralMultiplicityIdentityKinetic,map_sum,map_smul]

theorem actual_five_family_matrix_presentation_injective :
    Function.Injective (fiveChiralFamilyMix (I:=I)) := by
  intro F G same
  funext f j i
  have equation := congrArg (fun L : ChiralFamilyCarrier I →ₗ[ℂ] ChiralFamilyCarrier I =>
    chiralGaugeCoordinates f (L (chiralFamilyInsert f i (chiralUnitProbe f)) f j)
      (chiralGaugeAnchor f)) same
  simpa [actual_family_mix_same_species,chiralUnitProbe,map_smul,Pi.single_apply]
    using equation

theorem actual_five_unitary_commutant_iff
    (K : (f : ChiralSpecies) → ChiralGaugeCarrier f →ₗ[ℂ] ChiralGaugeCarrier f)
    (M : ChiralFamilyCarrier I →ₗ[ℂ] ChiralFamilyCarrier I) :
    ((∀ g : SMGroup,M.comp (chiralFamilyAction I g) = (chiralFamilyAction I g).comp M) ∧
      M.comp (chiralMultiplicityIdentityKinetic K) = (chiralMultiplicityIdentityKinetic K).comp M ∧
      (∀ x y : ChiralFamilyCarrier I,chiralKineticForm (M x) (M y) = chiralKineticForm x y)) ↔
    ∃ F : ChiralSpecies → Matrix.unitaryGroup I ℂ,
      M = fiveChiralFamilyMix (fun f => (F f).val) := by
  constructor
  · rintro ⟨gauge,_,kinetic⟩
    exact actual_maximal_gauge_kinetic_commutant_constructs_five_unitaries M gauge kinetic
  · rintro ⟨F,formed⟩
    rw [formed]
    exact ⟨actual_family_mix_commutes_with_gauge _,
      actual_family_mix_commutes_with_multiplicity_identity_kinetic _ K,
      actual_five_unitary_family_preserves_kinetic F⟩

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
