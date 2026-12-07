import SSMRetainedChiralBlockCommutant
import SSMRetainedQuarkCoordinateActions
import SSMRetainedWeakColorLinearCommutants

/-! Maximality at the level of complex-linear gauge intertwiners on the
actual five chiral species. Arbitrary finite family index, full input
operator, and actual SM gauge commutation are the premises. Five separate
family matrices are constructed as a conclusion. Kinetic unitarity and
original physical receiving remain subsequent obligations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open LocalLaw ActualGauge InvariantTrilinears

theorem actual_single_species_linear_commutant_scalar (f : ChiralSpecies)
    (T : ChiralGaugeCarrier f →ₗ[ℂ] ChiralGaugeCarrier f)
    (commutes : ∀ g : SMGroup, ∀ x : ChiralGaugeCarrier f,
      T (chiralGaugeRepresentation f g x) = chiralGaugeRepresentation f g (T x)) :
    ∃ c : ℂ,T = c • LinearMap.id := by
  cases f
  · exact actual_quark_intertwiner_scalar T commutes
  · apply actual_dual_color_linear_commutant_scalar T
    intro U x
    have equation := commutes (U,1,1) x
    change T ((↑((Unitary.toUnits (1 : unitary ℂ)) ^ (-4 : ℤ)) : ℂ) •
      contragredient (specialLinearAction 3 U) x) =
      (↑((Unitary.toUnits (1 : unitary ℂ)) ^ (-4 : ℤ)) : ℂ) •
        contragredient (specialLinearAction 3 U) (T x) at equation
    simpa using equation
  · apply actual_dual_color_linear_commutant_scalar T
    intro U x
    have equation := commutes (U,1,1) x
    change T ((↑((Unitary.toUnits (1 : unitary ℂ)) ^ (2 : ℤ)) : ℂ) •
      contragredient (specialLinearAction 3 U) x) =
      (↑((Unitary.toUnits (1 : unitary ℂ)) ^ (2 : ℤ)) : ℂ) •
        contragredient (specialLinearAction 3 U) (T x) at equation
    simpa using equation
  · apply actual_weak_linear_commutant_scalar T
    intro U x
    have equation := commutes (1,U,1) x
    change T ((↑((Unitary.toUnits (1 : unitary ℂ)) ^ (-3 : ℤ)) : ℂ) •
      specialLinearAction 2 U x) =
      (↑((Unitary.toUnits (1 : unitary ℂ)) ^ (-3 : ℤ)) : ℂ) •
        specialLinearAction 2 U (T x) at equation
    simpa only [map_one,Units.val_one,one_smul,one_zpow,actual_weak_matrix_action] using equation
  · refine ⟨T (1 : ℂ),?_⟩
    apply LinearMap.ext
    intro z
    simpa [ChiralGaugeCarrier,smul_eq_mul,mul_comm] using T.map_smul z (1 : ℂ)

theorem actual_full_gauge_intertwiner_each_block {I : Type} [DecidableEq I]
    (M : ChiralFamilyCarrier I →ₗ[ℂ] ChiralFamilyCarrier I)
    (commutes : ∀ g : SMGroup,
      M.comp (chiralFamilyAction I g) = (chiralFamilyAction I g).comp M)
    (f g : ChiralSpecies) (i j : I) (h : SMGroup) (x : ChiralGaugeCarrier f) :
    chiralFamilyBlock M f g i j (chiralGaugeRepresentation f h x) =
      chiralGaugeRepresentation g h (chiralFamilyBlock M f g i j x) := by
  have equation := congrArg (fun L : ChiralFamilyCarrier I →ₗ[ℂ] ChiralFamilyCarrier I =>
    chiralFamilyExtract g j (L (chiralFamilyInsert f i x))) (commutes h)
  simpa only [LinearMap.comp_apply,actual_species_insertion_gauge_square,
    actual_species_extraction_gauge_square,chiralFamilyBlock] using equation

variable {I : Type} [Fintype I] [DecidableEq I]

def fiveChiralFamilyMix (F : ChiralSpecies → Matrix I I ℂ) :
    ChiralFamilyCarrier I →ₗ[ℂ] ChiralFamilyCarrier I where
  toFun x f j := ∑ i,F f j i • x f i
  map_add' x y := by ext f j;simp [smul_add,Finset.sum_add_distrib]
  map_smul' c x := by ext f j;simp [Finset.smul_sum,smul_smul,mul_comm]

theorem actual_chiral_family_finite_expansion (x : ChiralFamilyCarrier I) :
    x = ∑ f : ChiralSpecies,∑ i : I,chiralFamilyInsert f i (x f i) := by
  funext f j
  simp only [Finset.sum_apply]
  symm
  rw [Finset.sum_eq_single f]
  · rw [Finset.sum_eq_single j]
    · simp [chiralFamilyInsert,LinearMap.coe_single]
    · intro i _ different
      simp [chiralFamilyInsert,LinearMap.coe_single,Ne.symm different]
    · intro missing
      exact False.elim (missing (Finset.mem_univ j))
  · intro g _ different
    simp [chiralFamilyInsert,LinearMap.coe_single,Ne.symm different]
  · intro missing
    exact False.elim (missing (Finset.mem_univ f))

theorem actual_full_gauge_intertwiner_constructs_five_family_matrices
    (M : ChiralFamilyCarrier I →ₗ[ℂ] ChiralFamilyCarrier I)
    (commutes : ∀ g : SMGroup,
      M.comp (chiralFamilyAction I g) = (chiralFamilyAction I g).comp M) :
    ∃ F : ChiralSpecies → Matrix I I ℂ,M = fiveChiralFamilyMix F := by
  have scalar (f : ChiralSpecies) (i j : I) :
      ∃ c : ℂ,chiralFamilyBlock M f f i j = c • LinearMap.id :=
    actual_single_species_linear_commutant_scalar f _
      (fun g x => actual_full_gauge_intertwiner_each_block M commutes f f i j g x)
  let F : ChiralSpecies → Matrix I I ℂ := fun f j i => Classical.choose (scalar f i j)
  have formed (f : ChiralSpecies) (i j : I) :
      chiralFamilyBlock M f f i j = F f j i • LinearMap.id :=
    Classical.choose_spec (scalar f i j)
  have calculation (x : ChiralFamilyCarrier I) (g : ChiralSpecies) (j : I) :
      M x g j = ∑ f : ChiralSpecies,∑ i : I,chiralFamilyBlock M f g i j (x f i) := by
    conv_lhs => rw [actual_chiral_family_finite_expansion x]
    simp [chiralFamilyBlock,chiralFamilyExtract,map_sum]
  refine ⟨F,?_⟩
  apply LinearMap.ext
  intro x
  funext g j
  rw [calculation]
  change (∑ f : ChiralSpecies,∑ i : I,chiralFamilyBlock M f g i j (x f i)) =
    ∑ i : I,F g j i • x g i
  rw [Finset.sum_eq_single g]
  · apply Finset.sum_congr rfl
    intro i _
    rw [formed]
    rfl
  · intro f _ different
    apply Finset.sum_eq_zero
    intro i _
    rw [actual_full_gauge_intertwiner_has_no_cross_species M commutes f g different]
    rfl
  · intro missing
    exact False.elim (missing (Finset.mem_univ g))

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
