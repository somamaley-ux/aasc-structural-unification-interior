import SSMRetainedGaugeFactorCommutant
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Family multiplicity blocks are derived from actual amplified SU action.
The input is an arbitrary full matrix commuting with the actual gauge
operators. Its scalar gauge-factor form is a conclusion. This is not yet
the five-species splitting or a physical source-admission theorem. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open Matrix
open scoped Kronecker

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

def gaugeAmplification (U : Matrix D D ℂ) : Matrix (D × I) (D × I) ℂ :=
  U ⊗ₖ (1 : Matrix I I ℂ)

def gaugeBlock (M : Matrix (D × I) (D × I) ℂ) (p q : I) : Matrix D D ℂ :=
  fun i j => M (i,p) (j,q)

omit [DecidableEq D] in
theorem actual_amplified_left_entry (U : Matrix D D ℂ)
    (M : Matrix (D × I) (D × I) ℂ) (i j : D) (p q : I) :
    (gaugeAmplification (I:=I) U * M) (i,p) (j,q) = (U * gaugeBlock M p q) i j := by
  simp [gaugeAmplification,gaugeBlock,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply,mul_ite,ite_mul]

omit [DecidableEq D] in
theorem actual_amplified_right_entry (U : Matrix D D ℂ)
    (M : Matrix (D × I) (D × I) ℂ) (i j : D) (p q : I) :
    (M * gaugeAmplification (I:=I) U) (i,p) (j,q) = (gaugeBlock M p q * U) i j := by
  simp [gaugeAmplification,gaugeBlock,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply,mul_ite]

omit [DecidableEq D] in
theorem actual_amplified_commutation_restricts_to_blocks (U : Matrix D D ℂ)
    (M : Matrix (D × I) (D × I) ℂ)
    (commutes : gaugeAmplification (I:=I) U * M = M * gaugeAmplification (I:=I) U) (p q : I) :
    U * gaugeBlock M p q = gaugeBlock M p q * U := by
  ext i j
  rw [← actual_amplified_left_entry,← actual_amplified_right_entry]
  exact congrFun (congrFun commutes (i,p)) (j,q)

omit [Fintype D] [Fintype I] [DecidableEq I] in
theorem scalar_blocks_construct_multiplicity_matrix (i0 : D)
    (M : Matrix (D × I) (D × I) ℂ)
    (blocks : ∀ p q : I, ∃ c : ℂ, gaugeBlock M p q = c • (1 : Matrix D D ℂ)) :
    ∃ F : Matrix I I ℂ, M = (1 : Matrix D D ℂ) ⊗ₖ F := by
  refine ⟨fun p q => M (i0,p) (i0,q),?_⟩
  ext ⟨i,p⟩ ⟨j,q⟩
  obtain ⟨c,hc⟩ := blocks p q
  have value : M (i0,p) (i0,q) = c := by
    simpa [gaugeBlock] using congrFun (congrFun hc i0) i0
  have entry := congrFun (congrFun hc i) j
  simpa [gaugeBlock,Matrix.kronecker_apply,Matrix.one_apply,value,mul_comm] using entry

theorem actual_weak_amplified_commutant (M : Matrix (Fin 2 × I) (Fin 2 × I) ℂ)
    (commutes : ∀ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      gaugeAmplification (I:=I) U.val * M = M * gaugeAmplification (I:=I) U.val) :
    ∃ F : Matrix I I ℂ, M = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ F := by
  apply scalar_blocks_construct_multiplicity_matrix (0 : Fin 2) M
  intro p q
  apply actual_weak_factor_commutant_scalar
  intro U
  exact actual_amplified_commutation_restricts_to_blocks U.val M (commutes U) p q

theorem actual_color_amplified_commutant (M : Matrix (Fin 3 × I) (Fin 3 × I) ℂ)
    (commutes : ∀ U : Matrix.specialUnitaryGroup (Fin 3) ℂ,
      gaugeAmplification (I:=I) U.val * M = M * gaugeAmplification (I:=I) U.val) :
    ∃ F : Matrix I I ℂ, M = (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ F := by
  apply scalar_blocks_construct_multiplicity_matrix (0 : Fin 3) M
  intro p q
  apply actual_color_factor_commutant_scalar
  intro U
  exact actual_amplified_commutation_restricts_to_blocks U.val M (commutes U) p q

omit [Fintype D] [Fintype I] [DecidableEq I] in
theorem multiplicity_matrix_unique (i0 : D) (F G : Matrix I I ℂ)
    (same : (1 : Matrix D D ℂ) ⊗ₖ F = (1 : Matrix D D ℂ) ⊗ₖ G) : F = G := by
  ext p q
  simpa using congrFun (congrFun same (i0,p)) (i0,q)

theorem actual_multiplicity_matrix_commutes (U : Matrix D D ℂ) (F : Matrix I I ℂ) :
    gaugeAmplification (I:=I) U * ((1 : Matrix D D ℂ) ⊗ₖ F) =
      ((1 : Matrix D D ℂ) ⊗ₖ F) * gaugeAmplification (I:=I) U := by
  unfold gaugeAmplification
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp

theorem actual_unitary_multiplicity_recovered (i0 : D) (F : Matrix I I ℂ)
    (unitary : ((1 : Matrix D D ℂ) ⊗ₖ F) ∈ Matrix.unitaryGroup (D × I) ℂ) :
    F ∈ Matrix.unitaryGroup I ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  have product := Matrix.mem_unitaryGroup_iff.mp unitary
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul] at product
  simp only [Matrix.conjTranspose_one,Matrix.one_mul] at product
  ext p q
  simpa [Matrix.star_eq_conjTranspose,Matrix.one_apply] using congrFun (congrFun product (i0,p)) (i0,q)

theorem actual_unitary_multiplicity_constructed (F : Matrix I I ℂ)
    (unitary : F ∈ Matrix.unitaryGroup I ℂ) :
    ((1 : Matrix D D ℂ) ⊗ₖ F) ∈ Matrix.unitaryGroup (D × I) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]
  simpa only [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.star_eq_conjTranspose,
    Matrix.one_kronecker_one] using congrArg
      (fun A => (1 : Matrix D D ℂ) ⊗ₖ A) (Matrix.mem_unitaryGroup_iff.mp unitary)

theorem actual_weak_unitary_commutant_iff
    (M : Matrix.unitaryGroup (Fin 2 × I) ℂ) :
    (∀ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      gaugeAmplification (I:=I) U.val * M.val = M.val * gaugeAmplification (I:=I) U.val) ↔
    ∃ F : Matrix.unitaryGroup I ℂ, M.val = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ F.val := by
  constructor
  · intro commutes
    obtain ⟨F,formed⟩ := actual_weak_amplified_commutant M.val commutes
    refine ⟨⟨F,actual_unitary_multiplicity_recovered (0 : Fin 2) F ?_⟩,formed⟩
    rw [← formed]
    exact M.prop
  · rintro ⟨F,formed⟩ U
    rw [formed]
    exact actual_multiplicity_matrix_commutes U.val F.val

theorem actual_color_unitary_commutant_iff
    (M : Matrix.unitaryGroup (Fin 3 × I) ℂ) :
    (∀ U : Matrix.specialUnitaryGroup (Fin 3) ℂ,
      gaugeAmplification (I:=I) U.val * M.val = M.val * gaugeAmplification (I:=I) U.val) ↔
    ∃ F : Matrix.unitaryGroup I ℂ, M.val = (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ F.val := by
  constructor
  · intro commutes
    obtain ⟨F,formed⟩ := actual_color_amplified_commutant M.val commutes
    refine ⟨⟨F,actual_unitary_multiplicity_recovered (0 : Fin 3) F ?_⟩,formed⟩
    rw [← formed]
    exact M.prop
  · rintro ⟨F,formed⟩ U
    rw [formed]
    exact actual_multiplicity_matrix_commutes U.val F.val

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
