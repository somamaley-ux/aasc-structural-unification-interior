import SSMSpecialUnitaryRestriction

/-! Explicit SU(2)/SU(3) gauge-factor commutants, a prerequisite for the
source-qualified zero-Yukawa maximal flavor theorem. No species splitting,
family block form, physical source admission or maximality is assumed.
The finite matrices below are proved members of the actual retained groups. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open Matrix
open scoped Matrix

@[local simp] theorem fin3_zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
@[local simp] theorem fin3_two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
@[local simp] theorem fin3_one_ne_two : (1 : Fin 3) ≠ 2 := by decide
@[local simp] theorem fin3_two_ne_one : (2 : Fin 3) ≠ 1 := by decide
@[local simp] theorem fin3_mk_two : (⟨2,by decide⟩ : Fin 3) = 2 := rfl

def weakTwist : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i => if i = 0 then Complex.I else -Complex.I)
def weakRotation : Matrix (Fin 2) (Fin 2) ℂ := ![![0,-1],![1,0]]
def colorTwist : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (fun i => if i = 0 then Complex.I else if i = 1 then -Complex.I else 1)
def colorRotation01 : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
  if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then 1 else 0
def colorRotation12 : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
  if i = 1 ∧ j = 2 then -1 else if i = 2 ∧ j = 1 then 1 else if i = 0 ∧ j = 0 then 1 else 0

def weakTwistGroup : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨weakTwist, by
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [weakTwist,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
        Matrix.diagonal,Fin.sum_univ_succ]
  · norm_num [weakTwist,Matrix.det_fin_two]⟩

def weakRotationGroup : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨weakRotation, by
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [weakRotation,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
        Fin.sum_univ_succ]
  · norm_num [weakRotation,Matrix.det_fin_two]⟩

def colorTwistGroup : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨colorTwist, by
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [colorTwist,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
        Matrix.diagonal,Fin.sum_univ_succ]
  · norm_num [colorTwist,Matrix.det_diagonal,Fin.prod_univ_succ]⟩

def colorRotation01Group : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨colorRotation01, by
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [colorRotation01,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
        Fin.sum_univ_succ]
  · norm_num [colorRotation01,Matrix.det_fin_three]⟩

def colorRotation12Group : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨colorRotation12, by
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [colorRotation12,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
        Fin.sum_univ_succ]
  · norm_num [colorRotation12,Matrix.det_fin_three]⟩

theorem commuting_diagonal_has_zero_offdiagonal {D : Type} [Fintype D] [DecidableEq D]
    (d : D → ℂ) (distinct : Function.Injective d) (M : Matrix D D ℂ)
    (commutes : Matrix.diagonal d * M = M * Matrix.diagonal d)
    (i j : D) (different : i ≠ j) : M i j = 0 := by
  have entry : d i * M i j = M i j * d j := by
    simpa only [Matrix.diagonal_mul,Matrix.mul_diagonal] using congrFun (congrFun commutes i) j
  have vanish : (d i - d j) * M i j = 0 := by
    calc
      (d i - d j) * M i j = d i * M i j - M i j * d j := by ring
      _ = 0 := sub_eq_zero.mpr entry
  exact (mul_eq_zero.mp vanish).resolve_left (sub_ne_zero.mpr (fun same => different (distinct same)))

theorem weak_twist_entries_distinct :
    Function.Injective (fun i : Fin 2 => if i = 0 then Complex.I else -Complex.I) := by
  intro i j same
  fin_cases i <;> fin_cases j <;> (first | rfl | norm_num [Complex.ext_iff] at same)

theorem color_twist_entries_distinct :
    Function.Injective (fun i : Fin 3 => if i = 0 then Complex.I else if i = 1 then -Complex.I else 1) := by
  intro i j same
  fin_cases i <;> fin_cases j <;> (first | rfl | norm_num [Complex.ext_iff] at same)

theorem actual_weak_factor_commutant_scalar (M : Matrix (Fin 2) (Fin 2) ℂ)
    (commutes : ∀ U : Matrix.specialUnitaryGroup (Fin 2) ℂ, U.val * M = M * U.val) :
    ∃ c : ℂ, M = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have off (i j : Fin 2) (different : i ≠ j) : M i j = 0 :=
    commuting_diagonal_has_zero_offdiagonal _ weak_twist_entries_distinct M
      (commutes weakTwistGroup) i j different
  have diagonal : M = Matrix.diagonal (fun i => M i i) := by
    ext i j
    by_cases same : i = j
    · subst j; simp
    · simp [Matrix.diagonal,same,off i j same]
  have equal_entries : M 1 1 = M 0 0 := by
    have entry := congrFun (congrFun (commutes weakRotationGroup) 0) 1
    have negative : -M 1 1 = -M 0 0 := by
      simpa [weakRotationGroup,weakRotation,Matrix.mul_apply,Fin.sum_univ_succ] using entry
    exact neg_injective negative
  have all_entries (i : Fin 2) : M i i = M 0 0 := by
    fin_cases i
    · rfl
    · exact equal_entries
  refine ⟨M 0 0,?_⟩
  rw [diagonal]
  ext i j
  by_cases same : i = j
  · subst j; simp [Matrix.diagonal,all_entries]
  · simp [Matrix.diagonal,same]

theorem actual_color_factor_commutant_scalar (M : Matrix (Fin 3) (Fin 3) ℂ)
    (commutes : ∀ U : Matrix.specialUnitaryGroup (Fin 3) ℂ, U.val * M = M * U.val) :
    ∃ c : ℂ, M = c • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have off (i j : Fin 3) (different : i ≠ j) : M i j = 0 :=
    commuting_diagonal_has_zero_offdiagonal _ color_twist_entries_distinct M
      (commutes colorTwistGroup) i j different
  have diagonal : M = Matrix.diagonal (fun i => M i i) := by
    ext i j
    by_cases same : i = j
    · subst j; simp
    · simp [Matrix.diagonal,same,off i j same]
  have first : M 1 1 = M 0 0 := by
    have entry := congrFun (congrFun (commutes colorRotation01Group) 0) 1
    have negative : -M 1 1 = -M 0 0 := by
      simpa [colorRotation01Group,colorRotation01,Matrix.mul_apply,Fin.sum_univ_succ] using entry
    exact neg_injective negative
  have second : M 2 2 = M 1 1 := by
    have entry := congrFun (congrFun (commutes colorRotation12Group) 1) 2
    have negative : -M 2 2 = -M 1 1 := by
      simpa [colorRotation12Group,colorRotation12,Matrix.mul_apply,Fin.sum_univ_succ] using entry
    exact neg_injective negative
  have all_entries (i : Fin 3) : M i i = M 0 0 := by
    fin_cases i
    · rfl
    · exact first
    · exact second.trans first
  refine ⟨M 0 0,?_⟩
  rw [diagonal]
  ext i j
  by_cases same : i = j
  · subst j; simp [Matrix.diagonal,all_entries]
  · simp [Matrix.diagonal,same]

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
