import SSMOperatorChargeDiagonal
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Exact root-of-unity cancellation for every charge in the derived low-
dimension interval. No neutral support decomposition is an assumption. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorCharge

@[simp] theorem phase_coefficient_one (z : unitary ℂ) :
    phaseCoefficient z 1 = (z : ℂ) := by simp [phaseCoefficient]

@[simp] theorem phase_coefficient_two (z : unitary ℂ) :
    phaseCoefficient z 2 = (z : ℂ)^2 := by
  calc
    phaseCoefficient z 2 = phaseCoefficient z 1 * phaseCoefficient z 1 :=
      phase_coefficient_add z 1 1
    _ = (z : ℂ)^2 := by rw [phase_coefficient_one, pow_two]

theorem phase_coefficient_base_pow (z : unitary ℂ) (n : ℕ) (q : ℤ) :
    phaseCoefficient (z^n) q = (phaseCoefficient z q)^n := by
  have h := congrArg (fun a : Unit → ℂˣ => ((a () : ℂˣ) : ℂ))
    ((unitsCharacter (fun _ : Unit => q)).map_pow z n)
  simpa [unitsCharacter, phaseCoefficient] using h

theorem phase_coefficient_cube (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) (q : ℤ) :
    (phaseCoefficient z q)^3 = 1 := by
  have hzu : z^3 = 1 := by
    apply Subtype.ext
    simpa using hz
  rw [← phase_coefficient_base_pow, hzu]
  simp [phaseCoefficient]

theorem cube_root_geometric_sum {a : ℂ} (ha : a^3 = 1) (hne : a ≠ 1) :
    1+a+a^2 = 0 := by
  have h : (1+a+a^2)*(a-1) = 0 := by
    calc
      (1+a+a^2)*(a-1) = a^3-1 := by ring
      _ = 0 := by rw [ha]; ring
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)

theorem cube_root_square_nontrivial {a : ℂ} (ha : a^3 = 1) (hne : a ≠ 1) :
    a^2 ≠ 1 := by
  intro h
  apply hne
  have h3 : a^3 = a := by rw [pow_succ, h, one_mul]
  exact h3.symm.trans ha

theorem small_phase_nontrivial (z : unitary ℂ) (hz : (z : ℂ)^3 = 1)
    (hne : (z : ℂ) ≠ 1) (q : ℤ) (lo : -2 ≤ q) (hi : q ≤ 2) (hq : q ≠ 0) :
    phaseCoefficient z q ≠ 1 := by
  have htwo := cube_root_square_nontrivial hz hne
  have hcases : q = -2 ∨ q = -1 ∨ q = 1 ∨ q = 2 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [show (-2 : ℤ) = -(2 : ℤ) from rfl, phase_coefficient_neg, phase_coefficient_two]
    intro h
    apply htwo
    simpa only [inv_inv, inv_one] using congrArg (fun c : ℂ => c⁻¹) h
  · rw [show (-1 : ℤ) = -(1 : ℤ) from rfl, phase_coefficient_neg, phase_coefficient_one]
    intro h
    apply hne
    simpa only [inv_inv, inv_one] using congrArg (fun c : ℂ => c⁻¹) h
  · simpa only [phase_coefficient_one] using hne
  · simpa only [phase_coefficient_two] using htwo

theorem small_nonzero_phase_average_zero (z : unitary ℂ) (hz : (z : ℂ)^3 = 1)
    (hne : (z : ℂ) ≠ 1) (q : ℤ) (lo : -2 ≤ q) (hi : q ≤ 2) (hq : q ≠ 0) :
    1 + phaseCoefficient z q + (phaseCoefficient z q)^2 = 0 :=
  cube_root_geometric_sum (phase_coefficient_cube z hz q)
    (small_phase_nontrivial z hz hne q lo hi hq)

/-- A concrete dimensionless center generator supplies nonvacuous mathematical
root data. Its choice does not select a field state, physical scale or metric. -/
def canonicalColorValue : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem canonical_color_value_primitive : IsPrimitiveRoot canonicalColorValue 3 := by
  simpa only [canonicalColorValue] using Complex.isPrimitiveRoot_exp 3 (by decide)

def canonicalColorPhase : unitary ℂ :=
  ⟨canonicalColorValue, by
    apply Unitary.mem_iff_self_mul_star.mpr
    change canonicalColorValue * star canonicalColorValue = 1
    rw [Complex.star_def, Complex.mul_conj]
    have hn : Complex.normSq canonicalColorValue = 1 := by
      rw [Complex.normSq_eq_norm_sq, canonical_color_value_primitive.norm'_eq_one (by decide)]
      norm_num
    rw [hn]
    rfl⟩

theorem canonical_color_phase_cube : (canonicalColorPhase : ℂ)^3 = 1 :=
  canonical_color_value_primitive.pow_eq_one

theorem canonical_color_phase_nontrivial : (canonicalColorPhase : ℂ) ≠ 1 :=
  canonical_color_value_primitive.ne_one (by decide)

theorem exists_actual_nontrivial_color_phase :
    ∃ z : unitary ℂ, (z : ℂ)^3 = 1 ∧ (z : ℂ) ≠ 1 :=
  ⟨canonicalColorPhase, canonical_color_phase_cube, canonical_color_phase_nontrivial⟩

end AASCKleinGordon.StructuralSM.OperatorCharge
