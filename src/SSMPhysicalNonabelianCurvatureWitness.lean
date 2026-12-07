import SSMPhysicalConnectionJetAlgebra
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Complex.Basic

/-! Actual traceless skew-Hermitian constant potentials with NONZERO
commutator curvature. This is a finite local classical field witness, not an
original PSM loop-probe or ancestor-admission theorem. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalConnection

def weakX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
def weakY : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
def colorX : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; -1, 0, 0; 0, 0, 0]
def colorY : Matrix (Fin 3) (Fin 3) ℂ :=
  !![Complex.I, 0, 0; 0, -Complex.I, 0; 0, 0, 0]

theorem weak_x_skew : star weakX = -weakX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weakX]

theorem weak_y_skew : star weakY = -weakY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weakY]

theorem color_x_skew : star colorX = -colorX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [colorX]

theorem color_y_skew : star colorY = -colorY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [colorY]

theorem weak_x_traceless : Matrix.trace weakX = 0 := by
  simp [Matrix.trace, weakX, Fin.sum_univ_two]
theorem weak_y_traceless : Matrix.trace weakY = 0 := by
  simp [Matrix.trace, weakY, Fin.sum_univ_two]
theorem color_x_traceless : Matrix.trace colorX = 0 := by
  simp [Matrix.trace, colorX, Fin.sum_univ_succ]
theorem color_y_traceless : Matrix.trace colorY = 0 := by
  simp [Matrix.trace, colorY, Fin.sum_univ_succ]

def constantNonabelianJet {R : Type*} [Ring R] (X Y : R) :
    ConnectionJet (Fin 4) R where
  value i := if i = 0 then X else if i = 1 then Y else 0
  derivative _ _ := 0

theorem constant_nonabelian_curvature {R : Type*} [Ring R] (X Y : R) :
    curvature (constantNonabelianJet X Y) 0 1 = X * Y - Y * X := by
  simp [curvature, constantNonabelianJet]

theorem weak_curvature_actual_entry :
    (curvature (constantNonabelianJet weakX weakY) 0 1) 0 1 = -2 * Complex.I := by
  rw [constant_nonabelian_curvature]
  norm_num [weakX, weakY, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem color_curvature_actual_entry :
    (curvature (constantNonabelianJet colorX colorY) 0 1) 0 1 = -2 * Complex.I := by
  rw [constant_nonabelian_curvature]
  norm_num [colorX, colorY, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem weak_nonzero_curvature :
    curvature (constantNonabelianJet weakX weakY) 0 1 ≠ 0 := by
  intro h
  have entry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  change (curvature (constantNonabelianJet weakX weakY) 0 1) 0 1 = 0 at entry
  rw [weak_curvature_actual_entry] at entry
  norm_num at entry

theorem color_nonzero_curvature :
    curvature (constantNonabelianJet colorX colorY) 0 1 ≠ 0 := by
  intro h
  have entry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1) h
  change (curvature (constantNonabelianJet colorX colorY) 0 1) 0 1 = 0 at entry
  rw [color_curvature_actual_entry] at entry
  norm_num at entry

end AASCKleinGordon.StructuralSM.PhysicalConnection
