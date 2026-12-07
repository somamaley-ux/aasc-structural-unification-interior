import SSMSpecialUnitaryRestriction
import Mathlib.Analysis.Complex.RealDeriv

/-! Actual smooth group curves, with computed infinitesimal matrices.
These curves are new disjoint successors to the frozen commutant packet.
No derivative of a representation, current or original licensing conclusion
is received as an input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
open Matrix

def phaseValue (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem phase_value_unitary (t : ℝ) : phaseValue t ∈ unitary ℂ := by
  apply Unitary.mem_iff.mpr
  constructor
  · change starRingEnd ℂ (Complex.exp ((t : ℂ) * Complex.I)) *
      Complex.exp ((t : ℂ) * Complex.I) = 1
    rw [← Complex.exp_conj,← Complex.exp_add]
    simp
  · change Complex.exp ((t : ℂ) * Complex.I) *
      starRingEnd ℂ (Complex.exp ((t : ℂ) * Complex.I)) = 1
    rw [← Complex.exp_conj,← Complex.exp_add]
    simp

def phase (t : ℝ) : unitary ℂ := ⟨phaseValue t,phase_value_unitary t⟩

@[simp] theorem phase_zero : phaseValue 0 = 1 := by simp [phaseValue]

theorem phase_add (s t : ℝ) : phaseValue (s+t) = phaseValue s * phaseValue t := by
  simp [phaseValue,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_neg (t : ℝ) : phaseValue (-t) = (phaseValue t)⁻¹ := by
  simp [phaseValue,Complex.exp_neg]

theorem phase_mul_neg (t : ℝ) : phaseValue t * phaseValue (-t) = 1 := by
  rw [← phase_add]
  simp

theorem actual_phase_derivative (t : ℝ) :
    HasDerivAt phaseValue (Complex.I * phaseValue t) t := by
  convert (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).cexp using 1
  simp [phaseValue,mul_comm]

theorem actual_weighted_phase_derivative (w : ℝ) :
    HasDerivAt (fun t : ℝ => phaseValue (t*w)) ((w : ℂ)*Complex.I) 0 := by
  convert ((((hasDerivAt_id (0:ℝ)).ofReal_comp).mul_const (w:ℂ)).mul_const Complex.I).cexp using 1
  · funext t
    simp [phaseValue,Complex.ofReal_mul,mul_assoc]
  · simp

theorem actual_integer_character_derivative (q : ℤ) :
    HasDerivAt (fun t : ℝ => (phase t : ℂ)^q) ((q : ℂ)*Complex.I) 0 := by
  have expression (t : ℝ) : (phase t : ℂ)^q =
      Complex.exp ((q : ℂ) * ((t : ℂ)*Complex.I)) :=
    (Complex.exp_int_mul _ q).symm
  simp_rw [expression]
  convert ((((hasDerivAt_id (0:ℝ)).ofReal_comp).mul_const Complex.I).const_mul
    (q : ℂ)).cexp using 1
  simp

theorem actual_phase_smooth : ContDiff ℝ ⊤ phaseValue := by
  have h : ContDiff ℝ ⊤ (fun t : ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
  exact (h.mul (contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ => Complex.I))).cexp

variable {D : Type} [Fintype D] [DecidableEq D]

def diagonalTorusMatrix (weights : D → ℝ) (t : ℝ) : Matrix D D ℂ :=
  Matrix.diagonal (fun i => phaseValue (t*weights i))

theorem actual_diagonal_torus_unitary (weights : D → ℝ) (t : ℝ) :
    diagonalTorusMatrix weights t ∈ Matrix.unitaryGroup D ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose]
  ext i j
  by_cases same : i = j
  · subst j
    simpa [diagonalTorusMatrix,Matrix.conjTranspose_apply,Matrix.mul_apply,
      Matrix.diagonal,Matrix.one_apply] using (Unitary.mem_iff.mp
        (phase_value_unitary (t*weights i))).2
  · simp [diagonalTorusMatrix,Matrix.conjTranspose_apply,Matrix.mul_apply,
      Matrix.diagonal,same,Ne.symm same]

def weakWeights (i : Fin 2) : ℝ := if i = 0 then 1 else -1
def colorWeights (i : Fin 3) : ℝ := if i = 0 then 1 else if i = 1 then -1 else 0

def weakTorus (t : ℝ) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨diagonalTorusMatrix weakWeights t,actual_diagonal_torus_unitary _ _,by
    simp [diagonalTorusMatrix,weakWeights,Matrix.det_diagonal,Fin.prod_univ_succ,
      ← phase_add]⟩

def colorTorus (t : ℝ) : Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  ⟨diagonalTorusMatrix colorWeights t,actual_diagonal_torus_unitary _ _,by
    have two_ne_one : (2 : Fin 3) ≠ 1 := by decide
    norm_num [diagonalTorusMatrix,colorWeights,two_ne_one,Matrix.det_diagonal,Fin.prod_univ_succ,
      ← phase_add]⟩

omit [Fintype D] in
theorem actual_diagonal_torus_entry_derivative (weights : D → ℝ) (i j : D) :
    HasDerivAt (fun t : ℝ => diagonalTorusMatrix weights t i j)
      (if i = j then (weights i : ℂ)*Complex.I else 0) 0 := by
  by_cases same : i = j
  · subst j
    simpa [diagonalTorusMatrix,Matrix.diagonal] using actual_weighted_phase_derivative (weights i)
  · simpa [diagonalTorusMatrix,Matrix.diagonal,same] using hasDerivAt_const (0:ℝ) (0:ℂ)

theorem actual_weak_torus_entry_derivative (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (weakTorus t).val i j)
      (if i = j then (weakWeights i : ℂ)*Complex.I else 0) 0 :=
  actual_diagonal_torus_entry_derivative weakWeights i j

theorem actual_color_torus_entry_derivative (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => (colorTorus t).val i j)
      (if i = j then (colorWeights i : ℂ)*Complex.I else 0) 0 :=
  actual_diagonal_torus_entry_derivative colorWeights i j

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
