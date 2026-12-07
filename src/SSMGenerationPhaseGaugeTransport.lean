import SSMGenerationIntrinsicRoots

/-! Actual diagonal unitary reception of vertex rephasing. These are quark-side
whole-response coordinate changes, not physical permutation stabilizers and not
a quark/lepton identification. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

structure VertexPhases (I : Type*) where
  value : I → ℂ
  unit_norm : ∀ i, ‖value i‖ = 1

theorem complex_mul_star_eq_one {w : ℂ} (h : ‖w‖ = 1) : w * star w = 1 := by
  simpa [Complex.star_def, Complex.normSq_eq_norm_sq, h] using Complex.mul_conj w

theorem complex_mul_conj_eq_one {w : ℂ} (h : ‖w‖ = 1) :
    w * (starRingEnd ℂ) w = 1 := by
  simpa [Complex.normSq_eq_norm_sq, h] using Complex.mul_conj w

def rephase (z : EdgePhases I) (u : VertexPhases I) : EdgePhases I where
  value i j := u.value i * z.value i j * star (u.value j)
  unit_norm i j := by simp [norm_mul, z.unit_norm, u.unit_norm]
  reversal i j := by
    rw [z.reversal i j]
    simp only [StarMul.star_mul, star_star]
    ring

def vertexUnitaryMatrix (u : VertexPhases I) : Matrix I I ℂ := Matrix.diagonal u.value

theorem vertexUnitaryMatrix_unitary (u : VertexPhases I) :
    vertexUnitaryMatrix u ∈ Matrix.unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change Matrix.diagonal u.value * (Matrix.diagonal u.value)ᴴ = 1
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp [complex_mul_conj_eq_one (u.unit_norm i)]
  · simp [Matrix.diagonal, h]

theorem phaseResponse_rephase (z : EdgePhases I) (u : VertexPhases I) (d : I → ℝ) :
    phaseResponse (rephase z u) d =
      vertexUnitaryMatrix u * phaseResponse z d * star (vertexUnitaryMatrix u) := by
  change phaseResponse (rephase z u) d =
      Matrix.diagonal u.value * phaseResponse z d * (Matrix.diagonal u.value)ᴴ
  rw [Matrix.diagonal_conjTranspose]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]
  by_cases h : i = j
  · subst j
    simp only [phaseResponse_diag]
    calc
      _ = (d i : ℂ) * (u.value i * star (u.value i)) := by
        rw [complex_mul_star_eq_one (u.unit_norm i), mul_one]
      _ = _ := by ring
  · simp [phaseResponse, rephase, h, mul_assoc]

theorem rephase_triangle_invariant (z : EdgePhases I) (u : VertexPhases I) (i j k : I) :
    (rephase z u).value i j * (rephase z u).value j k * (rephase z u).value k i =
      z.value i j * z.value j k * z.value k i := by
  change (u.value i * z.value i j * star (u.value j)) *
      (u.value j * z.value j k * star (u.value k)) *
      (u.value k * z.value k i * star (u.value i)) = _
  calc
    _ = (u.value i * star (u.value i)) * (u.value j * star (u.value j)) *
        (u.value k * star (u.value k)) * (z.value i j * z.value j k * z.value k i) := by ring
    _ = _ := by simp [complex_mul_conj_eq_one (u.unit_norm i),
      complex_mul_conj_eq_one (u.unit_norm j), complex_mul_conj_eq_one (u.unit_norm k)]

theorem rephase_actual_triangle_readout (z : EdgePhases I) (u : VertexPhases I)
    {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    (lineProjector i * uniformChargedResponse (rephase z u) * lineProjector j *
      uniformChargedResponse (rephase z u) * lineProjector k *
      uniformChargedResponse (rephase z u)).trace =
    (lineProjector i * uniformChargedResponse z * lineProjector j *
      uniformChargedResponse z * lineProjector k * uniformChargedResponse z).trace := by
  rw [uniform_triangle_readout _ hij hjk hki, uniform_triangle_readout _ hij hjk hki,
    rephase_triangle_invariant]

end AASCKleinGordon.StructuralSM.GenerationPacket
