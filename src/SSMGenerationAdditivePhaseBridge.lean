import SSMGenerationPhaseQuotient
import SSMReversalSupport

/-! Direct bridge to the accepted additive comparison algebra. The coefficient
group is Additive(unitary ℂ); no logarithm, lift or preferred phase branch is used. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open ComparisonCochain
open scoped ComplexOrder MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev PhaseAdditive := Additive (unitary ℂ)

theorem unitary_complex_norm (u : unitary ℂ) : ‖(u : ℂ)‖ = 1 := by
  have h := congrArg norm (Unitary.coe_mul_star_self u)
  simp only [Unitary.coe_star, norm_mul, norm_star, norm_one] at h
  have hn := norm_nonneg (u : ℂ)
  nlinarith

def cochainPhases (a : ComparisonCochain I PhaseAdditive) : EdgePhases I where
  value i j := ((Additive.toMul (a.value i j) : unitary ℂ) : ℂ)
  unit_norm i j := unitary_complex_norm _
  reversal i j := by
    have h := a.reverse j i
    have hh := congrArg (fun x : PhaseAdditive => ((Additive.toMul x : unitary ℂ) : ℂ)) h
    exact hh

@[simp] theorem cochainPhases_diagonal (a : ComparisonCochain I PhaseAdditive) (i : I) :
    (cochainPhases a).value i i = 1 := by
  change ((Additive.toMul (a.value i i) : unitary ℂ) : ℂ) = 1
  rw [a.diagonal]
  rfl

theorem additive_ext_iff (x y : PhaseAdditive) :
    x = y ↔ ((Additive.toMul x : unitary ℂ) : ℂ) = ((Additive.toMul y : unitary ℂ) : ℂ) := by
  constructor
  · exact congrArg (fun x : PhaseAdditive => ((Additive.toMul x : unitary ℂ) : ℂ))
  · intro h
    change (Additive.toMul x : unitary ℂ) = Additive.toMul y
    exact Subtype.ext h

theorem additive_zero_iff (x : PhaseAdditive) :
    x = 0 ↔ ((Additive.toMul x : unitary ℂ) : ℂ) = 1 := additive_ext_iff x 0

@[simp] theorem cochain_triangle_complex (a : ComparisonCochain I PhaseAdditive) (i j k : I) :
    ((Additive.toMul (a.triangle i j k) : unitary ℂ) : ℂ) = trianglePhase (cochainPhases a) i j k := rfl

theorem doubled_triangle_complex (a : ComparisonCochain I PhaseAdditive) (i j k : I) :
    ((Additive.toMul (a.doubled.triangle i j k) : unitary ℂ) : ℂ) = trianglePhase (cochainPhases a) i j k ^ 2 := by
  rw [a.doubled_triangle]
  change ((Additive.toMul (a.triangle i j k) : unitary ℂ) : ℂ) *
      ((Additive.toMul (a.triangle i j k) : unitary ℂ) : ℂ) = _
  rw [cochain_triangle_complex]
  ring

theorem unit_phase_square_eq_one_iff_im_zero {w : ℂ} (hw : ‖w‖ = 1) :
    w ^ 2 = 1 ↔ w.im = 0 := by
  have hn : w ≠ 0 := by intro h; simp [h] at hw
  constructor
  · intro hs
    have he : w = star w := mul_left_cancel₀ hn (by
      calc w * w = 1 := by simpa [pow_two] using hs
           _ = w * star w := (complex_mul_star_eq_one hw).symm)
    have hh := congrArg Complex.im he
    simp only [Complex.star_def, Complex.conj_im] at hh
    linarith
  · intro hi
    have he : star w = w := by apply Complex.ext <;> simp [Complex.star_def, hi]
    simpa only [he, pow_two] using complex_mul_star_eq_one hw

theorem trianglePhase_unit_norm (z : EdgePhases I) (i j k : I) :
    ‖trianglePhase z i j k‖ = 1 := by simp [trianglePhase, norm_mul, z.unit_norm]

theorem doubled_triangle_live_iff_im (a : ComparisonCochain I PhaseAdditive) (i j k : I) :
    a.doubled.triangle i j k ≠ 0 ↔ (trianglePhase (cochainPhases a) i j k).im ≠ 0 := by
  rw [ne_eq, additive_zero_iff, doubled_triangle_complex,
    unit_phase_square_eq_one_iff_im_zero (trianglePhase_unit_norm (cochainPhases a) i j k)]

theorem reversal_triangle_live_iff_im (a : ComparisonCochain I PhaseAdditive) (i j k : I) :
    a.triangle i j k ≠ -a.triangle i j k ↔ (trianglePhase (cochainPhases a) i j k).im ≠ 0 := by
  rw [a.triangle_reversal_iff_double_nonzero, doubled_triangle_live_iff_im]

theorem doubled_not_gradient_iff_nonreal_triangle (a : ComparisonCochain I PhaseAdditive) :
    ¬a.doubled.IsGradient ↔ ∃ i j k, (trianglePhase (cochainPhases a) i j k).im ≠ 0 := by
  rw [a.doubled.isGradient_iff_triangles_zero]
  push_neg
  simp only [doubled_triangle_live_iff_im]

theorem doubled_class_nonzero_iff_nonreal_triangle (a : ComparisonCochain I PhaseAdditive) :
    classOf a.doubled ≠ classOf (gradient (fun _ : I => (0 : PhaseAdditive))) ↔
      ∃ i j k, (trianglePhase (cochainPhases a) i j k).im ≠ 0 := by
  rw [ne_eq, class_eq_zero_iff_gradient]
  exact doubled_not_gradient_iff_nonreal_triangle a

theorem accepted_live_iff_actual_triangle_readout (a : ComparisonCochain I PhaseAdditive) :
    ¬a.doubled.IsGradient ↔ ∃ i j k : I, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
      (lineProjector i * uniformChargedResponse (cochainPhases a) * lineProjector j *
        uniformChargedResponse (cochainPhases a) * lineProjector k *
        uniformChargedResponse (cochainPhases a)).trace.im ≠ 0 := by
  rw [doubled_not_gradient_iff_nonreal_triangle]
  constructor
  · rintro ⟨i, j, k, h⟩
    have hd := a.doubled.live_triangle_distinct i j k ((doubled_triangle_live_iff_im a i j k).mpr h)
    refine ⟨i, j, k, hd.1, hd.2.1, hd.2.2, ?_⟩
    rw [uniform_triangle_readout _ hd.1 hd.2.1 hd.2.2]
    exact h
  · rintro ⟨i, j, k, hij, hjk, hki, h⟩
    rw [uniform_triangle_readout _ hij hjk hki] at h
    exact ⟨i, j, k, h⟩

theorem accepted_gauge_iff_phase_gauge [Nonempty I]
    (a b : ComparisonCochain I PhaseAdditive) :
    a.GaugeEquivalent b ↔ VertexGaugeEquivalent (cochainPhases a) (cochainPhases b) := by
  rw [a.gaugeEquivalent_iff_triangles_equal, vertexGauge_iff_triangles]
  simp only [additive_ext_iff, cochain_triangle_complex]

end AASCKleinGordon.StructuralSM.GenerationPacket
