import SSMPhysicalConnectionJetEquivalence

/-! Actual affine connection-jet comparisons have an explicitly transported
dual linear probe and threshold. These are scalar equations for the declared
comparison family, not an assertion of complete original PSM probe coverage.
A bare linear charge probe generally has the displayed nonzero offset. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalConnection

variable {D R : Type*} [Ring R] [Algebra ℂ R]

def frameResponseAffine (G : FrameJet D R) (x : ConnectionResponse D R) :
    ConnectionResponse D R := frameResponseLinear G x + frameResponseTranslation G

def frameProbe (G : FrameJet D R) (probe : ConnectionResponse D R →ₗ[ℂ] ℂ) :
    ConnectionResponse D R →ₗ[ℂ] ℂ := probe.comp (frameResponseLinearInverse G)

def frameProbeThreshold (G : FrameJet D R)
    (probe : ConnectionResponse D R →ₗ[ℂ] ℂ) (threshold : ℝ) : ℝ :=
  threshold + (frameProbe G probe (frameResponseTranslation G)).re

theorem actual_affine_complex_probe_offset (G : FrameJet D R)
    (probe : ConnectionResponse D R →ₗ[ℂ] ℂ) (x : ConnectionResponse D R) :
    frameProbe G probe (frameResponseAffine G x) =
      probe x + frameProbe G probe (frameResponseTranslation G) := by
  simp only [frameResponseAffine, map_add, frameProbe, LinearMap.comp_apply,
    actual_jet_linear_inverse_left]

theorem actual_affine_comparison_operand (G : FrameJet D R)
    (probe : ConnectionResponse D R →ₗ[ℂ] ℂ) (threshold : ℝ)
    (x : ConnectionResponse D R) :
    (frameProbe G probe (frameResponseAffine G x)).re -
      frameProbeThreshold G probe threshold = (probe x).re - threshold := by
  rw [actual_affine_complex_probe_offset]
  simp only [Complex.add_re, frameProbeThreshold]
  ring

theorem actual_affine_comparison_admission (G : FrameJet D R)
    (probe : ConnectionResponse D R →ₗ[ℂ] ℂ) (threshold : ℝ)
    (x : ConnectionResponse D R) :
    frameProbeThreshold G probe threshold ≤ (frameProbe G probe (frameResponseAffine G x)).re ↔
      threshold ≤ (probe x).re := by
  rw [actual_affine_complex_probe_offset]
  simp only [Complex.add_re, frameProbeThreshold, add_le_add_iff_right]

end AASCKleinGordon.StructuralSM.PhysicalConnection
