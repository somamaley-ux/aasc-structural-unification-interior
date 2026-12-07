import SSMOriginalReceivingNativeWeylComparison

/-! A nontrivial native doubled-comparison branch is constructed by scaling
an actual nonzero original Schwartz mode. No three-point alphabet, minimum
root count or desired non-gradient certificate is input. The value is the
composition phase of the actual original Weyl primitives. This does not
declare the entire original A3/PSM Omega interface to be this Weyl branch. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped SchwartzMap
namespace SSMOriginalReceivingNativeWeylLiveness
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open SSMOriginalReceivingNativeWeylComparison
attribute [local instance] Classical.propDecidable

variable (a : Parameters)

def partner (g : Label) : Label :=
  (Complex.I * ((Real.pi/4 : ℝ) : ℂ) /
    inner ℂ (oneParticleSchwartzToHilbert a g) (oneParticleSchwartzToHilbert a g)) • g

theorem actual_partner_phase_angle (g : Label) (nonzero : g ≠ 0) :
    weylPhase a g (partner a g) = Complex.exp (-((Real.pi/4 : ℝ) : ℂ) * Complex.I) := by
  have imageNonzero : oneParticleSchwartzToHilbert a g ≠ 0 := by
    intro zero
    apply nonzero
    apply oneParticleSchwartz_injective a
    simpa only [map_zero] using zero
  have denominator : inner ℂ (oneParticleSchwartzToHilbert a g)
      (oneParticleSchwartzToHilbert a g) ≠ 0 := inner_self_ne_zero.mpr imageNonzero
  let c : ℂ := inner ℂ (oneParticleSchwartzToHilbert a g) (oneParticleSchwartzToHilbert a g)
  have selfConj : starRingEnd ℂ c = c := inner_self_conj _
  have coefficientConj : starRingEnd ℂ (Complex.I * ((Real.pi/4 : ℝ) : ℂ) / c) =
      -Complex.I * ((Real.pi/4 : ℝ) : ℂ) / c := by
    rw [map_div₀,map_mul,Complex.conj_I,Complex.conj_ofReal,selfConj]
  unfold weylPhase partner
  congr 1
  simp only [map_smul,inner_smul_left,inner_smul_right]
  change (starRingEnd ℂ (Complex.I * ((Real.pi/4 : ℝ) : ℂ) / c) * c -
    (Complex.I * ((Real.pi/4 : ℝ) : ℂ) / c) * c) / 2 = _
  rw [coefficientConj]
  have cnonzero : c ≠ 0 := denominator
  field_simp
  ring

theorem actual_partner_doubled_phase (g : Label) (nonzero : g ≠ 0) :
    weylPhase a g (partner a g) ^ 2 = -Complex.I := by
  rw [actual_partner_phase_angle a g nonzero,pow_two,← Complex.exp_add]
  have angle : -((Real.pi/4 : ℝ) : ℂ) * Complex.I +
      -((Real.pi/4 : ℝ) : ℂ) * Complex.I = -(Real.pi : ℂ)/2 * Complex.I := by
    push_cast
    ring
  rw [angle,Complex.exp_neg_pi_div_two_mul_I]

theorem actual_doubled_comparison_nontrivial (g : Label) (nonzero : g ≠ 0) :
    (edgePhase a 0 g * edgePhase a g (partner a g) * edgePhase a (partner a g) 0)^2 ≠ 1 := by
  intro trivial
  have complex := congrArg (fun phase : unitary ℂ => (phase : ℂ)) trivial
  change (weylPhase a 0 g * weylPhase a g (partner a g) * weylPhase a (partner a g) 0)^2 = 1 at complex
  simp only [weylPhase,map_zero,inner_zero_left,inner_zero_right,sub_zero,
    zero_div,Complex.exp_zero,one_mul,mul_one] at complex
  have squared := actual_partner_doubled_phase a g nonzero
  rw [weylPhase] at squared
  rw [squared] at complex
  have imaginary := congrArg Complex.im complex
  norm_num at imaginary

theorem actual_nontrivial_comparison_exists : ∃ g : Label,
    (edgePhase a 0 g * edgePhase a g (partner a g) * edgePhase a (partner a g) 0)^2 ≠ 1 := by
  exact ⟨SSMOriginalSourceConcretePreparedWitness.mode,
    actual_doubled_comparison_nontrivial a SSMOriginalSourceConcretePreparedWitness.mode
      SSMOriginalSourceConcretePreparedWitness.mode_nonzero⟩

end SSMOriginalReceivingNativeWeylLiveness
