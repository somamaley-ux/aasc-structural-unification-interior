import SSMOriginalReceivingRawResponseGrammar
import KGWeylRelations

/-! Actual native Weyl primitive composition supplies comparison labels and
phases BEFORE any finite root selection or SM field inventory. The displacements
are the accepted constructed bounded unitaries on the original Fock carrier.
Their literal linear maps instantiate the neutral source grammar. The phase is
read from their proved operator multiplication, with full raw base/cargo kept.
This branch does not identify those comparisons with the entire original
A3/PSM Omega/probe interface or derive A5 cubic/assembly readiness. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped SchwartzMap
namespace SSMOriginalReceivingNativeWeylComparison
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open SSMOriginalReceivingRawResponseGrammar
attribute [local instance] Classical.propDecidable

variable (a : Parameters)

abbrev Label := 𝓢(Momentum,ℂ)

theorem actual_phase_diagonal (g : Label) : weylPhase a g g = 1 := by
  simp [weylPhase]

theorem actual_phase_reversal (g h : Label) : weylPhase a h g = star (weylPhase a g h) := by
  simp only [weylPhase,Complex.star_def,← Complex.exp_conj,map_div₀,map_sub,
    inner_conj_symm,map_ofNat]

theorem actual_phase_unitary (g h : Label) : weylPhase a g h ∈ unitary ℂ := by
  have product : weylPhase a g h * star (weylPhase a g h) = 1 := by
    rw [← actual_phase_reversal,weylPhase,weylPhase,← Complex.exp_add]
    have zero :
        (inner ℂ (oneParticleSchwartzToHilbert a h) (oneParticleSchwartzToHilbert a g) -
          inner ℂ (oneParticleSchwartzToHilbert a g) (oneParticleSchwartzToHilbert a h))/2 +
        (inner ℂ (oneParticleSchwartzToHilbert a g) (oneParticleSchwartzToHilbert a h) -
          inner ℂ (oneParticleSchwartzToHilbert a h) (oneParticleSchwartzToHilbert a g))/2 = 0 := by ring
    rw [zero,Complex.exp_zero]
  exact ⟨by simpa only [mul_comm] using product,product⟩

def edgePhase (g h : Label) : unitary ℂ := ⟨weylPhase a g h,actual_phase_unitary a g h⟩

theorem actual_edge_diagonal (g : Label) : edgePhase a g g = 1 := by
  apply Subtype.ext
  exact actual_phase_diagonal a g

theorem actual_edge_reversal (g h : Label) : edgePhase a h g = (edgePhase a g h)⁻¹ := by
  apply Subtype.ext
  exact actual_phase_reversal a g h

variable (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)

def displacement (g : Label) : ResponseOperation Ω n (FockHilbert a) :=
  .linear (weylOperator a g).toLinearMap

theorem actual_displacement_is_total (g : Label)
    (x : RawSource a s Ω n (FockHilbert a) M) :
    execute a s Ω n (FockHilbert a) M (displacement a Ω n g) x =
      some {x with response := weylOperator a g x.response} := rfl

theorem actual_primitive_comparison_square (g h : Label)
    (x : RawSource a s Ω n (FockHilbert a) M) :
    run a s Ω n (FockHilbert a) M [displacement a Ω n h,displacement a Ω n g] x =
      some {x with response := (edgePhase a g h : ℂ) • weylOperator a (g+h) x.response} := by
  have product := congrArg (fun T : FockHilbert a →L[ℂ] FockHilbert a => T x.response)
    (weylOperator_mul a g h)
  change weylOperator a g (weylOperator a h x.response) =
    weylPhase a g h • weylOperator a (g+h) x.response at product
  simp only [run,displacement,execute,Option.bind_some,ContinuousLinearMap.coe_coe]
  rw [product]
  rfl

theorem actual_phase_is_original_response_readback (g h : Label)
    (form : FockHilbert a →ₗ[ℂ] ℂ) (response : FockHilbert a) :
    form (weylOperator a g (weylOperator a h response)) =
      (edgePhase a g h : ℂ) * form (weylOperator a (g+h) response) := by
  have product := congrArg (fun T : FockHilbert a →L[ℂ] FockHilbert a => T response)
    (weylOperator_mul a g h)
  change weylOperator a g (weylOperator a h response) =
    weylPhase a g h • weylOperator a (g+h) response at product
  rw [product,map_smul]
  rfl

theorem actual_comparison_keeps_entire_original_base (g h : Label)
    (x : RawSource a s Ω n (FockHilbert a) M) :
    (run a s Ω n (FockHilbert a) M [displacement a Ω n h,displacement a Ω n g] x).map
      (fun y => (y.base,y.retained)) = some (x.base,x.retained) := by
  rw [actual_primitive_comparison_square]
  rfl

def phaseReadback (g h : Label) (response : FockHilbert a) : ℂ :=
  inner ℂ (weylOperator a (g+h) response)
      (weylOperator a g (weylOperator a h response)) /
    inner ℂ (weylOperator a (g+h) response) (weylOperator a (g+h) response)

theorem actual_phase_extracted_from_two_fixed_original_paths (g h : Label)
    (response : FockHilbert a) (nonzero : response ≠ 0) :
    phaseReadback a g h response = (edgePhase a g h : ℂ) := by
  have imageNonzero : weylOperator a (g+h) response ≠ 0 := by
    intro zero
    have preserved := weylOperator_norm a (g+h) response
    rw [zero,norm_zero] at preserved
    exact nonzero (norm_eq_zero.mp preserved.symm)
  have denominator : inner ℂ (weylOperator a (g+h) response)
      (weylOperator a (g+h) response) ≠ 0 := inner_self_ne_zero.mpr imageNonzero
  have product := congrArg (fun T : FockHilbert a →L[ℂ] FockHilbert a => T response)
    (weylOperator_mul a g h)
  change weylOperator a g (weylOperator a h response) =
    weylPhase a g h • weylOperator a (g+h) response at product
  unfold phaseReadback
  rw [product,inner_smul_right,mul_div_cancel_right₀ _ denominator]
  rfl

end SSMOriginalReceivingNativeWeylComparison
