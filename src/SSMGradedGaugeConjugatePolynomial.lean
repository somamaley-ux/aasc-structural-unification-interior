import SSMGradedGaugeConjugateScalars

/-! Coefficient conjugation and independent even-slot exchange on the actual
polynomial algebra. This is a constructed ring map, not coefficientwise real
projection. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable {K : Type u}

def polynomialHc (σ : K → K) : MvPolynomial K ℂ →+* MvPolynomial K ℂ :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (starRingEnd ℂ)) (MvPolynomial.X ∘ σ)

@[simp] theorem polynomial_hc_C (σ : K → K) (c : ℂ) :
    polynomialHc σ (MvPolynomial.C c)=MvPolynomial.C (star c) := by
  simp [polynomialHc]

@[simp] theorem polynomial_hc_X (σ : K → K) (k : K) :
    polynomialHc σ (MvPolynomial.X k)=MvPolynomial.X (σ k) := by
  simp [polynomialHc]

theorem polynomial_hc_involutive (σ : K → K) (hσ : Function.Involutive σ) :
    Function.Involutive (polynomialHc σ) := by
  intro x
  induction x using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p k hp => simp only [map_mul,polynomial_hc_X,hp,hσ k]

@[simp] theorem polynomial_hc_smul (σ : K → K) (c : ℂ) (p : MvPolynomial K ℂ) :
    polynomialHc σ (c • p)=star c • polynomialHc σ p := by
  rw [Algebra.smul_def,map_mul]
  change polynomialHc σ (MvPolynomial.C c)*polynomialHc σ p=_
  rw [polynomial_hc_C,Algebra.smul_def]
  rfl

theorem polynomial_hc_linear (σ : K → K) (x : K →₀ ℂ) :
    polynomialHc σ (polynomialLinear x)=polynomialLinear (conjugateFreeSwap σ x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp [polynomialLinear]
  | add x y hx hy => simp only [map_add,conjugate_free_swap_add,hx,hy]
  | single k c =>
    simp only [polynomialLinear,Finsupp.linearCombination_single,conjugate_free_swap_single]
    rw [polynomial_hc_smul,polynomial_hc_X]

end AASCKleinGordon.StructuralSM.GradedGauge
