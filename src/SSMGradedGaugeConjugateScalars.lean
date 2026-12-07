import SSMGradedGaugePhysicalAction
import Mathlib.Algebra.Star.LinearMap

/-! Explicit conjugated scalar structure for constructing h.c. by universal
maps. No global competing algebra instance is installed. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u v

def conjugateOppositeAlgebra (A : Type u) [Ring A] [Algebra ℂ A] : Algebra ℂ Aᵐᵒᵖ :=
  ((algebraMap ℂ Aᵐᵒᵖ).comp (starRingEnd ℂ)).toAlgebra'
    (fun c x => Algebra.commutes (star c) x)

theorem conjugate_op_algebraMap (A : Type u) [Ring A] [Algebra ℂ A] (c : ℂ) :
    @algebraMap ℂ Aᵐᵒᵖ _ _ (conjugateOppositeAlgebra A) c=
      MulOpposite.op (algebraMap ℂ A (star c)) := rfl

theorem conjugate_op_smul (A : Type u) [Ring A] [Algebra ℂ A] (c : ℂ) (x : A) :
    @SMul.smul ℂ Aᵐᵒᵖ (conjugateOppositeAlgebra A).toSMul c (MulOpposite.op x)=
      MulOpposite.op (star c • x) := by
  apply MulOpposite.unop_injective
  change x*algebraMap ℂ A (star c)=star c • x
  rw [Algebra.smul_def]
  exact (Algebra.commutes (star c) x).symm

def conjugateFree {K : Type u} (x : K →₀ ℂ) : K →₀ ℂ :=
  Finsupp.mapRange star (star_zero ℂ) x

@[simp] theorem conjugate_free_apply {K : Type u} (x : K →₀ ℂ) (k : K) :
    conjugateFree x k=star (x k) := rfl

@[simp] theorem conjugate_free_zero (K : Type u) : conjugateFree (0 : K →₀ ℂ)=0 := by
  ext k
  simp

@[simp] theorem conjugate_free_add {K : Type u} (x y : K →₀ ℂ) :
    conjugateFree (x+y)=conjugateFree x+conjugateFree y := by
  ext k
  simp

@[simp] theorem conjugate_free_smul {K : Type u} (c : ℂ) (x : K →₀ ℂ) :
    conjugateFree (c • x)=star c • conjugateFree x := by
  ext k
  simp

@[simp] theorem conjugate_free_single {K : Type u} (k : K) (c : ℂ) :
    conjugateFree (Finsupp.single k c)=Finsupp.single k (star c) := by
  classical
  ext j
  by_cases h : j=k <;> simp [h]

def conjugateFreeSwap {K : Type u} (σ : K → K) (x : K →₀ ℂ) : K →₀ ℂ :=
  Finsupp.mapDomain σ (conjugateFree x)

@[simp] theorem conjugate_free_swap_zero {K : Type u} (σ : K → K) :
    conjugateFreeSwap σ 0=0 := by simp [conjugateFreeSwap]

@[simp] theorem conjugate_free_swap_add {K : Type u} (σ : K → K) (x y : K →₀ ℂ) :
    conjugateFreeSwap σ (x+y)=conjugateFreeSwap σ x+conjugateFreeSwap σ y := by
  simp [conjugateFreeSwap,Finsupp.mapDomain_add]

@[simp] theorem conjugate_free_swap_smul {K : Type u} (σ : K → K) (c : ℂ) (x : K →₀ ℂ) :
    conjugateFreeSwap σ (c • x)=star c • conjugateFreeSwap σ x := by
  simp [conjugateFreeSwap,Finsupp.mapDomain_smul]

@[simp] theorem conjugate_free_swap_single {K : Type u} (σ : K → K) (k : K) (c : ℂ) :
    conjugateFreeSwap σ (Finsupp.single k c)=Finsupp.single (σ k) (star c) := by
  simp [conjugateFreeSwap,Finsupp.mapDomain_single]

theorem conjugate_free_swap_involutive {K : Type u} (σ : K → K) (hσ : Function.Involutive σ) :
    Function.Involutive (conjugateFreeSwap σ) := by
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single k c => simp [hσ k]

end AASCKleinGordon.StructuralSM.GradedGauge
