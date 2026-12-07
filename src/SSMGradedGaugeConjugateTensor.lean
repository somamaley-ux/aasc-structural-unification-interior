import SSMGradedGaugeConjugatePolynomial
import SSMGradedGaugeConjugateExterior

/-! Actual tensor h.c. constructed from semilinear universal maps. The
odd product is reversed; independent original/conjugate generators remain
distinct. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u v
variable {E : Type u} {O : Type v}

def polynomialHcSemilinear (σ : E → E) :
    MvPolynomial E ℂ →ₛₗ[starRingEnd ℂ] MvPolynomial E ℂ where
  toFun := polynomialHc σ
  map_add' := map_add _
  map_smul' := polynomial_hc_smul σ

def exteriorHcSemilinear (σ : O → O) :
    ExteriorAlgebra ℂ (O →₀ ℂ) →ₛₗ[starRingEnd ℂ] ExteriorAlgebra ℂ (O →₀ ℂ) where
  toFun := exteriorHc σ
  map_add' := exterior_hc_add σ
  map_smul' := exterior_hc_smul σ

def tensorHc (σ : E → E) (τ : O → O) :
    MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ) →ₛₗ[starRingEnd ℂ]
      MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ) :=
  TensorProduct.map (polynomialHcSemilinear σ) (exteriorHcSemilinear τ)

@[simp] theorem tensor_hc_tmul (σ : E → E) (τ : O → O)
    (p : MvPolynomial E ℂ) (x : ExteriorAlgebra ℂ (O →₀ ℂ)) :
    tensorHc σ τ (p ⊗ₜ[ℂ] x)=polynomialHc σ p ⊗ₜ[ℂ] exteriorHc τ x := rfl

theorem tensor_hc_mul (σ : E → E) (τ : O → O)
    (x y : MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)) :
    tensorHc σ τ (x*y)=tensorHc σ τ y*tensorHc σ τ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul q b =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul,tensor_hc_tmul,map_mul,exterior_hc_mul]
      rw [mul_comm (polynomialHc σ p) (polynomialHc σ q)]
    | add y z hy hz => simp only [mul_add,map_add,hy,hz,add_mul]
  | add x y hx hy => simp only [add_mul,map_add,hx,hy,mul_add]

theorem tensor_hc_involutive (σ : E → E) (τ : O → O)
    (hσ : Function.Involutive σ) (hτ : Function.Involutive τ) :
    Function.Involutive (tensorHc σ τ) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p a =>
    simp only [tensor_hc_tmul,polynomial_hc_involutive σ hσ p,
      exterior_hc_involutive τ hτ a]
  | add x y hx hy => simp only [map_add,hx,hy]

end AASCKleinGordon.StructuralSM.GradedGauge
