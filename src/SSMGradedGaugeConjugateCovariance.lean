import SSMGradedGaugeConjugateTensor

/-! Gauge/h.c. commutation on the WHOLE algebra follows by universal
generator induction. Hypotheses here concern the underlying free vectors;
the physical endpoint obtains these from proved representation laws. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u v
variable {E : Type u} {O : Type v}

theorem polynomial_hc_aut_commutes (σ : E → E)
    (U : (E →₀ ℂ) ≃ₗ[ℂ] (E →₀ ℂ))
    (hU : ∀ x,conjugateFreeSwap σ (U x)=U (conjugateFreeSwap σ x))
    (p : MvPolynomial E ℂ) :
    polynomialHc σ (polynomialAut U p)=polynomialAut U (polynomialHc σ p) := by
  have hX : ∀ k : E,
      polynomialHc σ (polynomialAut U (MvPolynomial.X k))=
        polynomialAut U (polynomialHc σ (MvPolynomial.X k)) := by
    intro k
    change polynomialHc σ (polynomialMap U.toLinearMap (MvPolynomial.X k))=_
    rw [polynomial_map_X,polynomial_hc_linear,polynomial_hc_X]
    change polynomialLinear (conjugateFreeSwap σ (U (Finsupp.single k 1)))=
      polynomialAut U (MvPolynomial.X (σ k))
    rw [hU]
    change polynomialLinear (U (conjugateFreeSwap σ (Finsupp.single k 1)))=
      polynomialMap U.toLinearMap (MvPolynomial.X (σ k))
    rw [polynomial_map_X]
    simp
  induction p using MvPolynomial.induction_on with
  | C c =>
    change polynomialHc σ (polynomialAut U (algebraMap ℂ _ c))=
      polynomialAut U (polynomialHc σ (MvPolynomial.C c))
    rw [AlgEquiv.commutes]
    change polynomialHc σ (MvPolynomial.C c)=
      polynomialAut U (polynomialHc σ (MvPolynomial.C c))
    rw [polynomial_hc_C]
    exact (AlgEquiv.commutes (polynomialAut U) (star c)).symm
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p k hp => simp only [map_mul,hp,hX]

theorem exterior_hc_aut_commutes (τ : O → O)
    (U : (O →₀ ℂ) ≃ₗ[ℂ] (O →₀ ℂ))
    (hU : ∀ x,conjugateFreeSwap τ (U x)=U (conjugateFreeSwap τ x))
    (p : ExteriorAlgebra ℂ (O →₀ ℂ)) :
    exteriorHc τ (exteriorAut U p)=exteriorAut U (exteriorHc τ p) := by
  induction p using ExteriorAlgebra.induction with
  | algebraMap c => simp only [AlgEquiv.commutes,exterior_hc_algebraMap]
  | ι m =>
    rw [exterior_aut_generator,exterior_hc_ι,exterior_hc_ι,exterior_aut_generator,hU]
  | mul p q hp hq => simp only [map_mul,exterior_hc_mul,hp,hq]
  | add p q hp hq => simp only [map_add,exterior_hc_add,hp,hq]

theorem tensor_hc_aut_commutes (σ : E → E) (τ : O → O)
    (U : (E →₀ ℂ) ≃ₗ[ℂ] (E →₀ ℂ))
    (V : (O →₀ ℂ) ≃ₗ[ℂ] (O →₀ ℂ))
    (hU : ∀ x,conjugateFreeSwap σ (U x)=U (conjugateFreeSwap σ x))
    (hV : ∀ x,conjugateFreeSwap τ (V x)=V (conjugateFreeSwap τ x))
    (p : MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)) :
    tensorHc σ τ (Algebra.TensorProduct.congr (polynomialAut U) (exteriorAut V) p)=
      Algebra.TensorProduct.congr (polynomialAut U) (exteriorAut V) (tensorHc σ τ p) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    change polynomialHc σ (polynomialAut U x) ⊗ₜ[ℂ] exteriorHc τ (exteriorAut V y)=
      polynomialAut U (polynomialHc σ x) ⊗ₜ[ℂ] exteriorAut V (exteriorHc τ y)
    rw [polynomial_hc_aut_commutes σ U hU,exterior_hc_aut_commutes τ V hV]
  | add p q hp hq => simp only [map_add,hp,hq]

end AASCKleinGordon.StructuralSM.GradedGauge
