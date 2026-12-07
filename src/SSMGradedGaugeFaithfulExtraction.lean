import SSMGradedGaugePhysicalAction

/-! Actual extraction maps from the whole graded algebra. Exterior iota
injectivity and finite coordinate evaluation recover the underlying physical
representation; no exterior basis or assumed faithful-algebra bridge. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u v
variable (E : Type u) (O : Type v)

def tensorOddProjection :
    MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ) →ₐ[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ) :=
  (Algebra.TensorProduct.lid ℂ _).toAlgHom.comp
    (Algebra.TensorProduct.map (MvPolynomial.aeval (fun _ : E => (0:ℂ))) (AlgHom.id ℂ _))

theorem tensor_odd_projection_inclusion (x : ExteriorAlgebra ℂ (O →₀ ℂ)) :
    tensorOddProjection E O ((1 : MvPolynomial E ℂ) ⊗ₜ[ℂ] x)=x := by
  simp [tensorOddProjection]

theorem whole_tensor_identity_forces_odd
    (U : (E →₀ ℂ) ≃ₗ[ℂ] (E →₀ ℂ)) (V : (O →₀ ℂ) ≃ₗ[ℂ] (O →₀ ℂ))
    (h : Algebra.TensorProduct.congr (polynomialAut U) (exteriorAut V)=1) : V=1 := by
  apply LinearEquiv.ext
  intro x
  have hx := congrArg
    (fun F : (MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)) ≃ₐ[ℂ]
        (MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)) =>
      tensorOddProjection E O (F ((1 : MvPolynomial E ℂ) ⊗ₜ[ℂ] ExteriorAlgebra.ι ℂ x))) h
  change tensorOddProjection E O
    (polynomialAut U 1 ⊗ₜ[ℂ] exteriorAut V (ExteriorAlgebra.ι ℂ x))=
      tensorOddProjection E O (1 ⊗ₜ[ℂ] ExteriorAlgebra.ι ℂ x) at hx
  rw [map_one,exterior_aut_generator,tensor_odd_projection_inclusion,
    tensor_odd_projection_inclusion] at hx
  exact (ExteriorAlgebra.ι_inj ℂ _ _).mp hx

variable {G : Type*} [Group G]

theorem free_coordinate_dual_identity_iff [Fintype E] [DecidableEq E]
    (ρ : G →* ((E → ℂ) ≃ₗ[ℂ] (E → ℂ))) (g : G) :
    freeCoordinateDualRepresentation E ρ g=1 ↔ ρ g=1 := by
  constructor
  · intro h
    have hi : freeCoordinateDualRepresentation E ρ g⁻¹=1 := by rw [map_inv,h,inv_one]
    have hb : ∀ j : E,ρ g (Pi.single j 1)=Pi.single j 1 := by
      intro j
      funext i
      have hh := coordinate_dual_basis ρ g⁻¹ i j
      rw [hi,inv_inv] at hh
      change Finsupp.single i (1:ℂ) j=ρ g (Pi.single j 1) i at hh
      simpa [Finsupp.single_apply,Pi.single_apply,eq_comm] using hh.symm
    apply LinearEquiv.ext
    intro x
    have hx : (∑ j : E,x j • (Pi.single j (1:ℂ) : E → ℂ))=x := by
      ext j;simp [Pi.single_apply]
    conv_lhs => rw [← hx]
    rw [map_sum]
    simp only [map_smul,hb]
    exact hx
  · intro h
    apply LinearEquiv.ext
    intro x
    ext i
    simp [freeCoordinateDualRepresentation,coordinateDualRepresentation,
      transportRepresentation,ActualGauge.contragredient,h]
    change ((dualCoordinates E).symm ((Finsupp.linearEquivFunOnFinite ℂ ℂ E) x))
      (Pi.single i 1)=x i
    have hh := congrFun ((dualCoordinates E).apply_symm_apply
      ((Finsupp.linearEquivFunOnFinite ℂ ℂ E) x)) i
    simpa only [dual_coordinates_apply] using hh

end AASCKleinGordon.StructuralSM.GradedGauge
