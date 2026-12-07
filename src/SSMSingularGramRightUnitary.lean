import SSMIsometryExtension

/-! The singular right-unitary step of CSP-S Corollary7.7, in coordinate-free
finite-dimensional complex Hilbert spaces. It includes the zero-map case. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.IsometryExtension
universe u
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [FiniteDimensional ℂ V]

theorem adjoint_norms_equal_of_left_gram_equal (Y Z : V→ₗ[ℂ]V)
    (h : Y.comp Y.adjoint=Z.comp Z.adjoint) : ∀ x, ‖Y.adjoint x‖=‖Z.adjoint x‖ := by
  intro x
  have he : inner ℂ (Y.adjoint x) (Y.adjoint x)=inner ℂ (Z.adjoint x) (Z.adjoint x) := by
    rw [Y.adjoint_inner_right,Z.adjoint_inner_right]
    have hx := congrArg (fun f : V→ₗ[ℂ]V => f x) h
    change Y (Y.adjoint x)=Z (Z.adjoint x) at hx
    rw [hx]
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),norm_eq_sqrt_re_inner (𝕜:=ℂ),he]

def singularRightUnitary (Y Z : V→ₗ[ℂ]V)
    (h : Y.comp Y.adjoint=Z.comp Z.adjoint) : V≃ₗᵢ[ℂ]V :=
  (unitaryExtension Y.adjoint Z.adjoint (adjoint_norms_equal_of_left_gram_equal Y Z h)).symm

theorem singularRightUnitary_factor (Y Z : V→ₗ[ℂ]V)
    (h : Y.comp Y.adjoint=Z.comp Z.adjoint) :
    Y.comp (singularRightUnitary Y Z h).toLinearMap=Z := by
  let U := unitaryExtension Y.adjoint Z.adjoint (adjoint_norms_equal_of_left_gram_equal Y Z h)
  have he := congrArg (fun f : V→ₗ[ℂ]V => f.adjoint)
    (unitaryExtension_intertwines Y.adjoint Z.adjoint
      (adjoint_norms_equal_of_left_gram_equal Y Z h))
  change (U.toLinearMap.comp Y.adjoint).adjoint=Z.adjoint.adjoint at he
  rw [LinearMap.adjoint_comp,LinearMap.adjoint_adjoint,LinearMap.adjoint_adjoint,
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm] at he
  exact he

theorem same_left_gram_iff_right_unitary (Y Z : V→ₗ[ℂ]V) :
    Y.comp Y.adjoint=Z.comp Z.adjoint ↔ ∃ U : V≃ₗᵢ[ℂ]V,Y.comp U.toLinearMap=Z := by
  constructor
  · intro h
    exact ⟨singularRightUnitary Y Z h,singularRightUnitary_factor Y Z h⟩
  · rintro ⟨U,rfl⟩
    rw [LinearMap.adjoint_comp,LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
    ext x
    change Y (Y.adjoint x)=Y (U (U.symm (Y.adjoint x)))
    rw [U.apply_symm_apply]

end AASCKleinGordon.StructuralSM.IsometryExtension
