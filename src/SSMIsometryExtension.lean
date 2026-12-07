import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

/-! Construct the partial-range isometry and its full unitary extension.
No injectivity, surjectivity or inverse is required of the original maps. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.IsometryExtension
universe u v
variable {W : Type u} [AddCommGroup W] [Module ℂ W]
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem kernels_equal_of_norms_equal (f g : W→ₗ[ℂ]V)
    (h : ∀ x, ‖f x‖=‖g x‖) : LinearMap.ker f=LinearMap.ker g := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    apply norm_eq_zero.mp
    rw [←h x,hx,norm_zero]
  · intro hx
    apply norm_eq_zero.mp
    rw [h x,hx,norm_zero]

def rangeEquiv (f g : W→ₗ[ℂ]V) (h : ∀ x, ‖f x‖=‖g x‖) :
    LinearMap.range f≃ₗ[ℂ]LinearMap.range g :=
  f.quotKerEquivRange.symm |>.trans
    ((Submodule.quotEquivOfEq _ _ (kernels_equal_of_norms_equal f g h)).trans g.quotKerEquivRange)

theorem rangeEquiv_image (f g : W→ₗ[ℂ]V) (h : ∀ x, ‖f x‖=‖g x‖) (x : W) :
    rangeEquiv f g h ⟨f x,⟨x,rfl⟩⟩=⟨g x,⟨x,rfl⟩⟩ := by
  apply Subtype.ext
  simp [rangeEquiv]

def rangeIsometry (f g : W→ₗ[ℂ]V) (h : ∀ x, ‖f x‖=‖g x‖) :
    LinearMap.range f→ₗᵢ[ℂ]LinearMap.range g where
  toLinearMap := (rangeEquiv f g h).toLinearMap
  norm_map' x := by
    obtain ⟨w,hw⟩ := x.property
    have he : x=⟨f w,⟨w,rfl⟩⟩ := Subtype.ext hw.symm
    rw [he]
    change ‖rangeEquiv f g h ⟨f w,⟨w,rfl⟩⟩‖=‖(⟨f w,⟨w,rfl⟩⟩:LinearMap.range f)‖
    rw [rangeEquiv_image]
    exact (h w).symm

def partialIsometry (f g : W→ₗ[ℂ]V) (h : ∀ x, ‖f x‖=‖g x‖) :
    LinearMap.range f→ₗᵢ[ℂ]V :=
  (LinearMap.range g).subtypeₗᵢ.comp (rangeIsometry f g h)

variable [FiniteDimensional ℂ V]

def unitaryExtension (f g : W→ₗ[ℂ]V) (h : ∀ x, ‖f x‖=‖g x‖) : V≃ₗᵢ[ℂ]V :=
  LinearIsometryEquiv.ofSurjective (partialIsometry f g h).extend
    (LinearMap.injective_iff_surjective.mp (partialIsometry f g h).extend.injective)

theorem unitaryExtension_image (f g : W→ₗ[ℂ]V) (h : ∀ x, ‖f x‖=‖g x‖) (x : W) :
    unitaryExtension f g h (f x)=g x := by
  change (partialIsometry f g h).extend (f x)=g x
  have he := LinearIsometry.extend_apply (partialIsometry f g h) (⟨f x,⟨x,rfl⟩⟩:LinearMap.range f)
  change (partialIsometry f g h).extend (f x)=
    (rangeEquiv f g h ⟨f x,⟨x,rfl⟩⟩).val at he
  rw [rangeEquiv_image] at he
  exact he

theorem unitaryExtension_intertwines (f g : W→ₗ[ℂ]V) (h : ∀ x, ‖f x‖=‖g x‖) :
    (unitaryExtension f g h).toLinearMap.comp f=g := by
  ext x
  exact unitaryExtension_image f g h x

end AASCKleinGordon.StructuralSM.IsometryExtension
