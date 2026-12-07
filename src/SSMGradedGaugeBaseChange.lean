import SSMChargedSMOperations
import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-! Constructed comparison of the retained coefficient-ring exterior law with
the complex even/odd tensor algebra. This uses universal exterior/base-change
maps, not an assumed exterior basis or an assumed invariant bridge. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u v
variable (R : Type u) [CommRing R] [Algebra ℂ R] (K : Type v)

abbrev TensorLaw := R ⊗[ℂ] ExteriorAlgebra ℂ (K →₀ ℂ)

theorem zero_base_change :
    (0 : QuadraticForm ℂ (K →₀ ℂ)).baseChange R=0 := by
  apply baseChange_ext
  intro x
  simp [QuadraticForm.baseChange_tmul]

def freeBaseChange : (K →₀ R) ≃ₗ[R] R ⊗[ℂ] (K →₀ ℂ) := by
  classical
  exact (TensorProduct.finsuppScalarRight ℂ R R K).symm

def freeZeroIsometry : (0 : QuadraticForm R (K →₀ R)).IsometryEquiv
    ((0 : QuadraticForm ℂ (K →₀ ℂ)).baseChange R) :=
  { freeBaseChange R K with map_app' := by intro x; rw [zero_base_change]; rfl }

def exteriorTensorEquiv : ExteriorAlgebra R (K →₀ R) ≃ₐ[R] TensorLaw R K := by
  letI : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  exact (CliffordAlgebra.equivOfIsometry (freeZeroIsometry R K)).trans
    (CliffordAlgebra.equivBaseChange R (0 : QuadraticForm ℂ (K →₀ ℂ)))

theorem exterior_tensor_odd (k : K) :
    exteriorTensorEquiv R K (ChargedPolynomial.odd R k)=
      (1 : R) ⊗ₜ[ℂ] ChargedPolynomial.odd ℂ k := by
  classical
  simp [exteriorTensorEquiv,CliffordAlgebra.equivOfIsometry,
    ChargedPolynomial.odd,freeZeroIsometry,freeBaseChange]
  change CliffordAlgebra.toBaseChange R (0 : QuadraticForm ℂ (K →₀ ℂ))
    (CliffordAlgebra.ι _ ((TensorProduct.finsuppScalarRight ℂ R R K).symm
      (Finsupp.single k 1)))=_
  rw [TensorProduct.finsuppScalarRight_symm_apply_single]
  exact CliffordAlgebra.toBaseChange_ι R _ _ _

theorem exterior_tensor_coefficient (r : R) :
    exteriorTensorEquiv R K (algebraMap R (ExteriorAlgebra R (K →₀ R)) r)=
      r ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (K →₀ ℂ)) := by
  rw [AlgEquiv.commutes]
  rfl

theorem exterior_tensor_charged_sum {A B : Type v} [Fintype A] [Fintype B]
    (Y : A → B → R) :
    exteriorTensorEquiv R (Sum A B) (ChargedPolynomial.chargedSum R Y)=
      ∑ a,∑ b,Y a b ⊗ₜ[ℂ]
        (ChargedPolynomial.odd ℂ (.inl a)*ChargedPolynomial.odd ℂ (.inr b)) := by
  simp only [ChargedPolynomial.chargedSum,map_sum,map_smul,map_mul,exterior_tensor_odd]
  simp only [Algebra.TensorProduct.tmul_mul_tmul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

end AASCKleinGordon.StructuralSM.GradedGauge
