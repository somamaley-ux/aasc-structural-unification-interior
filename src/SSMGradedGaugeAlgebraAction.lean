import SSMGradedGaugeBaseChange
import Mathlib.RingTheory.TensorProduct.Maps

/-! Actual induced action on the entire even/odd polynomial algebra.
The representation inputs below are ordinary linear representations; no
invariance, coefficient comparison, or exterior basis is an input. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u v
variable {E : Type u} {O : Type v}

def polynomialLinear : (E →₀ ℂ) →ₗ[ℂ] MvPolynomial E ℂ :=
  Finsupp.linearCombination ℂ MvPolynomial.X

def polynomialMap (f : (E →₀ ℂ) →ₗ[ℂ] (E →₀ ℂ)) :
    MvPolynomial E ℂ →ₐ[ℂ] MvPolynomial E ℂ :=
  MvPolynomial.aeval fun i => polynomialLinear (f (Finsupp.single i 1))

theorem polynomial_map_linear (f : (E →₀ ℂ) →ₗ[ℂ] (E →₀ ℂ)) (x : E →₀ ℂ) :
    polynomialMap f (polynomialLinear x)=polynomialLinear (f x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp [polynomialLinear]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single i c =>
    have h : Finsupp.single i c=c • Finsupp.single i (1:ℂ) := by simp
    simp only [h,map_smul]
    apply congrArg (fun z => c • z)
    simp [polynomialLinear,polynomialMap]

@[simp] theorem polynomial_map_X (f : (E →₀ ℂ) →ₗ[ℂ] (E →₀ ℂ)) (i : E) :
    polynomialMap f (MvPolynomial.X i)=polynomialLinear (f (Finsupp.single i 1)) :=
  MvPolynomial.aeval_X _ i

theorem polynomial_map_id :
    polynomialMap (LinearMap.id : (E →₀ ℂ) →ₗ[ℂ] (E →₀ ℂ))=AlgHom.id ℂ _ := by
  ext i
  simp [polynomialMap,polynomialLinear]

theorem polynomial_map_comp (f g : (E →₀ ℂ) →ₗ[ℂ] (E →₀ ℂ)) :
    (polynomialMap f).comp (polynomialMap g)=polynomialMap (f.comp g) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply,polynomial_map_X,polynomial_map_linear,
    LinearMap.comp_apply]

def polynomialAut (U : (E →₀ ℂ) ≃ₗ[ℂ] (E →₀ ℂ)) :
    MvPolynomial E ℂ ≃ₐ[ℂ] MvPolynomial E ℂ :=
  AlgEquiv.ofAlgHom (polynomialMap U.toLinearMap) (polynomialMap U.symm.toLinearMap)
    (by rw [polynomial_map_comp]; convert polynomial_map_id using 1; ext x; simp)
    (by rw [polynomial_map_comp]; convert polynomial_map_id using 1; ext x; simp)

def exteriorAut (U : (O →₀ ℂ) ≃ₗ[ℂ] (O →₀ ℂ)) :
    ExteriorAlgebra ℂ (O →₀ ℂ) ≃ₐ[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ) :=
  AlgEquiv.ofAlgHom (ExteriorAlgebra.map U.toLinearMap) (ExteriorAlgebra.map U.symm.toLinearMap)
    (by apply ExteriorAlgebra.hom_ext; ext x; simp)
    (by apply ExteriorAlgebra.hom_ext; ext x; simp)

@[simp] theorem polynomial_aut_linear (U : (E →₀ ℂ) ≃ₗ[ℂ] (E →₀ ℂ)) (x : E →₀ ℂ) :
    polynomialAut U (polynomialLinear x)=polynomialLinear (U x) := polynomial_map_linear _ _

@[simp] theorem exterior_aut_generator (U : (O →₀ ℂ) ≃ₗ[ℂ] (O →₀ ℂ)) (x : O →₀ ℂ) :
    exteriorAut U (ExteriorAlgebra.ι ℂ x)=ExteriorAlgebra.ι ℂ (U x) :=
  ExteriorAlgebra.map_apply_ι _ _

theorem polynomial_aut_one : polynomialAut (1 : (E →₀ ℂ) ≃ₗ[ℂ] (E →₀ ℂ))=1 := by
  apply AlgEquiv.ext
  intro x
  exact AlgHom.congr_fun polynomial_map_id x

theorem polynomial_aut_mul (U V : (E →₀ ℂ) ≃ₗ[ℂ] (E →₀ ℂ)) :
    polynomialAut (U*V)=polynomialAut U*polynomialAut V := by
  apply AlgEquiv.ext
  intro x
  exact (AlgHom.congr_fun (polynomial_map_comp U.toLinearMap V.toLinearMap) x).symm

theorem exterior_aut_one : exteriorAut (1 : (O →₀ ℂ) ≃ₗ[ℂ] (O →₀ ℂ))=1 := by
  apply AlgEquiv.ext
  intro x
  exact AlgHom.congr_fun ExteriorAlgebra.map_id x

theorem exterior_aut_mul (U V : (O →₀ ℂ) ≃ₗ[ℂ] (O →₀ ℂ)) :
    exteriorAut (U*V)=exteriorAut U*exteriorAut V := by
  apply AlgEquiv.ext
  intro x
  exact (AlgHom.congr_fun (ExteriorAlgebra.map_comp_map V.toLinearMap U.toLinearMap) x).symm

variable {G : Type*} [Group G]

def wholeAlgebraAction (even : G →* ((E →₀ ℂ) ≃ₗ[ℂ] (E →₀ ℂ)))
    (odd : G →* ((O →₀ ℂ) ≃ₗ[ℂ] (O →₀ ℂ))) :
    G →* (MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ) ≃ₐ[ℂ]
      MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)) where
  toFun g := Algebra.TensorProduct.congr (polynomialAut (even g)) (exteriorAut (odd g))
  map_one' := by
    apply AlgEquiv.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [polynomial_aut_one,exterior_aut_one]
    | add x y hx hy =>
      simp only [map_add]
      exact congrArg₂ (· + ·) hx hy
  map_mul' g h := by
    apply AlgEquiv.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [polynomial_aut_mul,exterior_aut_mul]
    | add x y hx hy =>
      simp only [map_add]
      exact congrArg₂ (· + ·) hx hy

theorem whole_algebra_action_generators
    (even : G →* ((E →₀ ℂ) ≃ₗ[ℂ] (E →₀ ℂ)))
    (odd : G →* ((O →₀ ℂ) ≃ₗ[ℂ] (O →₀ ℂ))) (g : G)
    (x : E →₀ ℂ) (y z : O →₀ ℂ) :
    wholeAlgebraAction even odd g
      (polynomialLinear x ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ y*ExteriorAlgebra.ι ℂ z))=
      polynomialLinear (even g x) ⊗ₜ[ℂ]
        (ExteriorAlgebra.ι ℂ (odd g y)*ExteriorAlgebra.ι ℂ (odd g z)) := by
  simp [wholeAlgebraAction]

end AASCKleinGordon.StructuralSM.GradedGauge
