import SSMGradedGaugeAlgebraAction
import SSMGradedGaugeComponents

/-! Finite coefficient tensors and actual coordinate pullback.
No invariant coefficient identity is built into the action. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u v w
variable {E : Type u} {O : Type v}
variable {G : Type*} [Group G]

def freeCoordinateDualRepresentation (K : Type*) [Fintype K]
    (ρ : G →* ((K → ℂ) ≃ₗ[ℂ] (K → ℂ))) :
    G →* ((K →₀ ℂ) ≃ₗ[ℂ] (K →₀ ℂ)) :=
  transportRepresentation (coordinateDualRepresentation K ρ)
    (Finsupp.linearEquivFunOnFinite ℂ ℂ K).symm

theorem coordinate_dual_basis [Fintype E] [DecidableEq E] (ρ : G →* ((E → ℂ) ≃ₗ[ℂ] (E → ℂ)))
    (g : G) (i j : E) :
    freeCoordinateDualRepresentation E ρ g (Finsupp.single i 1) j=
      ρ g⁻¹ (Pi.single j 1) i := by
  classical
  simp [freeCoordinateDualRepresentation,coordinateDualRepresentation,
    transportRepresentation,dualCoordinates,ActualGauge.contragredient]
  apply congrArg (fun z : E → ℂ => (ρ g).symm z i)
  ext k
  by_cases hk : k=j <;> simp [Pi.single_apply,hk]

variable [Fintype E] [Fintype O]
variable {B : Type w} [AddCommGroup B] [Module ℂ B]

theorem finite_free_expansion (x : E →₀ ℂ) :
    x=∑ i : E,x i • Finsupp.single i (1:ℂ) := by
  classical
  ext i
  simp

theorem linear_free_expansion
    (L : (E →₀ ℂ) →ₗ[ℂ] B) (x : E →₀ ℂ) :
    L x=∑ i : E,x i • L (Finsupp.single i 1) := by
  conv_lhs => rw [finite_free_expansion x]
  simp only [map_sum,map_smul]

theorem finite_trilinear_expansion
    (T : (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] B)
    (x : E →₀ ℂ) (y z : O →₀ ℂ) :
    T x y z=∑ a : E × O × O,
      (x a.1*y a.2.1*z a.2.2) •
        T (Finsupp.single a.1 1) (Finsupp.single a.2.1 1) (Finsupp.single a.2.2 1) := by
  have hx := congrArg (fun F : (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] B => F y z)
    (linear_free_expansion T x)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply] at hx
  rw [hx]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have hy := congrArg (fun F : (O →₀ ℂ) →ₗ[ℂ] B => F z)
    (linear_free_expansion (T (Finsupp.single i 1)) y)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply] at hy
  rw [hy,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [linear_free_expansion (T (Finsupp.single i 1) (Finsupp.single j 1)) z,
    Finset.smul_sum,Finset.smul_sum]
  simp only [smul_smul,mul_assoc]

abbrev TripleIndex (E O : Type*) := E × O × O

def coefficientEvaluation (C : TripleIndex E O → ℂ) (x : E → ℂ) (y z : O → ℂ) : ℂ :=
  ∑ a,C a*x a.1*y a.2.1*z a.2.2

@[simp] theorem coefficient_evaluation_basis [DecidableEq E] [DecidableEq O] (C : TripleIndex E O → ℂ)
    (i : E) (j k : O) :
    coefficientEvaluation C (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)=C (i,j,k) := by
  classical
  simp [coefficientEvaluation,Fintype.sum_prod_type,Pi.single_apply]

def finiteTensorImage
    (T : (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] B)
    (C : TripleIndex E O → ℂ) : B :=
  ∑ a,C a • T (Finsupp.single a.1 1) (Finsupp.single a.2.1 1) (Finsupp.single a.2.2 1)

theorem finite_tensor_image_transform
    (T : (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] B)
    (C : TripleIndex E O → ℂ)
    (f : (E →₀ ℂ) →ₗ[ℂ] (E →₀ ℂ))
    (g h : (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ)) :
    (∑ a : TripleIndex E O,C a •
      T (f (Finsupp.single a.1 1)) (g (Finsupp.single a.2.1 1))
        (h (Finsupp.single a.2.2 1)))=
    finiteTensorImage T (fun b => ∑ a : TripleIndex E O,
      C a*f (Finsupp.single a.1 1) b.1*g (Finsupp.single a.2.1 1) b.2.1*
        h (Finsupp.single a.2.2 1) b.2.2) := by
  have he : (∑ a : TripleIndex E O,C a •
      T (f (Finsupp.single a.1 1)) (g (Finsupp.single a.2.1 1))
        (h (Finsupp.single a.2.2 1)))=
      ∑ a : TripleIndex E O,C a • ∑ b : TripleIndex E O,
        (f (Finsupp.single a.1 1) b.1*g (Finsupp.single a.2.1 1) b.2.1*
          h (Finsupp.single a.2.2 1) b.2.2) •
          T (Finsupp.single b.1 1) (Finsupp.single b.2.1 1) (Finsupp.single b.2.2 1) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [finite_trilinear_expansion]
  rw [he]
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  unfold finiteTensorImage
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  ring

end AASCKleinGordon.StructuralSM.GradedGauge
