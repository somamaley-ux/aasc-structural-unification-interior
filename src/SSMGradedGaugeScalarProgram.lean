import SSMGradedGaugeScalarComparison

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u v
variable {E : Type u} {O : Type v}

def scalarMonomial (e : E) (o p : O) :
    (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] ℂ where
  toFun H := {
    toFun := fun x => {
      toFun := fun y => H e*x o*y p
      map_add' := by intros;simp [mul_add]
      map_smul' := by intros;simp [smul_eq_mul];ring }
    map_add' := by intros;ext y;simp [add_mul,mul_add]
    map_smul' := by intros;ext y;simp [smul_eq_mul];ring }
  map_add' := by intros;ext x y;simp [add_mul]
  map_smul' := by intros;ext x y;simp [smul_eq_mul,mul_assoc]

@[simp] theorem scalar_monomial_apply (e : E) (o p : O)
    (H : E →₀ ℂ) (x y : O →₀ ℂ) : scalarMonomial e o p H x y=H e*x o*y p := rfl

variable (I : Type u) [Fintype I]

def componentScalarTensor (Y : ChargedSM.YukawaParameters I) :
    (ChargedSM.EvenIndex →₀ ℂ) →ₗ[ℂ] (OddIndex I →₀ ℂ) →ₗ[ℂ]
      (OddIndex I →₀ ℂ) →ₗ[ℂ] ℂ :=
  ∑ i : I,∑ j : I,∑ s : Fin 2,∑ t : Fin 2,ChargedSM.epsilon s t •
    (Y.up i j • (∑ c : Fin 3,∑ a : Fin 2,∑ b : Fin 2,ChargedSM.epsilon a b •
      scalarMonomial (.inl b) (.inl (.inl (i,c,a,s),false)) (.inr (.inl (j,c,t),false)))+
     Y.down i j • (∑ c : Fin 3,∑ a : Fin 2,
      scalarMonomial (.inr a) (.inl (.inl (i,c,a,s),false)) (.inr (.inr (.inl (j,c,t)),false)))+
     Y.chargedLepton i j • (∑ a : Fin 2,
      scalarMonomial (.inr a) (.inl (.inr (i,a,s),false)) (.inr (.inr (.inr (j,t)),false))))

theorem component_scalar_tensor_evaluation (Y : ChargedSM.YukawaParameters I)
    (H : ChargedSM.EvenIndex →₀ ℂ) (x y : OddIndex I →₀ ℂ) :
    componentScalarTensor I Y H x y=chargedComponentFormula I Y H x y := by
  simp only [componentScalarTensor,chargedComponentFormula,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.add_apply,scalar_monomial_apply,smul_eq_mul,mul_assoc,Finset.sum_mul]
  repeat' first
    | (apply Finset.sum_congr rfl; intro z hz)
    | ring
    | congr 1


end AASCKleinGordon.StructuralSM.GradedGauge
