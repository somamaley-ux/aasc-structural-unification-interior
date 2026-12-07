import SSMGradedGaugeConjugateScalars

/-! Constructed conjugate-linear product reversal on the actual exterior
algebra. Generator labels are exchanged by an independently specified
involution; no exterior basis or desired commuting map is received. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable {K : Type u}

def exteriorHcLift (σ : K → K) :
    letI : Algebra ℂ (ExteriorAlgebra ℂ (K →₀ ℂ))ᵐᵒᵖ :=
      conjugateOppositeAlgebra _
    ExteriorAlgebra ℂ (K →₀ ℂ) →ₐ[ℂ] (ExteriorAlgebra ℂ (K →₀ ℂ))ᵐᵒᵖ := by
  letI ac : Algebra ℂ (ExteriorAlgebra ℂ (K →₀ ℂ))ᵐᵒᵖ := conjugateOppositeAlgebra _
  letI : SMul ℂ (ExteriorAlgebra ℂ (K →₀ ℂ))ᵐᵒᵖ := ac.toSMul
  letI : Module ℂ (ExteriorAlgebra ℂ (K →₀ ℂ))ᵐᵒᵖ := Algebra.toModule
  let f : (K →₀ ℂ) →ₗ[ℂ] (ExteriorAlgebra ℂ (K →₀ ℂ))ᵐᵒᵖ := {
    toFun := fun x => MulOpposite.op (ExteriorAlgebra.ι ℂ (conjugateFreeSwap σ x))
    map_add' := by intro x y;simp
    map_smul' := by
      intro c x
      simp only [RingHom.id_apply,conjugate_free_swap_smul,map_smul]
      exact (conjugate_op_smul _ c _).symm }
  exact ExteriorAlgebra.lift ℂ ⟨f,fun x => by
    apply MulOpposite.unop_injective
    exact ExteriorAlgebra.ι_sq_zero (conjugateFreeSwap σ x)⟩

def exteriorHc (σ : K → K) (x : ExteriorAlgebra ℂ (K →₀ ℂ)) :
    ExteriorAlgebra ℂ (K →₀ ℂ) := MulOpposite.unop (exteriorHcLift σ x)

@[simp] theorem exterior_hc_ι (σ : K → K) (x : K →₀ ℂ) :
    exteriorHc σ (ExteriorAlgebra.ι ℂ x)=ExteriorAlgebra.ι ℂ (conjugateFreeSwap σ x) := by
  simp [exteriorHc,exteriorHcLift]

@[simp] theorem exterior_hc_odd (σ : K → K) (k : K) :
    exteriorHc σ (ChargedPolynomial.odd ℂ k)=ChargedPolynomial.odd ℂ (σ k) := by
  simp [ChargedPolynomial.odd]

@[simp] theorem exterior_hc_add (σ : K → K) (x y : ExteriorAlgebra ℂ (K →₀ ℂ)) :
    exteriorHc σ (x+y)=exteriorHc σ x+exteriorHc σ y := by
  exact congrArg MulOpposite.unop (map_add (exteriorHcLift σ) x y)

@[simp] theorem exterior_hc_mul (σ : K → K) (x y : ExteriorAlgebra ℂ (K →₀ ℂ)) :
    exteriorHc σ (x*y)=exteriorHc σ y*exteriorHc σ x := by
  exact congrArg MulOpposite.unop (map_mul (exteriorHcLift σ) x y)

@[simp] theorem exterior_hc_algebraMap (σ : K → K) (c : ℂ) :
    exteriorHc σ (algebraMap ℂ (ExteriorAlgebra ℂ (K →₀ ℂ)) c)=
      algebraMap ℂ (ExteriorAlgebra ℂ (K →₀ ℂ)) (star c) := by
  letI : Algebra ℂ (ExteriorAlgebra ℂ (K →₀ ℂ))ᵐᵒᵖ := conjugateOppositeAlgebra _
  unfold exteriorHc
  rw [AlgHom.commutes,conjugate_op_algebraMap]
  rfl

@[simp] theorem exterior_hc_smul (σ : K → K) (c : ℂ) (x : ExteriorAlgebra ℂ (K →₀ ℂ)) :
    exteriorHc σ (c • x)=star c • exteriorHc σ x := by
  rw [Algebra.smul_def,exterior_hc_mul,exterior_hc_algebraMap,Algebra.smul_def]
  exact (Algebra.commutes (star c) (exteriorHc σ x)).symm

theorem exterior_hc_involutive (σ : K → K) (hσ : Function.Involutive σ) :
    Function.Involutive (exteriorHc σ) := by
  intro x
  induction x using ExteriorAlgebra.induction with
  | algebraMap c => simp
  | ι m =>
    simp only [exterior_hc_ι]
    rw [conjugate_free_swap_involutive σ hσ m]
  | mul a b ha hb => simp only [exterior_hc_mul,ha,hb]
  | add a b ha hb => simp only [exterior_hc_add,ha,hb]

end AASCKleinGordon.StructuralSM.GradedGauge
