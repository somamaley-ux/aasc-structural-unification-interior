import SSMSpecialUnitaryRestriction
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! Charged contractions on the ENTIRE color/weak tensor product.
These maps do not require a quark field to be decomposable. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open ActualGauge InvariantTrilinears
open scoped TensorProduct

def fullUp (H : Doublet) (f : ColorDual) : Quark →ₗ[ℂ] ℂ :=
  TensorProduct.lift {
    toFun := fun q => {
      toFun := fun w => f q*alternating w H
      map_add' := by intros;simp [alternating];ring
      map_smul' := by intros;simp [alternating_smul_left,smul_eq_mul];ring }
    map_add' := by intros;ext w;simp [add_mul]
    map_smul' := by intros;ext w;simp [smul_eq_mul];ring }

def fullDown (H : WeakDual) (f : ColorDual) : Quark →ₗ[ℂ] ℂ :=
  TensorProduct.lift {
    toFun := fun q => {
      toFun := fun w => f q*H w
      map_add' := by intros;simp [mul_add]
      map_smul' := by intros;simp [smul_eq_mul];ring }
    map_add' := by intros;ext w;simp [add_mul]
    map_smul' := by intros;ext w;simp [smul_eq_mul];ring }

@[simp] theorem full_up_pure (H : Doublet) (f : ColorDual) (q : Color) (w : Doublet) :
    fullUp H f (q ⊗ₜ[ℂ] w)=f q*alternating w H := rfl

@[simp] theorem full_down_pure (H : WeakDual) (f : ColorDual) (q : Color) (w : Doublet) :
    fullDown H f (q ⊗ₜ[ℂ] w)=f q*H w := rfl

theorem actual_full_up_invariant (g : SMGroup) (Q : Quark) (H : Doublet) (f : ColorDual) :
    fullUp (smHiggs g H) (smUp g f) (smQuark g Q)=fullUp H f Q := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul q w =>
    have h := up_tensor_invariant (specialLinearAction 3 g.1) g.2.1.val
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (weak_determinant_one g.2.1) (by simp)
      (Unitary.toUnits g.2.2) q w upper H f lower
    simpa [upTensor,smHiggs,smUp,smQuark,quarkRepresentation,
      higgsRepresentation,upRepresentation,weighted,unweightedQuark,
      hyperchargeCharacter,colorRepresentation,weakRepresentation,
      charge,dualColor,upper,lower,alternating,smul_eq_mul,
      TensorProduct.smul_tmul'] using h
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

def actualConjugateHiggs : SMGroup →* (WeakDual ≃ₗ[ℂ] WeakDual) :=
  contragredient.comp smHiggs

theorem actual_conjugate_higgs_action (g : SMGroup) (H : WeakDual) :
    actualConjugateHiggs g H=
      charge (-3) (Unitary.toUnits g.2.2) • dualWeak (specialLinearAction 2 g.2.1) H := by
  apply LinearMap.ext
  intro w
  change H ((smHiggs g).symm w)=_
  change H ((specialLinearAction 2 g.2.1).symm
      ((↑((Unitary.toUnits g.2.2 ^ (3:ℤ))⁻¹):ℂ) • w))=_
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,dualWeak,
    LinearMap.comp_apply,charge,← zpow_neg]
  rfl

theorem actual_full_down_invariant (g : SMGroup) (Q : Quark) (H : WeakDual) (f : ColorDual) :
    fullDown (actualConjugateHiggs g H) (smDown g f) (smQuark g Q)=fullDown H f Q := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul q w =>
    have h := down_tensor_invariant (specialLinearAction 3 g.1)
      (specialLinearAction 2 g.2.1) (1 : Matrix (Fin 2) (Fin 2) ℂ) (by simp)
      (Unitary.toUnits g.2.2) q w upper H f lower
    rw [actual_conjugate_higgs_action]
    simpa [downTensor,smDown,smQuark,quarkRepresentation,downRepresentation,
      weighted,unweightedQuark,hyperchargeCharacter,colorRepresentation,
      charge,dualColor,upper,lower,alternating,smul_eq_mul,
      TensorProduct.smul_tmul'] using h
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

theorem actual_full_lepton_invariant (g : SMGroup) (w : Doublet) (H : WeakDual) (e : ℂ) :
    actualConjugateHiggs g H (smLepton g w)*smCharged g e=H w*e := by
  rw [actual_conjugate_higgs_action]
  have h := lepton_tensor_invariant (specialLinearAction 2 g.2.1)
    (1 : Matrix (Fin 2) (Fin 2) ℂ) (by simp)
    (Unitary.toUnits g.2.2) w upper H lower
  have h' : charge 6 (Unitary.toUnits g.2.2)*
      (charge (-3) (Unitary.toUnits g.2.2) •
        dualWeak (specialLinearAction 2 g.2.1) H)
        (charge (-3) (Unitary.toUnits g.2.2) • specialLinearAction 2 g.2.1 w)=H w := by
    simpa [leptonTensor,upper,lower,alternating] using h
  have hL : smLepton g w=charge (-3) (Unitary.toUnits g.2.2) •
      specialLinearAction 2 g.2.1 w := rfl
  rw [hL]
  change _*((charge 6 (Unitary.toUnits g.2.2))*e)=_
  calc _= (charge 6 (Unitary.toUnits g.2.2)*
      (charge (-3) (Unitary.toUnits g.2.2) •
        dualWeak (specialLinearAction 2 g.2.1) H)
        (charge (-3) (Unitary.toUnits g.2.2) • specialLinearAction 2 g.2.1 w))*e := by ring
       _=H w*e := by rw [h']

end AASCKleinGordon.StructuralSM.GradedGauge
