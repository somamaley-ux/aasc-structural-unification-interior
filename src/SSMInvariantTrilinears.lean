import SSMLocalLawParameters
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Defs

/-! Actual invariant charged tensors on the fixed local representation factors.
Color is fundamental/dual evaluation; weak and Weyl contractions use the
alternating doublet tensor. Identities hold on GL color and determinant-one
weak/spin factors, hence on their admitted unitary subgroups. No original
admission/RealY or full central-quotient representation is assumed or claimed.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.InvariantTrilinears
open Matrix
abbrev Color := Fin 3 → ℂ
abbrev Doublet := Fin 2 → ℂ
abbrev ColorDual := Module.Dual ℂ Color
abbrev WeakDual := Module.Dual ℂ Doublet

def alternating (x y : Doublet) : ℂ := x 0*y 1-x 1*y 0

theorem alternating_smul_left (c : ℂ) (x y : Doublet) :
    alternating (c • x) y=c*alternating x y := by simp [alternating]; ring
theorem alternating_smul_right (c : ℂ) (x y : Doublet) :
    alternating x (c • y)=c*alternating x y := by simp [alternating]; ring

theorem actual_determinant_tensor (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : Doublet) :
    alternating (A.mulVec x) (A.mulVec y)=A.det*alternating x y := by
  simp [alternating, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.det_fin_two]
  ring

theorem alternating_invariant (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det=1)
    (x y : Doublet) : alternating (A.mulVec x) (A.mulVec y)=alternating x y := by
  rw [actual_determinant_tensor,hA,one_mul]

def dualColor (U : Color ≃ₗ[ℂ] Color) (f : ColorDual) : ColorDual :=
  f.comp U.symm.toLinearMap
def dualWeak (U : Doublet ≃ₗ[ℂ] Doublet) (f : WeakDual) : WeakDual :=
  f.comp U.symm.toLinearMap

theorem fundamental_dual_color (U : Color ≃ₗ[ℂ] Color) (f : ColorDual) (x : Color) :
    dualColor U f (U x)=f x := by simp [dualColor]
theorem fundamental_dual_weak (U : Doublet ≃ₗ[ℂ] Doublet) (f : WeakDual) (x : Doublet) :
    dualWeak U f (U x)=f x := by simp [dualWeak]

def charge (q : ℤ) (z : ℂˣ) : ℂ := ↑(z^q)
theorem charge_add (q r : ℤ) (z : ℂˣ) : charge (q+r) z=charge q z*charge r z := by
  simp [charge,zpow_add]
theorem charge_zero (z : ℂˣ) : charge 0 z=1 := by simp [charge]

theorem up_charge_invariant (z : ℂˣ) : charge 1 z*charge 3 z*charge (-4) z=1 := by
  rw [← charge_add, ← charge_add]
  norm_num [charge]
theorem down_charge_invariant (z : ℂˣ) : charge 1 z*charge (-3) z*charge 2 z=1 := by
  rw [← charge_add, ← charge_add]
  norm_num [charge]
theorem lepton_charge_invariant (z : ℂˣ) : charge (-3) z*charge (-3) z*charge 6 z=1 := by
  rw [← charge_add, ← charge_add]
  norm_num [charge]

def upTensor (q : Color) (w s H : Doublet) (f : ColorDual) (t : Doublet) : ℂ :=
  f q * alternating w H * alternating s t
def downTensor (q : Color) (w s : Doublet) (H : WeakDual) (f : ColorDual) (t : Doublet) : ℂ :=
  f q * H w * alternating s t
def leptonTensor (w s : Doublet) (H : WeakDual) (t : Doublet) : ℂ :=
  H w * alternating s t

theorem up_tensor_invariant (U : Color ≃ₗ[ℂ] Color)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det=1) (hB : B.det=1)
    (z : ℂˣ) (q : Color) (w s H : Doublet) (f : ColorDual) (t : Doublet) :
    upTensor (charge 1 z • U q) (A.mulVec w) (B.mulVec s)
      (charge 3 z • A.mulVec H) (charge (-4) z • dualColor U f) (B.mulVec t)=
      upTensor q w s H f t := by
  simp only [upTensor, LinearMap.smul_apply, map_smul, smul_eq_mul,
    fundamental_dual_color, alternating_smul_right, alternating_invariant A hA,
    alternating_invariant B hB]
  calc charge 1 z*(charge (-4) z*f q)*(charge 3 z*alternating w H)*alternating s t=
       (charge 1 z*charge 3 z*charge (-4) z)*(f q*alternating w H*alternating s t) := by ring
       _=f q*alternating w H*alternating s t := by rw [up_charge_invariant,one_mul]

theorem down_tensor_invariant (U : Color ≃ₗ[ℂ] Color) (A : Doublet ≃ₗ[ℂ] Doublet)
    (B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B.det=1)
    (z : ℂˣ) (q : Color) (w s : Doublet) (H : WeakDual) (f : ColorDual) (t : Doublet) :
    downTensor (charge 1 z • U q) (A w) (B.mulVec s)
      (charge (-3) z • dualWeak A H) (charge 2 z • dualColor U f) (B.mulVec t)=
      downTensor q w s H f t := by
  simp only [downTensor, LinearMap.smul_apply, map_smul, smul_eq_mul,
    fundamental_dual_color, fundamental_dual_weak, alternating_invariant B hB]
  calc charge 1 z*(charge 2 z*f q)*(charge (-3) z*H w)*alternating s t=
       (charge 1 z*charge (-3) z*charge 2 z)*(f q*H w*alternating s t) := by ring
       _=f q*H w*alternating s t := by rw [down_charge_invariant,one_mul]

theorem lepton_tensor_invariant (A : Doublet ≃ₗ[ℂ] Doublet)
    (B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B.det=1) (z : ℂˣ)
    (w s : Doublet) (H : WeakDual) (t : Doublet) :
    charge 6 z*leptonTensor (charge (-3) z • A w) (B.mulVec s)
      (charge (-3) z • dualWeak A H) (B.mulVec t)=leptonTensor w s H t := by
  simp only [leptonTensor, LinearMap.smul_apply, map_smul, smul_eq_mul,
    fundamental_dual_weak, alternating_invariant B hB]
  calc charge 6 z*(charge (-3) z*(charge (-3) z*H w)*alternating s t)=
       (charge (-3) z*charge (-3) z*charge 6 z)*(H w*alternating s t) := by ring
       _=H w*alternating s t := by rw [lepton_charge_invariant,one_mul]

def colorBasis : Color := ![1,0,0]
def upper : Doublet := ![1,0]
def lower : Doublet := ![0,1]
def colorRead : ColorDual := LinearMap.proj 0
def weakRead : WeakDual := LinearMap.proj 0

theorem actual_nonzero_up_tensor : upTensor colorBasis upper upper lower colorRead lower=1 := by
  norm_num [upTensor,colorBasis,upper,lower,colorRead,alternating]
theorem actual_nonzero_down_tensor : downTensor colorBasis upper upper weakRead colorRead lower=1 := by
  norm_num [downTensor,colorBasis,upper,lower,colorRead,weakRead,alternating]
theorem actual_nonzero_lepton_tensor : leptonTensor upper upper weakRead lower=1 := by
  norm_num [leptonTensor,upper,lower,weakRead,alternating]

end AASCKleinGordon.StructuralSM.InvariantTrilinears
