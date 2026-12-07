import SSMInvariantTrilinears
import SSMChargeAnomaly
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! Actual linear actions on the fixed local chiral representation factors.
The ambient color and weak automorphism groups permit later restriction to
the admitted unitary subgroups. This constructs actions on whole tensor
products, rather than treating a list of charges as a representation.
Original source admission and the identification of the whole common kernel
are separate obligations. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualGauge
open InvariantTrilinears
open scoped TensorProduct

section General
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

def scale (z : ℂˣ) : V ≃ₗ[ℂ] V := LinearEquiv.smulOfUnit z

@[simp] theorem scale_apply (z : ℂˣ) (x : V) : scale z x=(z:ℂ) • x := rfl

@[simp] theorem scale_symm_apply (z : ℂˣ) (x : V) :
    (scale z).symm x=(↑(z⁻¹):ℂ) • x := rfl

def weighted (ρ : G →* (V ≃ₗ[ℂ] V)) (χ : G →* ℂˣ) : G →* (V ≃ₗ[ℂ] V) where
  toFun g := (ρ g).trans (scale (χ g))
  map_one' := by
    ext x
    change (χ 1:ℂ) • ρ 1 x=x
    simp
  map_mul' g h := by
    ext x
    change (χ (g*h):ℂ) • ρ (g*h) x=(χ g:ℂ) • ρ g ((χ h:ℂ) • ρ h x)
    simp [smul_smul]

@[simp] theorem weighted_apply (ρ : G →* (V ≃ₗ[ℂ] V)) (χ : G →* ℂˣ)
    (g : G) (x : V) : weighted ρ χ g x=(χ g:ℂ) • ρ g x := rfl

def contragredient : (V ≃ₗ[ℂ] V) →* (Module.Dual ℂ V ≃ₗ[ℂ] Module.Dual ℂ V) where
  toFun U := U.symm.dualMap
  map_one' := by ext f x; rfl
  map_mul' U W := by ext f x; rfl

@[simp] theorem contragredient_apply (U : V ≃ₗ[ℂ] V) (f : Module.Dual ℂ V) (x : V) :
    contragredient U f x=f (U.symm x) := rfl

def trivialRepresentation : G →* (V ≃ₗ[ℂ] V) := 1
end General

abbrev Gauge := (Color ≃ₗ[ℂ] Color) × (Doublet ≃ₗ[ℂ] Doublet) × ℂˣ
abbrev Quark := Color ⊗[ℂ] Doublet

def colorRepresentation : Gauge →* (Color ≃ₗ[ℂ] Color) := MonoidHom.fst _ _
def weakRepresentation : Gauge →* (Doublet ≃ₗ[ℂ] Doublet) :=
  (MonoidHom.fst _ _).comp (MonoidHom.snd _ _)
def hyperchargeCharacter (q : ℤ) : Gauge →* ℂˣ where
  toFun g := g.2.2 ^ q
  map_one' := by simp
  map_mul' g h := by simp [mul_zpow]

def unweightedQuark : Gauge →* (Quark ≃ₗ[ℂ] Quark) where
  toFun g := TensorProduct.congr g.1 g.2.1
  map_one' := TensorProduct.congr_refl_refl
  map_mul' g h := TensorProduct.congr_mul _ _ _ _

def quarkRepresentation := weighted unweightedQuark (hyperchargeCharacter 1)
def upRepresentation := weighted (contragredient.comp colorRepresentation) (hyperchargeCharacter (-4))
def downRepresentation := weighted (contragredient.comp colorRepresentation) (hyperchargeCharacter 2)
def leptonRepresentation := weighted weakRepresentation (hyperchargeCharacter (-3))
def chargedRepresentation :=
  weighted (trivialRepresentation (G:=Gauge) (V:=ℂ)) (hyperchargeCharacter 6)
def higgsRepresentation := weighted weakRepresentation (hyperchargeCharacter 3)

@[simp] theorem quark_pure_tensor (g : Gauge) (x : Color) (y : Doublet) :
    quarkRepresentation g (x ⊗ₜ[ℂ] y)=
      (g.2.2:ℂ) • (g.1 x ⊗ₜ[ℂ] g.2.1 y) := by
  simp [quarkRepresentation, unweightedQuark, hyperchargeCharacter]

@[simp] theorem up_action (g : Gauge) (f : ColorDual) (x : Color) :
    upRepresentation g f x=(g.2.2 ^ (-4:ℤ):ℂˣ) • f (g.1.symm x) := rfl

@[simp] theorem down_action (g : Gauge) (f : ColorDual) (x : Color) :
    downRepresentation g f x=(g.2.2 ^ (2:ℤ):ℂˣ) • f (g.1.symm x) := rfl

def central (z : ℂˣ) : Gauge := (scale (z^2), scale (z^3), z)

theorem central_quark_scalar (z : ℂˣ) (x : Quark) :
    quarkRepresentation (central z) x=(z:ℂ)^6 • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [quark_pure_tensor, central, scale_apply, Units.val_pow_eq_pow_val,
      TensorProduct.smul_tmul_smul, smul_smul]
    congr 1
    ring
  | add x y hx hy => simp [map_add,hx,hy,smul_add]

theorem central_quark_trivial (z : ℂˣ) (hz : z^6=1) :
    quarkRepresentation (central z)=1 := by
  ext x
  rw [central_quark_scalar]
  have h : (z:ℂ)^6=1 := by
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using
      congrArg (fun u : ℂˣ => (u:ℂ)) hz
  simp [h]

theorem central_down_trivial (z : ℂˣ) : downRepresentation (central z)=1 := by
  apply LinearEquiv.ext
  intro f
  apply LinearMap.ext
  intro x
  change (↑(z^(2:ℤ)):ℂ) * f ((↑((z^2)⁻¹):ℂ) • x)=f x
  rw [map_smul,smul_eq_mul,← mul_assoc]
  have h : (↑(z^(2:ℤ)):ℂ) * (↑((z^2)⁻¹):ℂ)=1 := by
    have hh : z^(2:ℤ)*(z^2)⁻¹=1 := by group
    exact congrArg (fun u : ℂˣ => (u:ℂ)) hh
  rw [h,one_mul]

theorem central_lepton_trivial (z : ℂˣ) : leptonRepresentation (central z)=1 := by
  apply LinearEquiv.ext
  intro x
  change (↑(z^(-3:ℤ)):ℂ) • ((↑(z^3):ℂ) • x)=x
  rw [smul_smul]
  have h : (↑(z^(-3:ℤ)):ℂ) * (↑(z^3):ℂ)=1 := by
    have hh : z^(-3:ℤ)*z^3=1 := by group
    exact congrArg (fun u : ℂˣ => (u:ℂ)) hh
  rw [h,one_smul]

theorem central_higgs_trivial (z : ℂˣ) (hz : z^6=1) :
    higgsRepresentation (central z)=1 := by
  apply LinearEquiv.ext
  intro x
  change (↑(z^(3:ℤ)):ℂ) • ((↑(z^3):ℂ) • x)=x
  rw [smul_smul]
  have h : (↑(z^(3:ℤ)):ℂ) * (↑(z^3):ℂ)=1 := by
    have hh : z^(3:ℤ)*z^3=z^6 := by group
    exact congrArg (fun u : ℂˣ => (u:ℂ)) (hh.trans hz)
  rw [h,one_smul]

theorem central_charged_trivial (z : ℂˣ) (hz : z^6=1) :
    chargedRepresentation (central z)=1 := by
  ext x
  change (↑(z^(6:ℤ)):ℂ) • x=x
  have h : z^(6:ℤ)=1 := by simpa using hz
  rw [h]; simp

theorem central_up_trivial (z : ℂˣ) (hz : z^6=1) : upRepresentation (central z)=1 := by
  apply LinearEquiv.ext
  intro f
  apply LinearMap.ext
  intro x
  change (↑(z^(-4:ℤ)):ℂ) * f ((↑((z^2)⁻¹):ℂ) • x)=f x
  rw [map_smul,smul_eq_mul,← mul_assoc]
  have h : (↑(z^(-4:ℤ)):ℂ) * (↑((z^2)⁻¹):ℂ)=1 := by
    have hh : z^(-4:ℤ)*(z^2)⁻¹=(z^6)⁻¹ := by group
    have hh' : z^(-4:ℤ)*(z^2)⁻¹=1 := by rw [hh,hz,inv_one]
    exact congrArg (fun u : ℂˣ => (u:ℂ)) hh'
  rw [h,one_mul]

end AASCKleinGordon.StructuralSM.ActualGauge
