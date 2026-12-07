import SSMOperatorChargeColorComponents
import SSMOperatorChargeDerivativeLift

/-! Literal even component action before proving center neutrality. The
Higgs and conjugate-Higgs coordinates use their actual retained action;
color curvature uses the actual matrix adjoint formula. Neutrality and
linearity are derived from those equations, not received as certificates. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorCharge
open ActualGauge GradedGauge

deriving instance Fintype for StrengthComponent

def evenBaseCenterFunction (z : unitary ℂ) (hz : (z : ℂ)^3 = 1)
    (p : EvenBase → ℂ) : EvenBase → ℂ
  | .inl h => physicalEvenRepresentation (pureColorCenter z hz) (fun k => p (.inl k)) h
  | .inr (.color a b mu nu) =>
    let X : Matrix (Fin 3) (Fin 3) ℂ := fun i j => p (.inr (.color i j mu nu))
    let Y : Matrix (Fin 3) (Fin 3) ℂ :=
      (pureColorCenter z hz).1.val * X * (pureColorCenter z hz).1.val.conjTranspose
    Y a b
  | .inr (.weak a b mu nu) =>
    let X : Matrix (Fin 2) (Fin 2) ℂ := fun i j => p (.inr (.weak i j mu nu))
    let Y : Matrix (Fin 2) (Fin 2) ℂ :=
      (pureColorCenter z hz).2.1.val * X * (pureColorCenter z hz).2.1.val.conjTranspose
    Y a b
  | .inr (.abelian mu nu) =>
    ((pureColorCenter z hz).2.2 : ℂ) * p (.inr (.abelian mu nu)) *
      star ((pureColorCenter z hz).2.2 : ℂ)

theorem even_base_center_function_identity (z : unitary ℂ) (hz : (z : ℂ)^3 = 1)
    (p : EvenBase → ℂ) : evenBaseCenterFunction z hz p = p := by
  funext k
  cases k with
  | inl h =>
    change physicalEvenRepresentation (pureColorCenter z hz) (fun k => p (.inl k)) h = _
    rw [physical_even_color_one]
    rfl
  | inr k =>
    cases k with
    | color a b mu nu =>
      exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M a b)
        (color_strength_center_conjugation z hz (fun i j => p (.inr (.color i j mu nu))))
    | weak a b mu nu =>
      let X : Matrix (Fin 2) (Fin 2) ℂ := fun i j => p (.inr (.weak i j mu nu))
      have h : (pureColorCenter z hz).2.1.val * X *
          (pureColorCenter z hz).2.1.val.conjTranspose = X := by
        change (1 : Matrix (Fin 2) (Fin 2) ℂ) * X *
          (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = X
        simp
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) h
    | abelian mu nu =>
      change (1 : ℂ) * p (.inr (.abelian mu nu)) * star (1 : ℂ) = _
      simp

def evenBaseCenterLinear (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    (EvenBase → ℂ) →ₗ[ℂ] (EvenBase → ℂ) where
  toFun := evenBaseCenterFunction z hz
  map_add' p q := by simp only [even_base_center_function_identity]
  map_smul' c p := by
    change evenBaseCenterFunction z hz (c • p) = c • evenBaseCenterFunction z hz p
    rw [even_base_center_function_identity, even_base_center_function_identity]

def evenBaseCenterEquiv (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    (EvenBase → ℂ) ≃ₗ[ℂ] (EvenBase → ℂ) :=
  LinearEquiv.ofLinear (evenBaseCenterLinear z hz) LinearMap.id
    (by
      apply LinearMap.ext
      intro p
      exact even_base_center_function_identity z hz p)
    (by
      apply LinearMap.ext
      intro p
      exact even_base_center_function_identity z hz p)

theorem even_base_center_equiv_one (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    evenBaseCenterEquiv z hz = 1 := by
  apply LinearEquiv.ext
  intro p
  exact even_base_center_function_identity z hz p

def evenBaseCenterFree (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    (EvenBase →₀ ℂ) ≃ₗ[ℂ] (EvenBase →₀ ℂ) :=
  freeCoordinateDualRepresentation EvenBase
    (MonoidHom.id ((EvenBase → ℂ) ≃ₗ[ℂ] (EvenBase → ℂ))) (evenBaseCenterEquiv z hz)

theorem even_base_center_free_one (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    evenBaseCenterFree z hz = 1 := by
  unfold evenBaseCenterFree
  rw [even_base_center_equiv_one, map_one]

def evenJetCenterFree (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    (EvenJet →₀ ℂ) ≃ₗ[ℂ] (EvenJet →₀ ℂ) :=
  derivativeLiftEquiv (evenBaseCenterFree z hz)

theorem even_jet_center_free_one (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    evenJetCenterFree z hz = 1 := by
  unfold evenJetCenterFree
  rw [even_base_center_free_one]
  apply LinearEquiv.ext
  intro x
  change derivativeLiftLinear (LinearMap.id : (EvenBase →₀ ℂ) →ₗ[ℂ] (EvenBase →₀ ℂ)) x = x
  rw [derivative_lift_id]
  rfl

end AASCKleinGordon.StructuralSM.OperatorCharge
