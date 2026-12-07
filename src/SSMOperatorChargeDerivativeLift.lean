import SSMOperatorChargeRaw
import SSMOperatorChargeDiagonal

/-! Constant internal carrier actions lift to EVERY finite ordered derivative
word, with the same independent component and derivative provenance. This is
not a claim that an arbitrary local gauge function has zero derivative. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorCharge
universe u
variable {K : Type u}

def derivativeInsert (w : DerivativeWord) :
    (K →₀ ℂ) →ₗ[ℂ] (K × DerivativeWord →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (fun k => (k,w))

@[simp] theorem derivative_insert_single (w : DerivativeWord) (k : K) (c : ℂ) :
    derivativeInsert w (Finsupp.single k c) = Finsupp.single (k,w) c := by
  simp [derivativeInsert]

def derivativeLiftLinear (f : (K →₀ ℂ) →ₗ[ℂ] (K →₀ ℂ)) :
    (K × DerivativeWord →₀ ℂ) →ₗ[ℂ] (K × DerivativeWord →₀ ℂ) :=
  Finsupp.lsum ℂ (fun kw =>
    (derivativeInsert kw.2).comp (f.comp (Finsupp.lsingle kw.1)))

theorem derivative_lift_single (f : (K →₀ ℂ) →ₗ[ℂ] (K →₀ ℂ))
    (k : K) (w : DerivativeWord) (c : ℂ) :
    derivativeLiftLinear f (Finsupp.single (k,w) c) =
      derivativeInsert w (f (Finsupp.single k c)) := by
  simp [derivativeLiftLinear]

theorem derivative_lift_insert (f : (K →₀ ℂ) →ₗ[ℂ] (K →₀ ℂ))
    (w : DerivativeWord) (x : K →₀ ℂ) :
    derivativeLiftLinear f (derivativeInsert w x) = derivativeInsert w (f x) := by
  have h : (derivativeLiftLinear f).comp (derivativeInsert w) =
      (derivativeInsert w).comp f := by
    apply Finsupp.lhom_ext
    intro k c
    simp [derivative_lift_single]
  exact LinearMap.congr_fun h x

theorem derivative_lift_id :
    derivativeLiftLinear (LinearMap.id : (K →₀ ℂ) →ₗ[ℂ] (K →₀ ℂ)) = LinearMap.id := by
  apply Finsupp.lhom_ext
  rintro ⟨k,w⟩ c
  simp [derivative_lift_single]

theorem derivative_lift_comp (f g : (K →₀ ℂ) →ₗ[ℂ] (K →₀ ℂ)) :
    (derivativeLiftLinear f).comp (derivativeLiftLinear g) =
      derivativeLiftLinear (f.comp g) := by
  apply Finsupp.lhom_ext
  rintro ⟨k,w⟩ c
  simp [derivative_lift_single, derivative_lift_insert]

def derivativeLiftEquiv (f : (K →₀ ℂ) ≃ₗ[ℂ] (K →₀ ℂ)) :
    (K × DerivativeWord →₀ ℂ) ≃ₗ[ℂ] (K × DerivativeWord →₀ ℂ) :=
  LinearEquiv.ofLinear (derivativeLiftLinear f.toLinearMap)
    (derivativeLiftLinear f.symm.toLinearMap)
    (by
      rw [derivative_lift_comp]
      have h : f.toLinearMap.comp f.symm.toLinearMap = LinearMap.id := by ext x; simp
      rw [h, derivative_lift_id])
    (by
      rw [derivative_lift_comp]
      have h : f.symm.toLinearMap.comp f.toLinearMap = LinearMap.id := by ext x; simp
      rw [h, derivative_lift_id])

theorem derivative_lift_equiv_single (f : (K →₀ ℂ) ≃ₗ[ℂ] (K →₀ ℂ))
    (k : K) (w : DerivativeWord) (c : ℂ) :
    derivativeLiftEquiv f (Finsupp.single (k,w) c) =
      derivativeInsert w (f (Finsupp.single k c)) := derivative_lift_single _ _ _ _

theorem derivative_lift_phase (w : K → ℤ) (z : unitary ℂ) :
    derivativeLiftEquiv (freePhaseRepresentation w z) =
      freePhaseRepresentation (fun k : K × DerivativeWord => w k.1) z := by
  apply LinearEquiv.ext
  intro x
  have h : (derivativeLiftEquiv (freePhaseRepresentation w z)).toLinearMap =
      (freePhaseRepresentation (fun k : K × DerivativeWord => w k.1) z).toLinearMap := by
    apply Finsupp.lhom_ext
    rintro ⟨k,ds⟩ c
    simp [derivative_lift_equiv_single, free_phase_single]
  exact LinearMap.congr_fun h x

end AASCKleinGordon.StructuralSM.OperatorCharge
