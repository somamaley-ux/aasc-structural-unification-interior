import SSMGradedGaugeAlgebraAction
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Actual diagonal automorphisms of a free component module, valid also for
the infinite ordered-derivative alphabet. This takes unit scalars as ordinary
primitive data; no invariant basis, field law or selection conclusion is input. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorCharge
universe u
variable {K : Type u}

def diagonalLinear (a : K → ℂˣ) : (K →₀ ℂ) →ₗ[ℂ] (K →₀ ℂ) :=
  Finsupp.lsum ℂ (fun k => (a k : ℂ) • Finsupp.lsingle k)

theorem diagonal_linear_single (a : K → ℂˣ) (k : K) (c : ℂ) :
    diagonalLinear a (Finsupp.single k c) = (a k : ℂ) • Finsupp.single k c := by
  simp [diagonalLinear]

theorem diagonal_linear_one :
    diagonalLinear (1 : K → ℂˣ) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro k c
  simp [diagonal_linear_single]

theorem diagonal_linear_mul (a b : K → ℂˣ) :
    (diagonalLinear a).comp (diagonalLinear b) = diagonalLinear (a*b) := by
  apply Finsupp.lhom_ext
  intro k c
  simp [diagonal_linear_single, mul_assoc]

def diagonalEquiv (a : K → ℂˣ) : (K →₀ ℂ) ≃ₗ[ℂ] (K →₀ ℂ) :=
  LinearEquiv.ofLinear (diagonalLinear a) (diagonalLinear a⁻¹)
    (by rw [diagonal_linear_mul, mul_inv_cancel, diagonal_linear_one])
    (by rw [diagonal_linear_mul, inv_mul_cancel, diagonal_linear_one])

theorem diagonal_equiv_single (a : K → ℂˣ) (k : K) (c : ℂ) :
    diagonalEquiv a (Finsupp.single k c) = (a k : ℂ) • Finsupp.single k c :=
  diagonal_linear_single a k c

def diagonalRepresentation : (K → ℂˣ) →* ((K →₀ ℂ) ≃ₗ[ℂ] (K →₀ ℂ)) where
  toFun := diagonalEquiv
  map_one' := by
    apply LinearEquiv.ext
    intro x
    exact LinearMap.congr_fun diagonal_linear_one x
  map_mul' a b := by
    apply LinearEquiv.ext
    intro x
    exact (LinearMap.congr_fun (diagonal_linear_mul a b) x).symm

def phaseCoefficient (z : unitary ℂ) (q : ℤ) : ℂ :=
  (((Unitary.toUnits z)^q : ℂˣ) : ℂ)

@[simp] theorem phase_coefficient_zero (z : unitary ℂ) : phaseCoefficient z 0 = 1 := by
  simp [phaseCoefficient]

theorem phase_coefficient_add (z : unitary ℂ) (p q : ℤ) :
    phaseCoefficient z (p+q) = phaseCoefficient z p * phaseCoefficient z q := by
  simp only [phaseCoefficient, zpow_add, Units.val_mul]

theorem phase_coefficient_neg (z : unitary ℂ) (q : ℤ) :
    phaseCoefficient z (-q) = (phaseCoefficient z q)⁻¹ := by
  simp [phaseCoefficient]

def unitsCharacter (w : K → ℤ) : unitary ℂ →* (K → ℂˣ) where
  toFun z k := (Unitary.toUnits z)^(w k)
  map_one' := by funext k; simp
  map_mul' z v := by funext k; simp [mul_zpow]

def freePhaseRepresentation (w : K → ℤ) :
    unitary ℂ →* ((K →₀ ℂ) ≃ₗ[ℂ] (K →₀ ℂ)) :=
  diagonalRepresentation.comp (unitsCharacter w)

theorem free_phase_single (w : K → ℤ) (z : unitary ℂ) (k : K) (c : ℂ) :
    freePhaseRepresentation w z (Finsupp.single k c) =
      phaseCoefficient z (w k) • Finsupp.single k c :=
  diagonal_equiv_single _ _ _

end AASCKleinGordon.StructuralSM.OperatorCharge
