import SSMActualGaugeActions
import Mathlib.LinearAlgebra.UnitaryGroup

/-! The fixed minimal chiral load restricted to actual SU(3) x SU(2) x U(1).
Group existence and actions here are concrete mathematical constructions on
the received fixed load, not derivation of the original source admission or
of its primitive inventory from a charge table. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualGauge

def specialToUnitary (n : ℕ) :
    Matrix.specialUnitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup (Fin n) ℂ where
  toFun A := ⟨A.val,A.prop.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def specialLinearAction (n : ℕ) :
    Matrix.specialUnitaryGroup (Fin n) ℂ →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :=
  ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin n → ℂ)).toMonoidHom.comp
    Matrix.UnitaryGroup.embeddingGL).comp (specialToUnitary n)

abbrev SMGroup := Matrix.specialUnitaryGroup (Fin 3) ℂ ×
  Matrix.specialUnitaryGroup (Fin 2) ℂ × unitary ℂ

def ambientInclusion : SMGroup →* Gauge where
  toFun g := (specialLinearAction 3 g.1,specialLinearAction 2 g.2.1,Unitary.toUnits g.2.2)
  map_one' := by simp
  map_mul' g h := by simp

def smQuark := quarkRepresentation.comp ambientInclusion
def smUp := upRepresentation.comp ambientInclusion
def smDown := downRepresentation.comp ambientInclusion
def smLepton := leptonRepresentation.comp ambientInclusion
def smCharged := chargedRepresentation.comp ambientInclusion
def smHiggs := higgsRepresentation.comp ambientInclusion

theorem actual_color_matrix_action (U : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (x : InvariantTrilinears.Color) :
    specialLinearAction 3 U x=U.val.mulVec x := rfl

theorem actual_weak_matrix_action (U : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (x : InvariantTrilinears.Doublet) :
    specialLinearAction 2 U x=U.val.mulVec x := rfl

theorem color_determinant_one (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    U.val.det=1 := U.prop.2

theorem weak_determinant_one (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    U.val.det=1 := U.prop.2

end AASCKleinGordon.StructuralSM.ActualGauge
