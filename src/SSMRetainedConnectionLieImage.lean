import SSMRetainedActualGaugeInverseCurve
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The internal connection image is derived from the actual representation
velocity at the identity. It is not a supplied covariant-derivative bridge. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
open Matrix GaugeTori ActualGauge InvariantTrilinears GradedGauge GaugeFactorCommutant LocalLaw
open scoped Kronecker

def rawLieImage (Bc : Matrix (Fin 3) (Fin 3) ℂ)
    (Bw : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) :
    (f : ChiralSpecies) → Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ
  | .quarkDoublet => Bc ⊗ₖ (1:Matrix (Fin 2) (Fin 2) ℂ) +
      (1:Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ Bw +
      b • (1:Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ)
  | .upConjugate => Bc.map star + ((-4:ℂ)*b) • (1:Matrix (Fin 3) (Fin 3) ℂ)
  | .downConjugate => Bc.map star + ((2:ℂ)*b) • (1:Matrix (Fin 3) (Fin 3) ℂ)
  | .leptonDoublet => Bw + ((-3:ℂ)*b) • (1:Matrix (Fin 2) (Fin 2) ℂ)
  | .chargedConjugate => ((6:ℂ)*b) • (1:Matrix Unit Unit ℂ)

theorem raw_lie_image_is_identity_velocity
    (Bc : Matrix (Fin 3) (Fin 3) ℂ) (Bw : Matrix (Fin 2) (Fin 2) ℂ)
    (b : ℂ) (f : ChiralSpecies) :
    rawLieImage Bc Bw b f = explicitGaugeCurveVelocity 1 Bc Bw b f := by
  cases f
  case chargedConjugate =>
    ext i j
    cases i
    cases j
    simp [rawLieImage,explicitGaugeCurveVelocity,characterVelocity,Matrix.smul_apply]
  case quarkDoublet =>
    ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
    simp [rawLieImage,explicitGaugeCurveVelocity,
      Matrix.one_apply,Matrix.smul_apply,Prod.mk.injEq]
    (try split_ifs) <;> (simp_all; try ac_rfl)
  all_goals
    ext i j
    simp [rawLieImage,explicitGaugeCurveVelocity,characterVelocity,
      Matrix.one_apply,Matrix.smul_apply]
    (try split_ifs) <;> (simp_all; try ac_rfl)

def specialAsUnitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.specialUnitaryGroup n ℂ) : unitary (Matrix n n ℂ) :=
  ⟨U.val,U.prop.1⟩

def conjugateColorUnitary (g : SMGroup) : unitary (Matrix (Fin 3) (Fin 3) ℂ) :=
  actualUnitaryCoordinateMatrix .upConjugate (g.1,1,1)

theorem conjugate_color_unitary_value (g : SMGroup) :
    (conjugateColorUnitary g : Matrix (Fin 3) (Fin 3) ℂ) = g.1.val.map star := by
  ext i j
  change actualChiralCoordinateMatrix .upConjugate (g.1,1,1) i j = star (g.1.val i j)
  rw [actual_up_full_coordinate_matrix]
  simp

def tensorColorWeakUnitary (g : SMGroup) :
    unitary (Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) :=
  actualUnitaryCoordinateMatrix .quarkDoublet (g.1,g.2.1,1)

theorem tensor_color_weak_unitary_value (g : SMGroup) :
    (tensorColorWeakUnitary g : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) =
      g.1.val ⊗ₖ g.2.1.val := by
  ext i j
  change actualChiralCoordinateMatrix .quarkDoublet (g.1,g.2.1,1) i j = _
  rw [actual_quark_full_coordinate_matrix]
  simp

theorem actual_quark_matrix_weighted_tensor (g : SMGroup) :
    actualChiralCoordinateMatrix .quarkDoublet g =
      (g.2.2:ℂ) • (tensorColorWeakUnitary g :
        Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) := by
  rw [tensor_color_weak_unitary_value]
  ext i j
  rw [actual_quark_full_coordinate_matrix]
  simp [Matrix.smul_apply,mul_assoc]

theorem actual_up_matrix_weighted_conjugate (g : SMGroup) :
    actualChiralCoordinateMatrix .upConjugate g =
      (g.2.2:ℂ)^(-4:ℤ) • (conjugateColorUnitary g : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [conjugate_color_unitary_value]
  ext i j
  rw [actual_up_full_coordinate_matrix]
  rfl

theorem actual_down_matrix_weighted_conjugate (g : SMGroup) :
    actualChiralCoordinateMatrix .downConjugate g =
      (g.2.2:ℂ)^(2:ℤ) • (conjugateColorUnitary g : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [conjugate_color_unitary_value]
  ext i j
  rw [actual_down_full_coordinate_matrix]
  rfl

theorem actual_lepton_matrix_weighted_weak (g : SMGroup) :
    actualChiralCoordinateMatrix .leptonDoublet g =
      (g.2.2:ℂ)^(-3:ℤ) • g.2.1.val := by
  ext i j
  rw [actual_lepton_full_coordinate_matrix]
  rfl

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
