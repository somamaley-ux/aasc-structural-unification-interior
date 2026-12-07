import SSMRetainedConnectionVelocities
import SSMRetainedConnectionPhaseWeight
import SSMRetainedConnectionTensor
import SSMRetainedConnectionConjugate

/-! Literal affine raw connection updates commute with the actual five
chiral representation images. No representation-covariance premise is used.
Raw entries here are arbitrary; physical skew/Hermitian strata are separate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
open Matrix GaugeTori ActualGauge InvariantTrilinears GradedGauge GaugeFactorCommutant LocalLaw
open scoped Kronecker

def rawColorUpdate (g : SMGroup) (B dC : Matrix (Fin 3) (Fin 3) ℂ) :=
  g.1.val * B * g.1.valᴴ - dC * g.1.valᴴ

def rawWeakUpdate (g : SMGroup) (B dW : Matrix (Fin 2) (Fin 2) ℂ) :=
  g.2.1.val * B * g.2.1.valᴴ - dW * g.2.1.valᴴ

def rawPhaseUpdate (g : SMGroup) (b dz : ℂ) := b-dz*star (g.2.2:ℂ)

theorem actual_connection_image_adjoint
    (g : SMGroup) (Bc dC : Matrix (Fin 3) (Fin 3) ℂ)
    (Bw dW : Matrix (Fin 2) (Fin 2) ℂ) (b dz : ℂ) (f : ChiralSpecies) :
    rawLieImage (rawColorUpdate g Bc dC) (rawWeakUpdate g Bw dW)
      (rawPhaseUpdate g b dz) f =
    actualChiralCoordinateMatrix f g * rawLieImage Bc Bw b f *
      (actualChiralCoordinateMatrix f g)ᴴ -
    explicitGaugeCurveVelocity g dC dW dz f * (actualChiralCoordinateMatrix f g)ᴴ := by
  cases f
  case upConjugate =>
    simp only [rawLieImage,rawColorUpdate,rawPhaseUpdate,
      conjugate_raw_connection_update,actual_up_matrix_weighted_conjugate,
      actual_up_velocity_weighted_conjugate,Matrix.conjTranspose_smul]
    simpa only [conjugate_color_unitary_value,Int.cast_neg,Int.cast_ofNat] using
      weighted_fundamental_connection_image g.2.2 (-4) (conjugateColorUnitary g)
        (Bc.map star) (dC.map star) b dz
  case downConjugate =>
    simp only [rawLieImage,rawColorUpdate,rawPhaseUpdate,
      conjugate_raw_connection_update,actual_down_matrix_weighted_conjugate,
      actual_down_velocity_weighted_conjugate,Matrix.conjTranspose_smul]
    simpa only [conjugate_color_unitary_value,Int.cast_neg,Int.cast_ofNat] using
      weighted_fundamental_connection_image g.2.2 2 (conjugateColorUnitary g)
        (Bc.map star) (dC.map star) b dz
  case leptonDoublet =>
    simp only [rawLieImage,rawWeakUpdate,rawPhaseUpdate,
      actual_lepton_matrix_weighted_weak,actual_lepton_velocity_weighted_weak,
      Matrix.conjTranspose_smul]
    simpa only [specialAsUnitary,Int.cast_neg,Int.cast_ofNat] using
      weighted_fundamental_connection_image g.2.2 (-3)
      (specialAsUnitary g.2.1) Bw dW b dz
  case chargedConjugate =>
    simp only [rawLieImage,rawPhaseUpdate,actual_charged_matrix_weighted_trivial,
      actual_charged_velocity_weighted_trivial,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one]
    simpa using weighted_fundamental_connection_image g.2.2 6
      (1:unitary (Matrix Unit Unit ℂ)) 0 0 b dz
  case quarkDoublet =>
    have tensor := tensor_affine_connection_image
      (specialAsUnitary g.1) (specialAsUnitary g.2.1) Bc dC Bw dW
    have weighted := weighted_fundamental_connection_image g.2.2 1
      (tensorColorWeakUnitary g)
      (Bc ⊗ₖ (1:Matrix (Fin 2) (Fin 2) ℂ) +
        (1:Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ Bw)
      (dC ⊗ₖ g.2.1.val + g.1.val ⊗ₖ dW) b dz
    simp only [specialAsUnitary] at tensor
    simp only [rawLieImage,rawColorUpdate,rawWeakUpdate,rawPhaseUpdate,
      actual_quark_matrix_weighted_tensor,actual_quark_velocity_weighted_tensor,
      Matrix.conjTranspose_smul]
    rw [tensor]
    simpa only [tensor_color_weak_unitary_value,Int.cast_one,one_mul,
      zpow_one,characterVelocity,sub_self,zpow_zero] using weighted

theorem actual_connection_image_inverse
    (g : SMGroup) (Bc dC : Matrix (Fin 3) (Fin 3) ℂ)
    (Bw dW : Matrix (Fin 2) (Fin 2) ℂ) (b dz : ℂ) (f : ChiralSpecies) :
    rawLieImage (rawColorUpdate g Bc dC) (rawWeakUpdate g Bw dW)
      (rawPhaseUpdate g b dz) f =
    actualChiralCoordinateMatrix f g * rawLieImage Bc Bw b f *
      actualChiralCoordinateMatrix f g⁻¹ -
    explicitGaugeCurveVelocity g dC dW dz f * actualChiralCoordinateMatrix f g⁻¹ := by
  rw [actual_coordinate_matrix_inverse_adjoint]
  exact actual_connection_image_adjoint g Bc dC Bw dW b dz f

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
