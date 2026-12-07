import SSMRetainedActualConnectionImage
import SSMRetainedConnectionSkewDomain

/-! Physical connection convention: A = iB, so d+B = d-iA. The
Hermitian Lie generator -i dρ is a separate convention and is not substituted
for the connection conversion. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
open Matrix GaugeTori ActualGauge InvariantTrilinears GradedGauge GaugeFactorCommutant LocalLaw

def physicalLieImage (Bc : Matrix (Fin 3) (Fin 3) ℂ)
    (Bw : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) (f : ChiralSpecies) :=
  Complex.I • rawLieImage Bc Bw b f

theorem actual_physical_connection_image
    (g : SMGroup) (Bc dC : Matrix (Fin 3) (Fin 3) ℂ)
    (Bw dW : Matrix (Fin 2) (Fin 2) ℂ) (b dz : ℂ) (f : ChiralSpecies) :
    physicalLieImage (rawColorUpdate g Bc dC) (rawWeakUpdate g Bw dW)
      (rawPhaseUpdate g b dz) f =
    actualChiralCoordinateMatrix f g * physicalLieImage Bc Bw b f *
      actualChiralCoordinateMatrix f g⁻¹ +
    (-Complex.I) • (explicitGaugeCurveVelocity g dC dW dz f *
      actualChiralCoordinateMatrix f g⁻¹) := by
  unfold physicalLieImage
  rw [actual_connection_image_inverse,smul_sub,Matrix.mul_smul,
    Matrix.smul_mul,neg_smul,sub_eq_add_neg]

theorem physical_lie_image_hermitian
    (Bc : Matrix (Fin 3) (Fin 3) ℂ) (Bw : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ)
    (hBc : Bcᴴ = -Bc) (hBw : Bwᴴ = -Bw) (hb : star b = -b)
    (f : ChiralSpecies) : Matrix.IsHermitian (physicalLieImage Bc Bw b f) :=
  raw_physical_potential_hermitian Bc Bw b hBc hBw hb f

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
