import SSMRetainedConnectionLieImage
import SSMRetainedConnectionConjugate
import SSMRetainedActualPullbackHermitian

/-! The raw physical skew domain maps into skew chiral connections and,
with A = iB (D = d + B = d - iA), Hermitian physical potentials. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
open Matrix GaugeTori ActualGauge InvariantTrilinears GradedGauge GaugeFactorCommutant LocalLaw
open scoped Kronecker

theorem conjugate_skew {n : Type} (B : Matrix n n ℂ) (hB : Bᴴ = -B) :
    (B.map star)ᴴ = -(B.map star) := by
  rw [← matrix_conjugate_adjoint,hB]
  ext i j
  exact star_neg _

theorem weighted_skew {n : Type} [DecidableEq n]
    (B : Matrix n n ℂ) (b : ℂ) (q : ℤ) (hB : Bᴴ = -B) (hb : star b = -b) :
    (B+((q:ℂ)*b) • (1:Matrix n n ℂ))ᴴ =
      -(B+((q:ℂ)*b) • (1:Matrix n n ℂ)) := by
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hB]
  simp [hb,add_comm]

theorem tensor_skew (Bc : Matrix (Fin 3) (Fin 3) ℂ)
    (Bw : Matrix (Fin 2) (Fin 2) ℂ) (hBc : Bcᴴ = -Bc) (hBw : Bwᴴ = -Bw) :
    (Bc ⊗ₖ (1:Matrix (Fin 2) (Fin 2) ℂ) +
      (1:Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ Bw)ᴴ =
    -(Bc ⊗ₖ (1:Matrix (Fin 2) (Fin 2) ℂ) +
      (1:Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ Bw) := by
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker,hBc,hBw]
  ext i j
  simp only [Matrix.conjTranspose_one,Matrix.kroneckerMap_apply,
    Matrix.add_apply,Matrix.neg_apply]
  ring

theorem raw_lie_image_skew (Bc : Matrix (Fin 3) (Fin 3) ℂ)
    (Bw : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ)
    (hBc : Bcᴴ = -Bc) (hBw : Bwᴴ = -Bw) (hb : star b = -b)
    (f : ChiralSpecies) : (rawLieImage Bc Bw b f)ᴴ = -rawLieImage Bc Bw b f := by
  cases f
  case quarkDoublet =>
    simpa only [rawLieImage,Int.cast_one,one_mul] using
      weighted_skew _ b 1 (tensor_skew Bc Bw hBc hBw) hb
  case upConjugate =>
    simpa only [rawLieImage,Int.cast_neg,Int.cast_ofNat] using
      weighted_skew (Bc.map star) b (-4) (conjugate_skew Bc hBc) hb
  case downConjugate =>
    exact weighted_skew _ b 2 (conjugate_skew Bc hBc) hb
  case leptonDoublet =>
    simpa only [rawLieImage,Int.cast_neg,Int.cast_ofNat] using
      weighted_skew Bw b (-3) hBw hb
  case chargedConjugate =>
    simpa only [zero_add] using weighted_skew (0:Matrix Unit Unit ℂ) b 6 (by simp) hb

theorem raw_physical_potential_hermitian (Bc : Matrix (Fin 3) (Fin 3) ℂ)
    (Bw : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ)
    (hBc : Bcᴴ = -Bc) (hBw : Bwᴴ = -Bw) (hb : star b = -b)
    (f : ChiralSpecies) : Matrix.IsHermitian (Complex.I • rawLieImage Bc Bw b f) := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul,raw_lie_image_skew Bc Bw b hBc hBw hb f]
  simp

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
