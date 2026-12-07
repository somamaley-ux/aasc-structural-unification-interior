import SSMHiggsRadialPolynomial
import NativeScalarClockMetricAction
import ScalarSecondJetLinear

/-! The zero-gauge, zero-fermion radial restriction uses the same Higgs
doublet and the canonical Hermitian kinetic contraction at an arbitrary metric
operand. Its quadratic density is extracted by two amplitude derivatives.
Neither this restriction nor the matching condition is a source-admission
premise. The amplitude parameter is not physical time. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AASCKleinGordon.StructuralSM.RetainedSource
open AASCSemanticExhaustion
open LocalLaw.Higgs
open scoped BigOperators

def realHermitianPair (z w : Doublet) : ℝ :=
  z.1.re*w.1.re + z.1.im*w.1.im + z.2.re*w.2.re + z.2.im*w.2.im

theorem realHermitianPair_is_actual_complex_inner_sum (z w : Doublet) :
    realHermitianPair z w = (inner ℂ z.1 w.1 + inner ℂ z.2 w.2).re := by
  simp only [realHermitianPair,RCLike.inner_apply,Complex.add_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

def radialDoubletJet (τ : ℝ) (du : Fin 4 → ℝ) (i : Fin 4) : Doublet :=
  background (τ*du i)

theorem actual_radial_hermitian_pair (τ : ℝ) (du : Fin 4 → ℝ) (i j : Fin 4) :
    realHermitianPair (radialDoubletJet τ du i) (radialDoubletJet τ du j) =
      τ^2/2*(du i*du j) := by
  simp only [realHermitianPair,radialDoubletJet,background,Complex.zero_re,
    Complex.zero_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,add_zero]
  rw [div_mul_div_comm,← pow_two,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

def actualRadialKinetic (G : NativeRealMatrix) (τ : ℝ) (du : Fin 4 → ℝ) : ℝ :=
  ∑ i,∑ j,G⁻¹ i j * realHermitianPair (radialDoubletJet τ du i) (radialDoubletJet τ du j)

theorem actual_radial_kinetic_contraction (G : NativeRealMatrix) (τ : ℝ) (du : Fin 4 → ℝ) :
    actualRadialKinetic G τ du = (τ^2/2)*(∑ i,∑ j,G⁻¹ i j*du i*du j) := by
  unfold actualRadialKinetic
  simp_rw [actual_radial_hermitian_pair]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def radialMetricDensity (G : NativeRealMatrix) (lam v τ : ℝ) (du : Fin 4 → ℝ) (φ : ℝ) : ℝ :=
  nativeRealClockVolume G * (-actualRadialKinetic G τ du - potential lam v (radial v τ φ))

theorem actual_radial_metric_density_polynomial (G : NativeRealMatrix)
    (lam v τ : ℝ) (du : Fin 4 → ℝ) (φ : ℝ) :
    radialMetricDensity G lam v τ du φ =
      τ^2*nativeRealClockDensity G du φ (2*lam*v^2) -
      τ^3*(nativeRealClockVolume G*lam*v*φ^3) -
      τ^4*(nativeRealClockVolume G*lam*φ^4/4) := by
  rw [radialMetricDensity,actual_radial_kinetic_contraction,radial_potential_exact]
  unfold nativeRealClockDensity
  ring

theorem actual_radial_density_first_derivative (G : NativeRealMatrix)
    (lam v τ : ℝ) (du : Fin 4 → ℝ) (φ : ℝ) :
    HasDerivAt (fun t => radialMetricDensity G lam v t du φ)
      (2*τ*nativeRealClockDensity G du φ (2*lam*v^2) -
       3*τ^2*(nativeRealClockVolume G*lam*v*φ^3) -
       4*τ^3*(nativeRealClockVolume G*lam*φ^4/4)) τ := by
  simp_rw [actual_radial_metric_density_polynomial]
  convert (((hasDerivAt_pow 2 τ).mul_const _).sub
    ((hasDerivAt_pow 3 τ).mul_const _)).sub ((hasDerivAt_pow 4 τ).mul_const _) using 1
  norm_num

def radialQuadraticCoefficient (G : NativeRealMatrix) (lam v : ℝ)
    (du : Fin 4 → ℝ) (φ : ℝ) : ℝ :=
  deriv (fun τ => deriv (fun t => radialMetricDensity G lam v t du φ) τ) 0 / 2

theorem actual_radial_quadratic_coefficient (G : NativeRealMatrix)
    (lam v : ℝ) (du : Fin 4 → ℝ) (φ : ℝ) :
    radialQuadraticCoefficient G lam v du φ = nativeRealClockDensity G du φ (2*lam*v^2) := by
  unfold radialQuadraticCoefficient
  simp_rw [(actual_radial_density_first_derivative G lam v _ du φ).deriv]
  have hd := ((((hasDerivAt_id (0:ℝ)).const_mul (2:ℝ)).mul_const
      (nativeRealClockDensity G du φ (2*lam*v^2))).sub
      (((hasDerivAt_pow 2 (0:ℝ)).const_mul (3:ℝ)).mul_const
        (nativeRealClockVolume G*lam*v*φ^3))).sub
      (((hasDerivAt_pow 3 (0:ℝ)).const_mul (4:ℝ)).mul_const
        (nativeRealClockVolume G*lam*φ^4/4))
  have second : HasDerivAt (fun τ =>
      2*τ*nativeRealClockDensity G du φ (2*lam*v^2) -
      3*τ^2*(nativeRealClockVolume G*lam*v*φ^3) -
      4*τ^3*(nativeRealClockVolume G*lam*φ^4/4))
      (2*nativeRealClockDensity G du φ (2*lam*v^2)) 0 := by
    convert hd using 1
    norm_num [Pi.sub_apply,id_eq]
  rw [second.deriv]
  ring

end AASCKleinGordon.StructuralSM.RetainedSource
