import SSMBosonicHiggsJetAlgebra
import SSMBosonicHiggsKinetic

/-! The local kinetic/potential is a polynomial in derivatives of the SAME
old H and independent conjugate coordinates. Physical conjugate valuations
recover the pointwise density; odd exterior fields are not evaluated. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.BosonicJet
open Matrix AASCSemanticExhaustion
open AASCKleinGordon.StructuralSM.RetainedSource

def bosonicScalar (c : ℂ) : HiggsJetPolynomial := oldEvenInclude (MvPolynomial.C c)

@[simp] theorem bosonic_evaluation_scalar (H Hbar : HiggsValue)
    (dH dHbar : HiggsFirstJet) (c : ℂ) :
    bosonicJetEvaluation H Hbar dH dHbar (bosonicScalar c) = c := by
  simp [bosonicScalar, oldEvenInclude, bosonicJetEvaluation]

def polynomialCovariantHiggs (B : HiggsConnectionJet) (mu : Fin 4) (i : Fin 2) :
    HiggsJetPolynomial :=
  derivativeHiggs mu i + ∑ k, bosonicScalar (B mu i k) * valueHiggs k

def polynomialCovariantConjugateHiggs (B : HiggsConnectionJet) (mu : Fin 4) (i : Fin 2) :
    HiggsJetPolynomial :=
  derivativeConjugateHiggs mu i + ∑ k, bosonicScalar (star (B mu i k)) * valueConjugateHiggs k

theorem actual_polynomial_covariant_higgs_readback (B : HiggsConnectionJet)
    (H : HiggsValue) (dH : HiggsFirstJet) (mu : Fin 4) (i : Fin 2) :
    bosonicJetEvaluation H (star H) dH (star dH) (polynomialCovariantHiggs B mu i) =
      covariantHiggsJet B H dH mu i := by
  simp [polynomialCovariantHiggs, covariantHiggsJet, Matrix.mulVec, dotProduct]

theorem actual_polynomial_covariant_conjugate_readback (B : HiggsConnectionJet)
    (H : HiggsValue) (dH : HiggsFirstJet) (mu : Fin 4) (i : Fin 2) :
    bosonicJetEvaluation H (star H) dH (star dH) (polynomialCovariantConjugateHiggs B mu i) =
      star (covariantHiggsJet B H dH mu i) := by
  simp [polynomialCovariantConjugateHiggs, covariantHiggsJet, Matrix.mulVec, dotProduct]

def polynomialHiggsKinetic (G : NativeRealMatrix) (B : HiggsConnectionJet) : HiggsJetPolynomial :=
  ∑ i, ∑ j, bosonicScalar (G⁻¹ i j : ℂ) *
    ∑ k, polynomialCovariantConjugateHiggs B i k * polynomialCovariantHiggs B j k

def complexHiggsKinetic (G : NativeRealMatrix) (B : HiggsConnectionJet)
    (H : HiggsValue) (dH : HiggsFirstJet) : ℂ :=
  ∑ i, ∑ j, (G⁻¹ i j : ℂ) *
    (star (covariantHiggsJet B H dH i) ⬝ᵥ covariantHiggsJet B H dH j)

theorem actual_polynomial_higgs_kinetic_readback (G : NativeRealMatrix)
    (B : HiggsConnectionJet) (H : HiggsValue) (dH : HiggsFirstJet) :
    bosonicJetEvaluation H (star H) dH (star dH) (polynomialHiggsKinetic G B) =
      complexHiggsKinetic G B H dH := by
  simp only [polynomialHiggsKinetic, map_sum, map_mul, bosonic_evaluation_scalar,
    actual_polynomial_covariant_conjugate_readback, actual_polynomial_covariant_higgs_readback]
  rfl

theorem actual_complex_higgs_kinetic_real_part (G : NativeRealMatrix)
    (B : HiggsConnectionJet) (H : HiggsValue) (dH : HiggsFirstJet) :
    (complexHiggsKinetic G B H dH).re = fullHiggsKinetic G B H dH := by
  simp [complexHiggsKinetic, fullHiggsKinetic, higgsPair, Complex.mul_re]

def polynomialHiggsPotential (lam v : ℝ) : HiggsJetPolynomial :=
  bosonicScalar (lam : ℂ) *
    ((∑ k : Fin 2, valueConjugateHiggs k * valueHiggs k) - bosonicScalar ((v^2/2 : ℝ) : ℂ))^2

theorem actual_same_old_potential_polynomial_readback (lam v : ℝ)
    (H : HiggsValue) (dH : HiggsFirstJet) :
    bosonicJetEvaluation H (star H) dH (star dH) (polynomialHiggsPotential lam v) =
      (LocalLaw.Higgs.potential lam v (H 0,H 1) : ℂ) := by
  have hn (z : ℂ) : star z * z = (Complex.normSq z : ℂ) :=
    (Complex.normSq_eq_conj_mul_self (z := z)).symm
  simp only [polynomialHiggsPotential, map_mul, map_pow, map_sub, map_sum,
    bosonic_evaluation_scalar, bosonic_evaluation_same_conjugate, bosonic_evaluation_same_higgs]
  simp only [Fin.sum_univ_two, Pi.star_apply]
  rw [hn, hn]
  simp only [LocalLaw.Higgs.potential, LocalLaw.Higgs.normSquared, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_add]

def polynomialHiggsDensity (G : NativeRealMatrix) (lam v : ℝ)
    (B : HiggsConnectionJet) : HiggsJetPolynomial :=
  bosonicScalar (nativeRealClockVolume G : ℂ) *
    (-polynomialHiggsKinetic G B - polynomialHiggsPotential lam v)

theorem actual_same_old_higgs_density_polynomial_readback (G : NativeRealMatrix) (lam v : ℝ)
    (B : HiggsConnectionJet) (H : HiggsValue) (dH : HiggsFirstJet) :
    (bosonicJetEvaluation H (star H) dH (star dH) (polynomialHiggsDensity G lam v B)).re =
      fullHiggsDensity G lam v B H dH := by
  rw [polynomialHiggsDensity, map_mul, map_sub, map_neg, bosonic_evaluation_scalar,
    actual_polynomial_higgs_kinetic_readback, actual_same_old_potential_polynomial_readback]
  simp only [fullHiggsDensity, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.neg_re, zero_mul, sub_zero, actual_complex_higgs_kinetic_real_part]

end AASCKleinGordon.StructuralSM.BosonicJet
