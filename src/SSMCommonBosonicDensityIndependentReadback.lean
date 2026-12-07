import SSMCommonBosonicDensityBilinear
import SSMBosonicHiggsPolynomialDensity
import SSMCommonBosonicDensitySeparation

/-! Read the literal old polynomial density at arbitrary independent
Higgs/conjugate assignments. Its bilinear pairing is not replaced by a
physical-conjugate or real-part-only test family. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CommonBosonicDensity
open BosonicJet Matrix AASCSemanticExhaustion PhysicalConnection CommonBosonicJet

theorem actual_independent_field_polynomial_readback (B : HiggsConnectionJet)
    (Hbar H : HiggsValue) (dHbar dH : HiggsFirstJet) (mu : Fin 4) (i : Fin 2) :
    bosonicJetEvaluation H Hbar dH dHbar (polynomialCovariantHiggs B mu i) =
      covariantHiggsJet B H dH mu i := by
  simp [polynomialCovariantHiggs, covariantHiggsJet, Matrix.mulVec, dotProduct]

theorem actual_independent_bar_polynomial_readback (B : HiggsConnectionJet)
    (Hbar H : HiggsValue) (dHbar dH : HiggsFirstJet) (mu : Fin 4) (i : Fin 2) :
    bosonicJetEvaluation H Hbar dH dHbar (polynomialCovariantConjugateHiggs B mu i) =
      independentBarJet B Hbar dHbar mu i := by
  simp [polynomialCovariantConjugateHiggs, independentBarJet, barMatrix,
    Matrix.mulVec, dotProduct]

theorem actual_independent_kinetic_polynomial_readback (G : NativeRealMatrix)
    (B : HiggsConnectionJet) (Hbar H : HiggsValue) (dHbar dH : HiggsFirstJet) :
    bosonicJetEvaluation H Hbar dH dHbar (polynomialHiggsKinetic G B) =
      independentKinetic G B Hbar H dHbar dH := by
  simp only [polynomialHiggsKinetic, map_sum, map_mul, bosonic_evaluation_scalar,
    actual_independent_bar_polynomial_readback, actual_independent_field_polynomial_readback]
  rfl

theorem actual_independent_potential_polynomial_readback (lam v : ℝ)
    (Hbar H : HiggsValue) (dHbar dH : HiggsFirstJet) :
    bosonicJetEvaluation H Hbar dH dHbar (polynomialHiggsPotential lam v) =
      independentPotential lam v Hbar H := by
  simp only [polynomialHiggsPotential, map_mul, map_pow, map_sub, map_sum,
    bosonic_evaluation_scalar, bosonic_evaluation_same_conjugate, bosonic_evaluation_same_higgs]
  rfl

theorem actual_independent_density_polynomial_readback (G : NativeRealMatrix) (lam v : ℝ)
    (B : HiggsConnectionJet) (Hbar H : HiggsValue) (dHbar dH : HiggsFirstJet) :
    bosonicJetEvaluation H Hbar dH dHbar (polynomialHiggsDensity G lam v B) =
      independentDensity G lam v B Hbar H dHbar dH := by
  rw [polynomialHiggsDensity, map_mul, map_sub, map_neg, bosonic_evaluation_scalar,
    actual_independent_kinetic_polynomial_readback, actual_independent_potential_polynomial_readback]
  rfl

theorem actual_independent_matrix_value_rows (M : WeakMatrix) (H Hbar : HiggsValue) :
    evenMatrixValues M (Sum.elim H Hbar) =
      Sum.elim (M.mulVec H) ((barMatrix M).mulVec Hbar) := rfl

theorem actual_independent_sum_rows_add (H Hbar K Kbar : HiggsValue) :
    Sum.elim H Hbar + Sum.elim K Kbar = Sum.elim (H + K) (Hbar + Kbar) := by
  funext k
  cases k <;> rfl

theorem actual_all_independent_higgs_evaluations_separate (P Q : HiggsJetPolynomial)
    (h : ∀ (Hbar H : HiggsValue) (dHbar dH : HiggsFirstJet),
      bosonicJetEvaluation H Hbar dH dHbar P = bosonicJetEvaluation H Hbar dH dHbar Q) : P = Q := by
  apply actual_complete_independent_evaluations_separate
  intro x dx
  have hx : Sum.elim (fun k => x (.inl k)) (fun k => x (.inr k)) = x := by
    funext k
    cases k <;> rfl
  have hd : (fun mu => Sum.elim (fun k => dx mu (.inl k)) (fun k => dx mu (.inr k))) = dx := by
    funext mu k
    cases k <;> rfl
  have hh := h (fun k => x (.inr k)) (fun k => x (.inl k))
    (fun mu k => dx mu (.inr k)) (fun mu k => dx mu (.inl k))
  change sameJetEvaluation (Sum.elim (fun k => x (.inl k)) (fun k => x (.inr k)))
    (fun mu => Sum.elim (fun k => dx mu (.inl k)) (fun k => dx mu (.inr k))) P =
      sameJetEvaluation (Sum.elim (fun k => x (.inl k)) (fun k => x (.inr k)))
        (fun mu => Sum.elim (fun k => dx mu (.inl k)) (fun k => dx mu (.inr k))) Q at hh
  simpa only [hx, hd] using hh

end AASCKleinGordon.StructuralSM.CommonBosonicDensity
