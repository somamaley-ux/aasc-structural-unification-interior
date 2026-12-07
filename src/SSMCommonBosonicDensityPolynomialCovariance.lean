import SSMCommonBosonicDensityIndependentReadback

/-! The desired density identity is a conclusion. Its proof constructs
the independent-variable cancellation and applies polynomial separation;
physical-conjugate tests alone are not used as a polynomial classifier. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CommonBosonicDensity
open BosonicJet GradedGauge Matrix AASCSemanticExhaustion PhysicalConnection CommonBosonicJet

def imageHiggsConnection (g : ActualGauge.SMGroup) (V B : HiggsConnectionJet) :
    HiggsConnectionJet := fun mu =>
  higgsMatrix g * B mu * higgsMatrixInverse g - V mu * higgsMatrixInverse g

def physicalEvenFirstAction (g : ActualGauge.SMGroup) (V : HiggsConnectionJet) :
    HiggsJetPolynomial ≃ₐ[ℂ] HiggsJetPolynomial :=
  evenFirstAction
    (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation g⁻¹)
    (fun mu => evenRowLinear (V mu))

theorem actual_independent_density_evaluation_invariant (G : NativeRealMatrix) (lam v : ℝ)
    (g : ActualGauge.SMGroup) (V B : HiggsConnectionJet)
    (Hbar H : HiggsValue) (dHbar dH : HiggsFirstJet) :
    bosonicJetEvaluation H Hbar dH dHbar (physicalEvenFirstAction g V
      (polynomialHiggsDensity G lam v (imageHiggsConnection g V B))) =
      bosonicJetEvaluation H Hbar dH dHbar (polynomialHiggsDensity G lam v B) := by
  change sameJetEvaluation (Sum.elim H Hbar) (fun mu => Sum.elim (dH mu) (dHbar mu))
      (evenFirstAction
        (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation g⁻¹)
        (fun mu => evenRowLinear (V mu))
        (polynomialHiggsDensity G lam v (imageHiggsConnection g V B))) =
      bosonicJetEvaluation H Hbar dH dHbar (polynomialHiggsDensity G lam v B)
  rw [actual_entire_physical_even_evaluation_square]
  simp_rw [actual_independent_matrix_value_rows, actual_independent_sum_rows_add]
  change bosonicJetEvaluation ((higgsMatrix g).mulVec H) ((barMatrix (higgsMatrix g)).mulVec Hbar)
      (fun mu => (higgsMatrix g).mulVec (dH mu) + (V mu).mulVec H)
      (fun mu => (barMatrix (higgsMatrix g)).mulVec (dHbar mu) + (barMatrix (V mu)).mulVec Hbar)
      (polynomialHiggsDensity G lam v (imageHiggsConnection g V B)) =
    bosonicJetEvaluation H Hbar dH dHbar (polynomialHiggsDensity G lam v B)
  rw [actual_independent_density_polynomial_readback, actual_independent_density_polynomial_readback]
  exact actual_independent_density_invariant G lam v g V B Hbar H dHbar dH

theorem actual_full_polynomial_higgs_density_covariance (G : NativeRealMatrix) (lam v : ℝ)
    (g : ActualGauge.SMGroup) (V B : HiggsConnectionJet) :
    physicalEvenFirstAction g V (polynomialHiggsDensity G lam v (imageHiggsConnection g V B)) =
      polynomialHiggsDensity G lam v B := by
  apply actual_all_independent_higgs_evaluations_separate
  intro Hbar H dHbar dH
  exact actual_independent_density_evaluation_invariant G lam v g V B Hbar H dHbar dH

end AASCKleinGordon.StructuralSM.CommonBosonicDensity
