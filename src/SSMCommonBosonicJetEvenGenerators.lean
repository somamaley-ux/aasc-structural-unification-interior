import SSMCommonBosonicJetEvenAction

/-! Explicit generator formulas for the constructed automorphism. The
derivative image is the actual triangular sum, not an input agreement. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CommonBosonicJet
open BosonicJet GradedGauge

def sameDerivativeLinear (mu : Fin 4) :
    (ChargedSM.EvenIndex →₀ ℂ) →ₗ[ℂ] HiggsJetPolynomial :=
  Finsupp.linearCombination ℂ (fun k => MvPolynomial.X (mu, k))

theorem actual_same_value_linear (x : ChargedSM.EvenIndex →₀ ℂ) :
    flatToSameHiggsJet (polynomialLinear (fermionJetInsert ℂ ChargedSM.EvenIndex none x)) =
      oldEvenInclude (polynomialLinear x) := by
  rw [actual_flat_value_linear, actual_same_old_coefficient_square]

theorem actual_same_derivative_linear (mu : Fin 4) (x : ChargedSM.EvenIndex →₀ ℂ) :
    flatToSameHiggsJet (polynomialLinear (fermionJetInsert ℂ ChargedSM.EvenIndex (some mu) x)) =
      sameDerivativeLinear mu x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp [polynomialLinear, sameDerivativeLinear]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single k z =>
    rw [fermion_jet_insert_single]
    simp [polynomialLinear, sameDerivativeLinear, actual_same_derivative_generator]

theorem actual_even_first_value_generator (f : EvenFrame) (c : EvenFrameDerivative)
    (k : ChargedSM.EvenIndex) :
    evenFirstAction f c (oldEvenInclude (MvPolynomial.X k)) =
      oldEvenInclude (polynomialLinear (f (Finsupp.single k 1))) := by
  rw [actual_even_first_old_coefficient_square]
  have hx : MvPolynomial.X k = polynomialLinear (Finsupp.single k (1 : ℂ)) := by
    simp [polynomialLinear]
  rw [hx, polynomial_aut_linear]

theorem actual_even_first_derivative_generator (f : EvenFrame) (c : EvenFrameDerivative)
    (mu : Fin 4) (k : ChargedSM.EvenIndex) :
    evenFirstAction f c (MvPolynomial.X (mu, k)) =
      sameDerivativeLinear mu (f (Finsupp.single k 1)) +
        oldEvenInclude (polynomialLinear (c mu (Finsupp.single k 1))) := by
  have hi : flatToSameHiggsJet.symm (MvPolynomial.X (mu, k)) =
      MvPolynomial.X (k, some mu) := by
    rw [← actual_same_derivative_generator mu k, AlgEquiv.symm_apply_apply]
  simp only [evenFirstAction, AlgEquiv.trans_apply]
  rw [hi]
  have hx : MvPolynomial.X (k, some mu) =
      polynomialLinear (Finsupp.single (k, some mu) (1 : ℂ)) := by
    simp [polynomialLinear]
  rw [hx, polynomial_aut_linear,
    ← fermion_jet_insert_single ℂ ChargedSM.EvenIndex (some mu) k (1 : ℂ),
    fermion_jet_first_equiv_derivative]
  simp only [map_add, actual_same_derivative_linear, actual_same_value_linear]

end AASCKleinGordon.StructuralSM.CommonBosonicJet
