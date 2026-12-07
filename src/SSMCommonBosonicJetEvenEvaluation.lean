import SSMCommonBosonicJetEvenGenerators

/-! Complete bosonic evaluation commutes with the constructed triangular
automorphism. This is proved by the polynomial universal property, not
inferred from equality of a few selected scalar expressions. No odd
Grassmann generator is evaluated in this module. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CommonBosonicJet
open BosonicJet GradedGauge

def evenLinearRead (x : ChargedSM.EvenIndex → ℂ) :
    (ChargedSM.EvenIndex →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ x

def sameJetEvaluation (x : ChargedSM.EvenIndex → ℂ)
    (dx : Fin 4 → ChargedSM.EvenIndex → ℂ) : HiggsJetPolynomial →ₐ[ℂ] ℂ :=
  MvPolynomial.aevalTower (MvPolynomial.aeval x) (fun j => dx j.1 j.2)

theorem actual_same_evaluation_old_linear (x : ChargedSM.EvenIndex → ℂ)
    (dx : Fin 4 → ChargedSM.EvenIndex → ℂ) (z : ChargedSM.EvenIndex →₀ ℂ) :
    sameJetEvaluation x dx (oldEvenInclude (polynomialLinear z)) = evenLinearRead x z := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp [polynomialLinear, evenLinearRead]
  | add z w hz hw => simp only [map_add, hz, hw]
  | single k r => simp [sameJetEvaluation, MvPolynomial.aevalTower, MvPolynomial.aeval,
      oldEvenInclude, polynomialLinear, evenLinearRead]

theorem actual_same_evaluation_derivative_linear (x : ChargedSM.EvenIndex → ℂ)
    (dx : Fin 4 → ChargedSM.EvenIndex → ℂ) (mu : Fin 4)
    (z : ChargedSM.EvenIndex →₀ ℂ) :
    sameJetEvaluation x dx (sameDerivativeLinear mu z) = evenLinearRead (dx mu) z := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp [sameDerivativeLinear, evenLinearRead]
  | add z w hz hw => simp only [map_add, hz, hw]
  | single k r => simp [sameJetEvaluation, MvPolynomial.aevalTower, MvPolynomial.aeval,
      sameDerivativeLinear, evenLinearRead]

def transformedEvenValues (f : EvenFrame) (x : ChargedSM.EvenIndex → ℂ) :
    ChargedSM.EvenIndex → ℂ := fun k => evenLinearRead x (f (Finsupp.single k 1))

def transformedEvenDerivatives (f : EvenFrame) (c : EvenFrameDerivative)
    (x : ChargedSM.EvenIndex → ℂ) (dx : Fin 4 → ChargedSM.EvenIndex → ℂ) :
    Fin 4 → ChargedSM.EvenIndex → ℂ := fun mu k =>
      evenLinearRead (dx mu) (f (Finsupp.single k 1)) +
        evenLinearRead x (c mu (Finsupp.single k 1))

theorem actual_entire_even_evaluation_hom_square (f : EvenFrame) (c : EvenFrameDerivative)
    (x : ChargedSM.EvenIndex → ℂ) (dx : Fin 4 → ChargedSM.EvenIndex → ℂ) :
    (sameJetEvaluation x dx).comp (evenFirstAction f c).toAlgHom =
      sameJetEvaluation (transformedEvenValues f x) (transformedEvenDerivatives f c x dx) := by
  apply MvPolynomial.algHom_ext'
  · ext k
    change sameJetEvaluation x dx (evenFirstAction f c (oldEvenInclude (MvPolynomial.X k))) = _
    rw [actual_even_first_value_generator, actual_same_evaluation_old_linear]
    simp [sameJetEvaluation, MvPolynomial.aevalTower, MvPolynomial.aeval,
      transformedEvenValues]
  · rintro ⟨mu, k⟩
    change sameJetEvaluation x dx (evenFirstAction f c (MvPolynomial.X (mu, k))) = _
    rw [actual_even_first_derivative_generator, map_add,
      actual_same_evaluation_derivative_linear, actual_same_evaluation_old_linear]
    simp [sameJetEvaluation, MvPolynomial.aevalTower, MvPolynomial.aeval,
      transformedEvenDerivatives]

theorem actual_entire_even_evaluation_square (f : EvenFrame) (c : EvenFrameDerivative)
    (x : ChargedSM.EvenIndex → ℂ) (dx : Fin 4 → ChargedSM.EvenIndex → ℂ)
    (P : HiggsJetPolynomial) :
    sameJetEvaluation x dx (evenFirstAction f c P) =
      sameJetEvaluation (transformedEvenValues f x) (transformedEvenDerivatives f c x dx) P :=
  AlgHom.congr_fun (actual_entire_even_evaluation_hom_square f c x dx) P

theorem actual_bosonic_evaluation_same_ring (H Hbar : Fin 2 → ℂ)
    (dH dHbar : Fin 4 → Fin 2 → ℂ) :
    (sameJetEvaluation (Sum.elim H Hbar) (fun mu => Sum.elim (dH mu) (dHbar mu))).toRingHom =
      bosonicJetEvaluation H Hbar dH dHbar := rfl

end AASCKleinGordon.StructuralSM.CommonBosonicJet
