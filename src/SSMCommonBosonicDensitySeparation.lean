import SSMCommonBosonicJetFormedEvaluation
import Mathlib.Algebra.MvPolynomial.Funext

/-! All independent value/derivative assignments separate the SAME-H
polynomial ring, by its already constructed flat coordinate equivalence.
No restriction to physical conjugate test values is made. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CommonBosonicDensity
open BosonicJet GradedGauge CommonBosonicJet

theorem actual_flat_independent_evaluation_square
    (z : FermionJetIndex ChargedSM.EvenIndex → ℂ) (P : FlatHiggsJetPolynomial) :
    sameJetEvaluation (fun k => z (k, none)) (fun mu k => z (k, some mu))
      (flatToSameHiggsJet P) = MvPolynomial.aeval z P := by
  have h : (sameJetEvaluation (fun k => z (k, none))
      (fun mu k => z (k, some mu))).comp flatToSameHiggsJet.toAlgHom =
      MvPolynomial.aeval z := by
    apply MvPolynomial.algHom_ext
    rintro ⟨k, slot⟩
    cases slot with
    | none =>
      change sameJetEvaluation (fun k => z (k, none)) (fun mu k => z (k, some mu))
        (flatToSameHiggsJet (MvPolynomial.X (k, none))) =
          MvPolynomial.aeval z (MvPolynomial.X (k, none))
      rw [actual_same_value_generator]
      simp [sameJetEvaluation, MvPolynomial.aevalTower, MvPolynomial.aeval, oldEvenInclude]
    | some mu =>
      change sameJetEvaluation (fun k => z (k, none)) (fun mu k => z (k, some mu))
        (flatToSameHiggsJet (MvPolynomial.X (k, some mu))) =
          MvPolynomial.aeval z (MvPolynomial.X (k, some mu))
      rw [actual_same_derivative_generator]
      simp [sameJetEvaluation, MvPolynomial.aevalTower, MvPolynomial.aeval]
  exact AlgHom.congr_fun h P

theorem actual_complete_independent_evaluations_separate (P Q : HiggsJetPolynomial)
    (h : ∀ (x : ChargedSM.EvenIndex → ℂ) (dx : Fin 4 → ChargedSM.EvenIndex → ℂ),
      sameJetEvaluation x dx P = sameJetEvaluation x dx Q) : P = Q := by
  apply flatToSameHiggsJet.symm.injective
  apply MvPolynomial.funext
  intro z
  change MvPolynomial.aeval z (flatToSameHiggsJet.symm P) =
    MvPolynomial.aeval z (flatToSameHiggsJet.symm Q)
  rw [← actual_flat_independent_evaluation_square, ← actual_flat_independent_evaluation_square,
    AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  exact h (fun k => z (k, none)) (fun mu k => z (k, some mu))

end AASCKleinGordon.StructuralSM.CommonBosonicDensity
