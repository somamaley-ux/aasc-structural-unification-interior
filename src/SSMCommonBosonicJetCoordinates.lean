import SSMBosonicHiggsJetConservative
import SSMFermionJetFirstFrameEquiv
import Mathlib.Algebra.MvPolynomial.Equiv

/-! An explicit coordinate equivalence from the existing value/derivative
first-jet index to the SAME-H nested coefficient ring. Values remain old
EvenPolynomial coefficients; only derivatives become new variables. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CommonBosonicJet
open BosonicJet GradedGauge

abbrev FlatHiggsJetPolynomial := MvPolynomial (FermionJetIndex ChargedSM.EvenIndex) ℂ

def higgsJetIndexEquiv :
    FermionJetIndex ChargedSM.EvenIndex ≃ HiggsDerivativeIndex ⊕ ChargedSM.EvenIndex where
  toFun := fun
    | (k, none) => .inr k
    | (k, some mu) => .inl (mu, k)
  invFun := fun
    | .inl (mu, k) => (k, some mu)
    | .inr k => (k, none)
  left_inv := by rintro ⟨k, _ | mu⟩ <;> rfl
  right_inv := by rintro (⟨mu, k⟩ | k) <;> rfl

def flatToSameHiggsJet : FlatHiggsJetPolynomial ≃ₐ[ℂ] HiggsJetPolynomial :=
  (MvPolynomial.renameEquiv ℂ higgsJetIndexEquiv).trans
    (MvPolynomial.sumAlgEquiv ℂ HiggsDerivativeIndex ChargedSM.EvenIndex)

theorem actual_same_value_generator (k : ChargedSM.EvenIndex) :
    flatToSameHiggsJet (MvPolynomial.X (k, none)) =
      oldEvenInclude (MvPolynomial.X k) := by
  simp [flatToSameHiggsJet, higgsJetIndexEquiv, oldEvenInclude]

theorem actual_same_derivative_generator (mu : Fin 4) (k : ChargedSM.EvenIndex) :
    flatToSameHiggsJet (MvPolynomial.X (k, some mu)) = MvPolynomial.X (mu, k) := by
  simp [flatToSameHiggsJet, higgsJetIndexEquiv]

def flatOldValueInclude : ChargedSM.EvenPolynomial →ₐ[ℂ] FlatHiggsJetPolynomial :=
  MvPolynomial.rename (fun k => (k, none))

theorem actual_same_old_coefficient_square (p : ChargedSM.EvenPolynomial) :
    flatToSameHiggsJet (flatOldValueInclude p) = oldEvenInclude p := by
  have h : flatToSameHiggsJet.toAlgHom.comp flatOldValueInclude = oldEvenIncludeAlg := by
    apply MvPolynomial.algHom_ext
    intro k
    simpa [flatOldValueInclude] using actual_same_value_generator k
  exact AlgHom.congr_fun h p

theorem actual_flat_to_same_inverse_left (p : FlatHiggsJetPolynomial) :
    flatToSameHiggsJet.symm (flatToSameHiggsJet p) = p :=
  flatToSameHiggsJet.symm_apply_apply p

theorem actual_flat_to_same_inverse_right (p : HiggsJetPolynomial) :
    flatToSameHiggsJet (flatToSameHiggsJet.symm p) = p :=
  flatToSameHiggsJet.apply_symm_apply p

end AASCKleinGordon.StructuralSM.CommonBosonicJet
