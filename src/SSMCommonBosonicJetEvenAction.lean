import SSMCommonBosonicJetCoordinates

/-! Construct the SAME-H even first-jet algebra automorphism from raw
linear frame data. Its inverse comes from the proved triangular inverse,
and its restriction to every old coefficient is derived, not received. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CommonBosonicJet
open BosonicJet GradedGauge

abbrev EvenFrame := (ChargedSM.EvenIndex →₀ ℂ) ≃ₗ[ℂ] (ChargedSM.EvenIndex →₀ ℂ)
abbrev EvenFrameDerivative := Fin 4 →
  (ChargedSM.EvenIndex →₀ ℂ) →ₗ[ℂ] (ChargedSM.EvenIndex →₀ ℂ)

theorem actual_flat_value_linear (x : ChargedSM.EvenIndex →₀ ℂ) :
    polynomialLinear (fermionJetInsert ℂ ChargedSM.EvenIndex none x) =
      flatOldValueInclude (polynomialLinear x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp [polynomialLinear]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single k z =>
    rw [fermion_jet_insert_single]
    simp [polynomialLinear, flatOldValueInclude]

theorem actual_flat_first_old_square (f : EvenFrame) (c : EvenFrameDerivative)
    (p : ChargedSM.EvenPolynomial) :
    polynomialAut (fermionJetFirstEquiv ℂ ChargedSM.EvenIndex f c) (flatOldValueInclude p) =
      flatOldValueInclude (polynomialAut f p) := by
  have h : (polynomialAut (fermionJetFirstEquiv ℂ ChargedSM.EvenIndex f c)).toAlgHom.comp
      flatOldValueInclude = flatOldValueInclude.comp (polynomialAut f).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, flatOldValueInclude, MvPolynomial.rename_X]
    change polynomialAut _ (MvPolynomial.X (k, none)) =
      flatOldValueInclude (polynomialAut f (MvPolynomial.X k))
    have xs {K : Type} (i : K) : polynomialLinear (Finsupp.single i (1 : ℂ)) =
        MvPolynomial.X i := by simp [polynomialLinear]
    rw [← xs (k, none), polynomial_aut_linear]
    rw [← fermion_jet_insert_single ℂ ChargedSM.EvenIndex none k (1 : ℂ),
      fermion_jet_first_equiv_value, actual_flat_value_linear]
    rw [← xs k, polynomial_aut_linear]
  exact AlgHom.congr_fun h p

def evenFirstAction (f : EvenFrame) (c : EvenFrameDerivative) :
    HiggsJetPolynomial ≃ₐ[ℂ] HiggsJetPolynomial :=
  flatToSameHiggsJet.symm.trans
    ((polynomialAut (fermionJetFirstEquiv ℂ ChargedSM.EvenIndex f c)).trans flatToSameHiggsJet)

theorem actual_even_first_old_coefficient_square (f : EvenFrame) (c : EvenFrameDerivative)
    (p : ChargedSM.EvenPolynomial) :
    evenFirstAction f c (oldEvenInclude p) = oldEvenInclude (polynomialAut f p) := by
  have hi : flatToSameHiggsJet.symm (oldEvenInclude p) = flatOldValueInclude p := by
    rw [← actual_same_old_coefficient_square p, AlgEquiv.symm_apply_apply]
  simp only [evenFirstAction, AlgEquiv.trans_apply]
  rw [hi, actual_flat_first_old_square, actual_same_old_coefficient_square]

theorem actual_coordinate_conjugation_inverse
    (e : FlatHiggsJetPolynomial ≃ₐ[ℂ] HiggsJetPolynomial)
    (u : FlatHiggsJetPolynomial ≃ₐ[ℂ] FlatHiggsJetPolynomial) :
    (e.symm.trans (u.trans e)).symm = e.symm.trans (u.symm.trans e) := by
  apply AlgEquiv.ext
  intro p
  rfl

theorem actual_polynomial_aut_inverse
    (u : (FermionJetIndex ChargedSM.EvenIndex →₀ ℂ) ≃ₗ[ℂ]
      (FermionJetIndex ChargedSM.EvenIndex →₀ ℂ)) :
    (polynomialAut u).symm = polynomialAut u.symm := by
  apply AlgEquiv.ext
  intro p
  rfl

theorem actual_triangular_frame_inverse (f : EvenFrame) (c : EvenFrameDerivative) :
    (fermionJetFirstEquiv ℂ ChargedSM.EvenIndex f c).symm =
      fermionJetFirstEquiv ℂ ChargedSM.EvenIndex f.symm
        (fermionJetFirstInverseDerivative ℂ ChargedSM.EvenIndex f c) := by
  apply LinearEquiv.ext
  intro x
  rfl

theorem actual_even_first_inverse_formula (f : EvenFrame) (c : EvenFrameDerivative) :
    (evenFirstAction f c).symm = evenFirstAction f.symm
      (fermionJetFirstInverseDerivative ℂ ChargedSM.EvenIndex f c) := by
  unfold evenFirstAction
  rw [actual_coordinate_conjugation_inverse, actual_polynomial_aut_inverse,
    actual_triangular_frame_inverse]

theorem actual_even_first_inverse_left (f : EvenFrame) (c : EvenFrameDerivative)
    (p : HiggsJetPolynomial) :
    evenFirstAction f.symm (fermionJetFirstInverseDerivative ℂ ChargedSM.EvenIndex f c)
      (evenFirstAction f c p) = p := by
  rw [← actual_even_first_inverse_formula, AlgEquiv.symm_apply_apply]

theorem actual_even_first_inverse_right (f : EvenFrame) (c : EvenFrameDerivative)
    (p : HiggsJetPolynomial) :
    evenFirstAction f c
      (evenFirstAction f.symm (fermionJetFirstInverseDerivative ℂ ChargedSM.EvenIndex f c) p) = p := by
  rw [← actual_even_first_inverse_formula, AlgEquiv.apply_symm_apply]

end AASCKleinGordon.StructuralSM.CommonBosonicJet
