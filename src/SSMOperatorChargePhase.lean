import SSMOperatorChargeRaw
import SSMOperatorChargeDiagonal

/-! Actual baryon phases act on the entire raw superalgebra. The formula for
EVERY ordered monomial is derived by multiplication, including nilpotent/zero
words. No monomial basis or decomposition into neutral terms is assumed. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorCharge
open GradedGauge
open scoped TensorProduct
universe u

def baryonAction (I : Type u) :
    unitary ℂ →* (LocalJetAlgebra I ≃ₐ[ℂ] LocalJetAlgebra I) :=
  wholeAlgebraAction
    (1 : unitary ℂ →* ((EvenJet →₀ ℂ) ≃ₗ[ℂ] (EvenJet →₀ ℂ)))
    (freePhaseRepresentation (jetBaryon3 : OddJet I → ℤ))

theorem baryon_even_generator (I : Type u) (z : unitary ℂ) (k : EvenJet) :
    baryonAction I z (evenGenerator I k) = evenGenerator I k := by
  simp [baryonAction, wholeAlgebraAction, evenGenerator, polynomial_aut_one]

theorem baryon_odd_generator (I : Type u) (z : unitary ℂ) (k : OddJet I) :
    baryonAction I z (oddGenerator I k) =
      phaseCoefficient z (jetBaryon3 k) • oddGenerator I k := by
  have hs : ExteriorAlgebra.ι ℂ
      (Finsupp.single k (phaseCoefficient z (jetBaryon3 k))) =
      phaseCoefficient z (jetBaryon3 k) •
        ExteriorAlgebra.ι ℂ (Finsupp.single k (1 : ℂ)) := by
    rw [show Finsupp.single k (phaseCoefficient z (jetBaryon3 k)) =
      phaseCoefficient z (jetBaryon3 k) • Finsupp.single k (1 : ℂ) by simp, map_smul]
  simp [baryonAction, wholeAlgebraAction, oddGenerator, exterior_aut_generator,
    free_phase_single, hs, TensorProduct.tmul_smul]

theorem baryon_even_product (I : Type u) (z : unitary ℂ) (es : List EvenJet) :
    baryonAction I z (es.map (evenGenerator I)).prod =
      (es.map (evenGenerator I)).prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, baryon_even_generator, ih]

theorem baryon_odd_product (I : Type u) (z : unitary ℂ) (os : List (OddJet I)) :
    baryonAction I z (os.map (oddGenerator I)).prod =
      phaseCoefficient z (os.map jetBaryon3).sum • (os.map (oddGenerator I)).prod := by
  induction os with
  | nil => simp
  | cons o os ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul,
      baryon_odd_generator, ih, phase_coefficient_add]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]

theorem baryon_monomial (I : Type u) (z : unitary ℂ) (m : Monomial I) :
    baryonAction I z (monomialValue m) =
      phaseCoefficient z (monomialBaryon3 m) • monomialValue m := by
  simp only [monomialValue, map_mul, baryon_even_product, baryon_odd_product,
    monomialBaryon3, mul_smul_comm]

theorem neutral_monomial_all_baryon (I : Type u) (m : Monomial I)
    (h : monomialBaryon3 m = 0) (z : unitary ℂ) :
    baryonAction I z (monomialValue m) = monomialValue m := by
  rw [baryon_monomial, h, phase_coefficient_zero, one_smul]

end AASCKleinGordon.StructuralSM.OperatorCharge
