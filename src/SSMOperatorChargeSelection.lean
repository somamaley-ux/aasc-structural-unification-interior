import SSMOperatorChargeAverage
import SSMOperatorChargeCenter
import SSMOperatorChargeCommonCenter

/-! The first bounded original necessary-selection specialization.
The antecedents are actual raw canonical-dimension membership and actual
pure-color-center invariance. Center invariance is NOT sufficient for full
gauge/Lorentz invariance. Complete contractions, physical IBP/EOM/Fierz quotient
reception and seven-class/operator-basis exhaustion remain separate duties. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorCharge
open ActualGauge GradedGauge CommonBosonicJet
universe u

theorem dimension_four_actual_center_selection (I : Type u) [Fintype I]
    (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) (hne : (z : ℂ) ≠ 1)
    (p : LocalJetAlgebra I) (hp : p ∈ twiceCanonicalSpan I 8)
    (hc : actualColorCenterAction I z hz p = p) (a : unitary ℂ) :
    baryonAction I a p = p := by
  have hi : baryonAction I z⁻¹ p = p := by
    simpa only [actual_center_is_inverse_baryon] using hc
  have h := baryon_fixed_of_inverse_fixed I z p hi
  exact dimension_four_phase_fixed_all_baryon I z hz hne p hp h a

/-- A concrete actual SU3 center generator makes the receiver nonvacuous;
the conclusion is independent of a preferred physical scale/metric/state. -/
theorem dimension_four_canonical_center_selection (I : Type u) [Fintype I]
    (p : LocalJetAlgebra I) (hp : p ∈ twiceCanonicalSpan I 8)
    (hc : actualColorCenterAction I canonicalColorPhase canonical_color_phase_cube p = p)
    (a : unitary ℂ) : baryonAction I a p = p :=
  dimension_four_actual_center_selection I canonicalColorPhase canonical_color_phase_cube
    canonical_color_phase_nontrivial p hp hc a

theorem dimension_four_nonzero_center_monomial_neutral (I : Type u) [Fintype I]
    (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) (hne : (z : ℂ) ≠ 1)
    (m : Monomial I) (hd : twiceDimension m ≤ 8) (hm : monomialValue m ≠ 0)
    (hc : actualColorCenterAction I z hz (monomialValue m) = monomialValue m) :
    monomialBaryon3 m = 0 := by
  by_contra hq
  have hi : baryonAction I z⁻¹ (monomialValue m) = monomialValue m := by
    simpa only [actual_center_is_inverse_baryon] using hc
  have h := baryon_fixed_of_inverse_fixed I z (monomialValue m) hi
  rw [baryon_monomial] at h
  have hs : (phaseCoefficient z (monomialBaryon3 m)-1) • monomialValue m = 0 := by
    calc
      _ = phaseCoefficient z (monomialBaryon3 m) • monomialValue m -
          (1 : ℂ) • monomialValue m :=
        sub_smul (phaseCoefficient z (monomialBaryon3 m)) (1 : ℂ) (monomialValue m)
      _ = 0 := by rw [one_smul, h, sub_self]
  have bounds := dimension_four_baryon_bound m hd
  have hn := small_phase_nontrivial z hz hne (monomialBaryon3 m) bounds.1 bounds.2 hq
  rcases smul_eq_zero.mp hs with hscalar | hzero
  · exact hn (sub_eq_zero.mp hscalar)
  · exact hm hzero

/-- The existing whole field-law action supplies the necessary center
condition through the proved conservative action square. Dimension is still
an explicit raw-filtration qualification; no IBP/EOM representative is chosen. -/
theorem dimension_four_original_gauge_invariant_selection (I : Type u) [Fintype I]
    (x : ChargedSM.LawAlgebra I)
    (hd : commonInclude I (commonFermionLawInclude I (fermionJetLawInclude I x)) ∈
      twiceCanonicalSpan I 8)
    (hg : ∀ g : SMGroup, actualRetainedLawAction I g x = x) (a : unitary ℂ) :
    baryonAction I a (commonInclude I (commonFermionLawInclude I (fermionJetLawInclude I x))) =
      commonInclude I (commonFermionLawInclude I (fermionJetLawInclude I x)) := by
  apply dimension_four_canonical_center_selection I _ hd ?_ a
  rw [actual_center_original_law_square,
    hg (pureColorCenter canonicalColorPhase canonical_color_phase_cube)]

end AASCKleinGordon.StructuralSM.OperatorCharge
