import SSMOperatorChargePhase
import SSMOperatorChargeCyclic

/-! Whole-polynomial selection by an ACTUAL three-element average.
The proof uses the previously derived all-monomial character formula and
dimension bound, then the universal linear span property. No exterior basis,
neutral decomposition or complete invariant classification is assumed. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorCharge
universe u

def centerAverage (I : Type u) (z : unitary ℂ) :
    LocalJetAlgebra I →ₗ[ℂ] LocalJetAlgebra I :=
  (3 : ℂ)⁻¹ • (LinearMap.id + (baryonAction I z).toLinearMap +
    (baryonAction I z).toLinearMap.comp (baryonAction I z).toLinearMap)

theorem center_average_of_fixed (I : Type u) (z : unitary ℂ)
    (p : LocalJetAlgebra I) (h : baryonAction I z p = p) : centerAverage I z p = p := by
  change (3 : ℂ)⁻¹ • (p + baryonAction I z p +
    baryonAction I z (baryonAction I z p)) = p
  rw [h, h]
  have ht : p+p+p = (3 : ℂ) • p := by
    calc
      p+p+p = ((1 : ℂ)+1+1) • p := by simp only [add_smul, one_smul]
      _ = (3 : ℂ) • p := by norm_num
  rw [ht, smul_smul]
  norm_num

theorem center_average_monomial (I : Type u) (z : unitary ℂ) (m : Monomial I) :
    centerAverage I z (monomialValue m) =
      ((3 : ℂ)⁻¹ * (1 + phaseCoefficient z (monomialBaryon3 m) +
        (phaseCoefficient z (monomialBaryon3 m))^2)) • monomialValue m := by
  change (3 : ℂ)⁻¹ • (monomialValue m + baryonAction I z (monomialValue m) +
    baryonAction I z (baryonAction I z (monomialValue m))) = _
  rw [baryon_monomial, map_smul, baryon_monomial]
  simp only [smul_add, smul_smul, mul_add, mul_one, add_smul, pow_two]

theorem dimension_four_averaged_monomial_fixed (I : Type u) (z : unitary ℂ)
    (hz : (z : ℂ)^3 = 1) (hne : (z : ℂ) ≠ 1)
    (m : Monomial I) (hd : twiceDimension m ≤ 8) (a : unitary ℂ) :
    baryonAction I a (centerAverage I z (monomialValue m)) =
      centerAverage I z (monomialValue m) := by
  have bounds := dimension_four_baryon_bound m hd
  by_cases hq : monomialBaryon3 m = 0
  · have havg : centerAverage I z (monomialValue m) = monomialValue m := by
      rw [center_average_monomial, hq, phase_coefficient_zero]
      norm_num
    rw [havg]
    exact neutral_monomial_all_baryon I m hq a
  · have havg : centerAverage I z (monomialValue m) = 0 := by
      rw [center_average_monomial,
        small_nonzero_phase_average_zero z hz hne (monomialBaryon3 m) bounds.1 bounds.2 hq]
      simp
    rw [havg, map_zero]

theorem dimension_four_averaged_span_fixed (I : Type u) (z : unitary ℂ)
    (hz : (z : ℂ)^3 = 1) (hne : (z : ℂ) ≠ 1)
    (p : LocalJetAlgebra I) (hp : p ∈ twiceCanonicalSpan I 8) (a : unitary ℂ) :
    baryonAction I a (centerAverage I z p) = centerAverage I z p := by
  let L : LocalJetAlgebra I →ₗ[ℂ] LocalJetAlgebra I :=
    (baryonAction I a).toLinearMap.comp (centerAverage I z) - centerAverage I z
  have hk : twiceCanonicalSpan I 8 ≤ LinearMap.ker L := by
    unfold twiceCanonicalSpan
    apply Submodule.span_le.mpr
    rintro q ⟨m, hd, rfl⟩
    change L (monomialValue m) = 0
    exact sub_eq_zero.mpr (dimension_four_averaged_monomial_fixed I z hz hne m hd a)
  have hl : L p = 0 := hk hp
  exact sub_eq_zero.mp hl

/-- This receives an actual single center-phase equality, not a neutral
decomposition, a classified invariant basis, or the desired conclusion. -/
theorem dimension_four_phase_fixed_all_baryon (I : Type u) (z : unitary ℂ)
    (hz : (z : ℂ)^3 = 1) (hne : (z : ℂ) ≠ 1)
    (p : LocalJetAlgebra I) (hp : p ∈ twiceCanonicalSpan I 8)
    (h : baryonAction I z p = p) (a : unitary ℂ) : baryonAction I a p = p := by
  have havg := center_average_of_fixed I z p h
  have ha := dimension_four_averaged_span_fixed I z hz hne p hp a
  simpa only [havg] using ha

end AASCKleinGordon.StructuralSM.OperatorCharge
