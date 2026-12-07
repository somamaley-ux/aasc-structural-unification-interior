import SSMOperatorLawHiggsCoefficients
import SSMGradedGaugeDiracConvention

/-! Canonical-weight receiving for the actual charged polynomial and its
genuine h.c.  All family coefficients are retained; the only finite sums
are those in the original charged operation. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorLaw
open GradedGauge CommonBosonicJet OperatorCharge
open scoped TensorProduct
universe u

def originalLawRetract (I : Type u) : LocalJetAlgebra I →ₐ[ℂ] ChargedSM.LawAlgebra I :=
  ((fermionJetLawRetract I).restrictScalars ℂ).comp
    ((commonFermionLawRetract I).comp (commonRetract I))

theorem original_law_full_retraction (I : Type u) (x : ChargedSM.LawAlgebra I) :
    originalLawRetract I (originalLawToRaw I x) = x := by
  change fermionJetLawRetract I (commonFermionLawRetract I
    (commonRetract I (commonInclude I (commonFermionLawInclude I
      (fermionJetLawInclude I x))))) = x
  rw [common_retraction, actual_common_fermion_law_retraction, fermion_jet_law_retraction]

theorem physical_dirac_data_retained (I : Type u) [Fintype I]
    (Y : ChargedSM.YukawaParameters I) :
    physicalDiracCoefficients I (originalLawRetract I
      (originalLawToRaw I (physicalChargedLaw I Y))) = Y := by
  rw [original_law_full_retraction, physical_dirac_coefficients_recover]

theorem original_pair_image (I : Type u) (p : ChargedSM.EvenPolynomial)
    (k l : OddIndex I) :
    originalLawToRaw I (p • (ChargedPolynomial.odd ChargedSM.EvenPolynomial k *
      ChargedPolynomial.odd ChargedSM.EvenPolynomial l)) =
      (evenValueRename p ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddJet I →₀ ℂ))) *
        oddGenerator I (k,[]) * oddGenerator I (l,[]) := by
  rw [Algebra.smul_def, map_mul, map_mul, original_to_raw_coefficient,
    original_to_raw_odd, original_to_raw_odd, mul_assoc]

theorem higgs_pair_monomial_mem (I : Type u) (h : ChargedSM.EvenIndex)
    (k l : OddIndex I) :
    (evenValueRename (MvPolynomial.X h) ⊗ₜ[ℂ]
      (1 : ExteriorAlgebra ℂ (OddJet I →₀ ℂ))) *
      oddGenerator I (k,[]) * oddGenerator I (l,[]) ∈ twiceCanonicalSpan I 8 := by
  apply Submodule.subset_span
  refine ⟨⟨[(.inl h,[])],[(k,[]),(l,[])]⟩, ?_, ?_⟩
  · simp [twiceDimension, evenTwiceWeight, oddTwiceWeight]
  · simp [monomialValue, evenValueRename, evenGenerator, mul_assoc]

theorem original_linear_higgs_pair_mem (I : Type u) (p : ChargedSM.EvenPolynomial)
    (hp : p ∈ linearHiggsSpan) (k l : OddIndex I) :
    originalLawToRaw I (p • (ChargedPolynomial.odd ChargedSM.EvenPolynomial k *
      ChargedPolynomial.odd ChargedSM.EvenPolynomial l)) ∈ twiceCanonicalSpan I 8 := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨h,rfl⟩
    rw [original_pair_image]
    exact higgs_pair_monomial_mem I h k l
  | zero => simp
  | add p q _ _ hp hq =>
    simpa only [add_smul,map_add] using (twiceCanonicalSpan I 8).add_mem hp hq
  | smul c p _ hp =>
    simpa only [smul_assoc,map_smul] using (twiceCanonicalSpan I 8).smul_mem c hp

theorem actual_charged_operation_mem (I : Type u) [Fintype I]
    (Y : ChargedSM.YukawaParameters I) :
    originalLawToRaw I (ChargedSM.chargedOperation I Y) ∈ twiceCanonicalSpan I 8 := by
  classical
  unfold ChargedSM.chargedOperation ChargedPolynomial.chargedSum
  simp only [map_sum]
  apply Submodule.sum_mem
  intro l _
  apply Submodule.sum_mem
  intro r _
  exact original_linear_higgs_pair_mem I _ (actual_charged_coefficient_linear I Y l r) _ _

theorem actual_hc_charged_operation_mem (I : Type u) [Fintype I]
    (Y : ChargedSM.YukawaParameters I) :
    originalLawToRaw I (actualRetainedHc I (ChargedSM.chargedOperation I Y)) ∈
      twiceCanonicalSpan I 8 := by
  classical
  unfold ChargedSM.chargedOperation ChargedPolynomial.chargedSum
  change originalLawToRaw I (actualRetainedHcSemilinear I (∑ l, ∑ r, _)) ∈ _
  simp only [map_sum]
  apply Submodule.sum_mem
  intro l _
  apply Submodule.sum_mem
  intro r _
  change originalLawToRaw I (actualRetainedHc I (_ • (_ * _))) ∈ _
  rw [actual_retained_hc_coefficient_smul, actual_retained_hc_mul,
    actual_retained_hc_odd, actual_retained_hc_odd]
  exact original_linear_higgs_pair_mem I _
    (polynomial_hc_preserves_linear_higgs _ (actual_charged_coefficient_linear I Y l r)) _ _

theorem actual_physical_charged_law_mem (I : Type u) [Fintype I]
    (Y : ChargedSM.YukawaParameters I) :
    originalLawToRaw I (physicalChargedLaw I Y) ∈ twiceCanonicalSpan I 8 := by
  change originalLawToRaw I (_ + _) ∈ _
  rw [map_add]
  exact (twiceCanonicalSpan I 8).add_mem
    (actual_charged_operation_mem I _) (actual_hc_charged_operation_mem I _)

theorem actual_physical_charged_law_all_baryon (I : Type u) [Fintype I]
    (Y : ChargedSM.YukawaParameters I) (a : unitary ℂ) :
    baryonAction I a (originalLawToRaw I (physicalChargedLaw I Y)) =
      originalLawToRaw I (physicalChargedLaw I Y) := by
  exact dimension_four_original_gauge_invariant_selection I _
    (actual_physical_charged_law_mem I Y)
    (fun g => physical_charged_law_gauge_invariant I Y g) a

end AASCKleinGordon.StructuralSM.OperatorLaw
