import SSMOperatorEvenHiggs
import SSMOperatorLawSameEHDensity
import SSMOperatorLawChargedFiltration
import SSMCommonBosonicDensityCombinedLaw

/-! Actual common local-law filtration receiving at fixed source operands.
The YM contribution here is the existing declared scalar reader. A literal
raw F² lift/evaluation is a separate proof, not silently assigned weight0
as a universal field-operator statement. No odd generator is evaluated. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace AASCKleinGordon.StructuralSM.OperatorEven
open OperatorCharge OperatorLaw BosonicJet CommonBosonicJet CommonBosonicDensity
open GradedGauge AASCSemanticExhaustion
open scoped TensorProduct
universe u
attribute [local irreducible] Matrix.inv evenSpan commonEvenInclude nativeRealClockVolume

theorem common_higgs_raw_square (I : Type u) (P : HiggsJetPolynomial) :
    commonInclude I (commonHiggsCoefficient I P) = evenToRaw I (commonEvenInclude P) := by
  simp [commonHiggsCoefficient,commonInclude,evenToRaw]

theorem common_higgs_raw_mem (I : Type u) (P : HiggsJetPolynomial)
    (hp : commonEvenInclude P ∈ evenSpan 8) :
    commonInclude I (commonHiggsCoefficient I P) ∈ twiceCanonicalSpan I 8 := by
  rw [common_higgs_raw_square]
  exact even_span_raw_mem I hp

variable (a : Parameters) (s : ℝ) (Ω : TopologicalSpace.Opens CoordinatePoint)
  (n : ℕ) (I : Type) [Fintype I] [DecidableEq I]

theorem actual_same_eh_bosonic_polynomial_mem (law : LocalLaw.LocalLawParameters)
    (x : SameEHSource a s Ω n I) :
    commonEvenInclude (sameEHBosonicPolynomial a s Ω n I law x) ∈ evenSpan 8 := by
  unfold sameEHBosonicPolynomial
  rw [map_add,common_even_scalar]
  exact (evenSpan 8).add_mem (actual_higgs_density_mem _ _ _ _) (even_span_C _ _)

theorem actual_same_eh_common_bosonic_mem (law : LocalLaw.LocalLawParameters)
    (x : SameEHSource a s Ω n I) :
    commonInclude I (commonSameEHBosonicLaw a s Ω n I law x) ∈
      twiceCanonicalSpan I 8 := by
  exact common_higgs_raw_mem I _ (actual_same_eh_bosonic_polynomial_mem a s Ω n I law x)

theorem actual_same_eh_fermion_polynomial_mem (x : SameEHSource a s Ω n I) :
    fermionLawToRaw I (sameEHFermionPolynomial a s Ω n I x) ∈
      twiceCanonicalSpan I 8 := by
  unfold sameEHFermionPolynomial
  rw [map_add,map_smul]
  apply (twiceCanonicalSpan I 8).add_mem
  · exact actual_same_eh_fermion_density_mem I _ _ _ _
  · exact (twiceCanonicalSpan I 8).smul_mem _
      (actual_physical_charged_law_mem I _)

theorem actual_same_eh_common_local_law_mem (law : LocalLaw.LocalLawParameters)
    (x : SameEHSource a s Ω n I) :
    commonInclude I (commonSameEHLocalLaw a s Ω n I law x) ∈
      twiceCanonicalSpan I 8 := by
  unfold commonSameEHLocalLaw
  rw [map_add]
  exact (twiceCanonicalSpan I 8).add_mem
    (actual_same_eh_common_bosonic_mem a s Ω n I law x)
    (actual_same_eh_fermion_polynomial_mem a s Ω n I x)

end AASCKleinGordon.StructuralSM.OperatorEven
