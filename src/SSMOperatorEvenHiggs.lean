import SSMOperatorEvenProducts
import SSMBosonicHiggsPolynomialDensity

/-! Literal SAME-H kinetic and quartic-polynomial weight receiving.  The
conjugate and derivative coordinates remain independent. Source metric,
connection and coupling coefficients are retained, not numerically chosen. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace AASCKleinGordon.StructuralSM.OperatorEven
open OperatorCharge BosonicJet AASCSemanticExhaustion

-- Elaboration barriers on existing definitions only; no new opaque constants.
attribute [local irreducible] Matrix.inv evenSpan commonEvenInclude nativeRealClockVolume

theorem common_even_scalar (c : ℂ) :
    commonEvenInclude (bosonicScalar c) = MvPolynomial.C c := by
  change commonEvenInclude (algebraMap ℂ HiggsJetPolynomial c) =
    algebraMap ℂ EvenJetPolynomial c
  exact commonEvenInclude.commutes c

theorem same_higgs_value_mem (i : Fin 2) :
    commonEvenInclude (valueHiggs i) ∈ evenSpan 2 := by
  rw [valueHiggs,ChargedSM.higgs,common_even_value_generator]
  exact even_span_X _ _ (by simp [evenTwiceWeight])

theorem same_conjugate_higgs_value_mem (i : Fin 2) :
    commonEvenInclude (valueConjugateHiggs i) ∈ evenSpan 2 := by
  rw [valueConjugateHiggs,ChargedSM.conjugateHiggs,common_even_value_generator]
  exact even_span_X _ _ (by simp [evenTwiceWeight])

theorem same_higgs_derivative_mem (mu : Fin 4) (i : Fin 2) :
    commonEvenInclude (derivativeHiggs mu i) ∈ evenSpan 4 := by
  rw [derivativeHiggs,common_even_derivative_generator]
  exact even_span_X _ _ (by simp [evenTwiceWeight])

theorem same_conjugate_higgs_derivative_mem (mu : Fin 4) (i : Fin 2) :
    commonEvenInclude (derivativeConjugateHiggs mu i) ∈ evenSpan 4 := by
  rw [derivativeConjugateHiggs,common_even_derivative_generator]
  exact even_span_X _ _ (by simp [evenTwiceWeight])

theorem actual_covariant_higgs_mem (B : HiggsConnectionJet) (mu : Fin 4) (i : Fin 2) :
    commonEvenInclude (polynomialCovariantHiggs B mu i) ∈ evenSpan 4 := by
  unfold polynomialCovariantHiggs
  rw [map_add,map_sum]
  apply Submodule.add_mem (evenSpan 4) (same_higgs_derivative_mem mu i)
  apply Submodule.sum_mem
  intro k _
  rw [map_mul,common_even_scalar]
  exact even_span_C_mul _ (even_span_mono (by decide : 2 ≤ 4) (same_higgs_value_mem k))

theorem actual_covariant_conjugate_higgs_mem (B : HiggsConnectionJet) (mu : Fin 4) (i : Fin 2) :
    commonEvenInclude (polynomialCovariantConjugateHiggs B mu i) ∈ evenSpan 4 := by
  unfold polynomialCovariantConjugateHiggs
  rw [map_add,map_sum]
  apply Submodule.add_mem (evenSpan 4) (same_conjugate_higgs_derivative_mem mu i)
  apply Submodule.sum_mem
  intro k _
  rw [map_mul,common_even_scalar]
  exact even_span_C_mul _
    (even_span_mono (by decide : 2 ≤ 4) (same_conjugate_higgs_value_mem k))

theorem actual_higgs_kinetic_mem (G : NativeRealMatrix) (B : HiggsConnectionJet) :
    commonEvenInclude (polynomialHiggsKinetic G B) ∈ evenSpan 8 := by
  unfold polynomialHiggsKinetic
  simp only [map_sum,map_mul,common_even_scalar]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply even_span_C_mul
  apply Submodule.sum_mem
  intro k _
  exact even_span_mul (actual_covariant_conjugate_higgs_mem B i k)
    (actual_covariant_higgs_mem B j k)

theorem actual_higgs_potential_mem (lam v : ℝ) :
    commonEvenInclude (polynomialHiggsPotential lam v) ∈ evenSpan 8 := by
  unfold polynomialHiggsPotential
  simp only [map_mul,common_even_scalar,map_pow,map_sub,map_sum]
  apply even_span_C_mul
  have inner : (∑ k : Fin 2, commonEvenInclude (valueConjugateHiggs k) *
      commonEvenInclude (valueHiggs k)) - MvPolynomial.C ((v^2/2 : ℝ) : ℂ) ∈ evenSpan 4 := by
    apply Submodule.sub_mem
    · apply Submodule.sum_mem
      intro k _
      exact even_span_mul (same_conjugate_higgs_value_mem k) (same_higgs_value_mem k)
    · exact even_span_C _ _
  simpa only [pow_two] using even_span_mul inner inner

theorem actual_higgs_density_mem (G : NativeRealMatrix) (lam v : ℝ)
    (B : HiggsConnectionJet) :
    commonEvenInclude (polynomialHiggsDensity G lam v B) ∈ evenSpan 8 := by
  unfold polynomialHiggsDensity
  rw [map_mul,common_even_scalar,map_sub,map_neg]
  apply even_span_C_mul
  exact (evenSpan 8).sub_mem ((evenSpan 8).neg_mem (actual_higgs_kinetic_mem G B))
    (actual_higgs_potential_mem lam v)

end AASCKleinGordon.StructuralSM.OperatorEven
