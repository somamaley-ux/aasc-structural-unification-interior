import SSMCommonBosonicDensityPolynomialCovariance
import SSMBosonicSameEHSource

/-! Actual formed functions occupy the proved free-polynomial law.
The SAME original EH metric and declared YM coefficient readouts are
retained. No desired covariance equation is an input. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CommonBosonicDensity
open BosonicJet GradedGauge AASCSemanticExhaustion PhysicalConnection PhysicalOperative CommonBosonicJet
open scoped TensorProduct

theorem actual_formed_polynomial_higgs_density_covariance (G : NativeRealMatrix) (lam v : ℝ)
    (p : CoordinatePoint) (A : FormedConnectionAt p) (g : GlobalPhysicalGaugeFunction) :
    physicalEvenFirstAction (g.value p) (formedHiggsVelocity p g)
      (polynomialHiggsDensity G lam v
        (formedRawHiggsConnection p (transformedFormedConnection p A g))) =
      polynomialHiggsDensity G lam v (formedRawHiggsConnection p A) := by
  have hb : formedRawHiggsConnection p (transformedFormedConnection p A g) =
      imageHiggsConnection (g.value p) (formedHiggsVelocity p g) (formedRawHiggsConnection p A) := by
    funext mu
    exact actual_formed_raw_higgs_connection_image p A g mu
  rw [hb]
  exact actual_full_polynomial_higgs_density_covariance _ _ _ _ _ _

theorem actual_even_action_fixes_bosonic_scalar (g : ActualGauge.SMGroup)
    (V : HiggsConnectionJet) (c : ℂ) :
    physicalEvenFirstAction g V (bosonicScalar c) = bosonicScalar c := by
  change physicalEvenFirstAction g V (algebraMap ℂ HiggsJetPolynomial c) =
    algebraMap ℂ HiggsJetPolynomial c
  exact (physicalEvenFirstAction g V).commutes c

variable (a : Parameters) (s : ℝ) (Ω : TopologicalSpace.Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def sameEHBosonicPolynomial (law : LocalLaw.LocalLawParameters)
    (x : SameEHSource a s Ω n I) : HiggsJetPolynomial :=
  polynomialHiggsDensity (sameEHMetric a s Ω n I x) law.higgsLambda law.higgsV
    (formedRawHiggsConnection x.point x.connection) +
  bosonicScalar ((∑ k, sameEHYangMillsDensities a s Ω n I law x k) : ℂ)

def commonSameEHBosonicLaw (law : LocalLaw.LocalLawParameters)
    (x : SameEHSource a s Ω n I) : CommonJetLaw I :=
  commonHiggsCoefficient I (sameEHBosonicPolynomial a s Ω n I law x)

theorem actual_same_eh_bosonic_polynomial_covariance (law : LocalLaw.LocalLawParameters)
    (g : GlobalPhysicalGaugeFunction) (x : SameEHSource a s Ω n I) :
    physicalEvenFirstAction (g.value x.point) (formedHiggsVelocity x.point g)
      (sameEHBosonicPolynomial a s Ω n I law (changeBosonicSource a s Ω n I g x)) =
        sameEHBosonicPolynomial a s Ω n I law x := by
  change physicalEvenFirstAction (g.value x.point) (formedHiggsVelocity x.point g)
    (polynomialHiggsDensity (sameEHMetric a s Ω n I x) law.higgsLambda law.higgsV
      (formedRawHiggsConnection x.point (transformedFormedConnection x.point x.connection g)) +
      bosonicScalar ((∑ k, sameEHYangMillsDensities a s Ω n I law
        (changeBosonicSource a s Ω n I g x) k) : ℂ)) = _
  rw [map_add, actual_formed_polynomial_higgs_density_covariance,
    actual_same_eh_yang_mills_densities_invariant, actual_even_action_fixes_bosonic_scalar]
  rfl

theorem actual_same_eh_common_bosonic_law_covariance (law : LocalLaw.LocalLawParameters)
    (g : GlobalPhysicalGaugeFunction) (x : SameEHSource a s Ω n I) :
    commonSmoothAction I x.point g
      (commonSameEHBosonicLaw a s Ω n I law (changeBosonicSource a s Ω n I g x)) =
        commonSameEHBosonicLaw a s Ω n I law x := by
  unfold commonSameEHBosonicLaw
  rw [actual_common_smooth_higgs_coefficient_square]
  change commonHiggsCoefficient I (physicalEvenFirstAction (g.value x.point)
    (formedHiggsVelocity x.point g)
    (sameEHBosonicPolynomial a s Ω n I law (changeBosonicSource a s Ω n I g x))) = _
  rw [actual_same_eh_bosonic_polynomial_covariance]

theorem actual_same_eh_bosonic_polynomial_readback (law : LocalLaw.LocalLawParameters)
    (x : SameEHSource a s Ω n I) :
    (formedHiggsEvaluation x.point x.higgs (sameEHBosonicPolynomial a s Ω n I law x)).re =
      sameEHBosonicDensity a s Ω n I law x := by
  change (bosonicJetEvaluation (x.higgs.value x.point) (star (x.higgs.value x.point))
    (formedHiggsFirstJet x.point x.higgs) (star (formedHiggsFirstJet x.point x.higgs))
    (polynomialHiggsDensity (sameEHMetric a s Ω n I x) law.higgsLambda law.higgsV
      (formedRawHiggsConnection x.point x.connection) +
      bosonicScalar ((∑ k, sameEHYangMillsDensities a s Ω n I law x k) : ℂ))).re = _
  rw [map_add, bosonic_evaluation_scalar, Complex.add_re,
    actual_same_old_higgs_density_polynomial_readback]
  rfl

end AASCKleinGordon.StructuralSM.CommonBosonicDensity
