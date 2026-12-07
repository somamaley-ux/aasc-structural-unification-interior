import SSMPhysicalOperativeFunctionFormation
import SSMPhysicalSameEHCurvatureReadout

/-! Three individual declared-coefficient trace densities, evaluated on
actual formed potentials and the SAME original EH metric. No normalized YM
action, Euler equation or original admission is asserted. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.RetainedSource

def formedYangMillsComponents (law : LocalLaw.LocalLawParameters)
    (G : NativeRealMatrix) (p : CoordinatePoint) (A : FormedConnectionAt p) : Fin 3 → ℝ :=
  ![nativeRealClockVolume G * law.gaugeCoefficient 0 * traceQuadratic G⁻¹ (formedConnectionJet p A).color,
    nativeRealClockVolume G * law.gaugeCoefficient 1 * traceQuadratic G⁻¹ (formedConnectionJet p A).weak,
    nativeRealClockVolume G * law.gaugeCoefficient 2 * abelianQuadratic G⁻¹ (formedConnectionJet p A).abelian]

theorem actual_formed_yang_mills_components_invariant (law : LocalLaw.LocalLawParameters)
    (G : NativeRealMatrix) (p : CoordinatePoint) (A : FormedConnectionAt p)
    (g : GlobalPhysicalGaugeFunction) :
    formedYangMillsComponents law G p (transformedFormedConnection p A g) =
      formedYangMillsComponents law G p A := by
  unfold formedYangMillsComponents
  rw [actual_formed_transformation_jet]
  simp only [transformSMConnection, actual_trace_quadratic_invariant,
    actual_abelian_quadratic_invariant]

theorem actual_three_coefficients_positive (law : LocalLaw.LocalLawParameters) :
    ∀ i : Fin 3, 0 < law.gaugeCoefficient i := law.gaugeCoefficient_pos

theorem actual_three_densities_sum (law : LocalLaw.LocalLawParameters)
    (G : NativeRealMatrix) (p : CoordinatePoint) (A : FormedConnectionAt p) :
    (∑ i : Fin 3, formedYangMillsComponents law G p A i) =
      metricCurvatureReadout law.gaugeCoefficient G (formedConnectionJet p A) := by
  simp [formedYangMillsComponents, Fin.sum_univ_succ, metricCurvatureReadout, smQuadraticReadout]
  ring

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def sameEHFormedYangMills (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (p : CoordinatePoint) (A : FormedConnectionAt p) : Fin 3 → ℝ :=
  formedYangMillsComponents law (currentMetric a s Ω n I (neutralToRaw a s Ω n I x) p) p A

theorem actual_three_densities_same_eh_operand (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (p : CoordinatePoint) (A : FormedConnectionAt p) :
    sameEHFormedYangMills a s Ω n I law x p A =
      formedYangMillsComponents law (originalEHActMetric x.old.data.metric.val p) p A := rfl

theorem actual_same_eh_formed_yang_mills_gauge_invariant (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (p : CoordinatePoint) (A : FormedConnectionAt p)
    (g : GlobalPhysicalGaugeFunction) :
    sameEHFormedYangMills a s Ω n I law x p (transformedFormedConnection p A g) =
      sameEHFormedYangMills a s Ω n I law x p A :=
  actual_formed_yang_mills_components_invariant law _ p A g

theorem actual_same_eh_three_density_sum (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (p : CoordinatePoint) (A : FormedConnectionAt p) :
    (∑ i : Fin 3, sameEHFormedYangMills a s Ω n I law x p A i) =
      sourceCurvatureReadout a s Ω n I law x p (formedConnectionJet p A) :=
  actual_three_densities_sum law _ p A

end AASCKleinGordon.StructuralSM.PhysicalOperative
