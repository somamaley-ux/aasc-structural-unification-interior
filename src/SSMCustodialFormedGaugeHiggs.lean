import SSMCustodialCouplingLimit
import SSMBosonicFormedYangMills

/-! Tcust1 assembled pointwise on the actual formed weak potential:
the existing weak Yang-Mills density plus the SAME Higgs density at the
explicit zero-hypercharge-coupling limit. The global right action leaves
the weak field literally fixed. No PDE, matter or source admission follows. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialScalar
open Matrix AASCSemanticExhaustion PhysicalOperative

def weakLimitGaugeHiggsDensity (law : LocalLaw.LocalLawParameters) (G : NativeRealMatrix)
    (p : CoordinatePoint) (A : FormedConnectionAt p) (H : Higgs) (dH : Fin 4 → Higgs) : ℝ :=
  formedYangMillsComponents law G p A 1 +
    BosonicJet.fullHiggsDensity G law.higgsLambda law.higgsV
      (coupledHiggsConnection 0 (fun i => A.weak i p) (fun i => A.abelian i p))
      (ActualGauge.higgsCoordinates H) (fun i => ActualGauge.higgsCoordinates (dH i))

theorem actual_same_formed_weak_gauge_higgs_right_invariance
    (law : LocalLaw.LocalLawParameters) (G : NativeRealMatrix)
    (p : CoordinatePoint) (A : FormedConnectionAt p) (R : SU2)
    (H : Higgs) (dH : Fin 4 → Higgs) :
    weakLimitGaugeHiggsDensity law G p A (action 1 R H)
      (fun i => action 1 R (dH i)) = weakLimitGaugeHiggsDensity law G p A H dH := by
  unfold weakLimitGaugeHiggsDensity
  rw [actual_formed_weak_limit_density]

theorem actual_weak_limit_density_has_original_weak_curvature
    (law : LocalLaw.LocalLawParameters) (G : NativeRealMatrix)
    (p : CoordinatePoint) (A : FormedConnectionAt p) (H : Higgs) (dH : Fin 4 → Higgs) :
    weakLimitGaugeHiggsDensity law G p A H dH =
      nativeRealClockVolume G * law.gaugeCoefficient 1 *
        PhysicalConnection.traceQuadratic G⁻¹
          (formedConnectionJet p A).weak +
      BosonicJet.fullHiggsDensity G law.higgsLambda law.higgsV (fun i => A.weak i p)
        (ActualGauge.higgsCoordinates H) (fun i => ActualGauge.higgsCoordinates (dH i)) := by
  rw [weakLimitGaugeHiggsDensity, actual_zero_coupling_connection]
  rfl

end AASCKleinGordon.StructuralSM.CustodialScalar
