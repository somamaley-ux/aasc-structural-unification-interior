import SSMCustodialScalarDensity
import SSMBosonicHiggsKinetic

/-! Exact scalar/zero-connection restriction of the accepted current
bosonic density on the SAME old H, metric operand and potential. Right-SU2
invariance is supplied by the new real action proof, not the old SM-only law. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialScalar
open Matrix AASCSemanticExhaustion

theorem scalarPair_is_actual_current_pair (H K : Higgs) :
    BosonicJet.higgsPair (ActualGauge.higgsCoordinates H) (ActualGauge.higgsCoordinates K) =
      scalarPair H K := by
  rw [BosonicJet.higgs_pair_old_doublet]
  simp [ActualGauge.higgsCoordinates,RetainedSource.realHermitianPair,scalarPair,
    Complex.mul_re]
  ring

theorem actual_current_zero_connection_kinetic_square
    (G : NativeRealMatrix) (H : Higgs) (dH : Fin 4 → Higgs) :
    BosonicJet.fullHiggsKinetic G 0 (ActualGauge.higgsCoordinates H)
      (fun i => ActualGauge.higgsCoordinates (dH i)) = ordinaryKinetic (fun i j => G⁻¹ i j) dH := by
  simp only [BosonicJet.fullHiggsKinetic,BosonicJet.covariantHiggsJet,Pi.zero_apply,
    Matrix.zero_mulVec,add_zero,scalarPair_is_actual_current_pair,ordinaryKinetic]

theorem actual_current_zero_connection_density_square
    (G : NativeRealMatrix) (lam v : ℝ) (H : Higgs) (dH : Fin 4 → Higgs) :
    BosonicJet.fullHiggsDensity G lam v 0 (ActualGauge.higgsCoordinates H)
      (fun i => ActualGauge.higgsCoordinates (dH i)) =
      nativeRealClockVolume G*ordinaryScalarDensity (fun i j => G⁻¹ i j) lam v H dH := by
  rw [BosonicJet.fullHiggsDensity,actual_current_zero_connection_kinetic_square]
  rfl

theorem actual_same_current_scalar_custodial_invariance
    (L R : SU2) (G : NativeRealMatrix) (lam v : ℝ) (H : Higgs) (dH : Fin 4 → Higgs) :
    BosonicJet.fullHiggsDensity G lam v 0 (ActualGauge.higgsCoordinates (action L R H))
      (fun i => ActualGauge.higgsCoordinates (action L R (dH i))) =
      BosonicJet.fullHiggsDensity G lam v 0 (ActualGauge.higgsCoordinates H)
        (fun i => ActualGauge.higgsCoordinates (dH i)) := by
  rw [actual_current_zero_connection_density_square,actual_current_zero_connection_density_square,
    actual_ordinary_scalar_density_invariant]

end AASCKleinGordon.StructuralSM.CustodialScalar
