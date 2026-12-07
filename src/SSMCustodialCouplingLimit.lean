import SSMCustodialWeakDensity

/-! The explicit C02 gauge-Higgs limit parameter, not an invalid update of
positive LocalLawParameters. The original phase field is coupling weighted
before it enters the SAME current covariant density. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialScalar
open Matrix AASCSemanticExhaustion

def coupledHiggsConnection (gprime : ℝ) (W : Fin 4 → TwoMatrix) (b : Fin 4 → ℂ) :
    BosonicJet.HiggsConnectionJet :=
  fun i => BosonicJet.rawHiggsConnection (W i) ((gprime : ℂ)*b i)

theorem actual_zero_coupling_connection (W : Fin 4 → TwoMatrix) (b : Fin 4 → ℂ) :
    coupledHiggsConnection 0 W b = W := by
  funext i
  simp [coupledHiggsConnection, BosonicJet.rawHiggsConnection]

theorem actual_unit_coupling_current_connection (W : Fin 4 → TwoMatrix) (b : Fin 4 → ℂ) :
    coupledHiggsConnection 1 W b = fun i => BosonicJet.rawHiggsConnection (W i) (b i) := by
  funext i
  simp [coupledHiggsConnection]

theorem actual_formed_original_at_unit_coupling
    (p : CoordinatePoint) (A : PhysicalOperative.FormedConnectionAt p) :
    coupledHiggsConnection 1 (fun i => A.weak i p) (fun i => A.abelian i p) =
      BosonicJet.formedRawHiggsConnection p A := by
  rw [actual_unit_coupling_current_connection]
  rfl

theorem actual_zero_gprime_same_current_density
    (W : Fin 4 → TwoMatrix) (b : Fin 4 → ℂ) (R : SU2) (G : NativeRealMatrix)
    (lam v : ℝ) (H : Higgs) (dH : Fin 4 → Higgs)
    (hskew : ∀ i, star (W i) = -W i) (htrace : ∀ i, Matrix.trace (W i) = 0) :
    BosonicJet.fullHiggsDensity G lam v (coupledHiggsConnection 0 W b)
      (ActualGauge.higgsCoordinates (action 1 R H))
      (fun i => ActualGauge.higgsCoordinates (action 1 R (dH i))) =
      BosonicJet.fullHiggsDensity G lam v (coupledHiggsConnection 0 W b)
        (ActualGauge.higgsCoordinates H) (fun i => ActualGauge.higgsCoordinates (dH i)) := by
  rw [actual_zero_coupling_connection]
  exact actual_weak_custodial_density_invariant W R G lam v H dH hskew htrace

theorem actual_formed_weak_limit_density
    (p : CoordinatePoint) (A : PhysicalOperative.FormedConnectionAt p)
    (R : SU2) (G : NativeRealMatrix) (lam v : ℝ)
    (H : Higgs) (dH : Fin 4 → Higgs) :
    BosonicJet.fullHiggsDensity G lam v
      (coupledHiggsConnection 0 (fun i => A.weak i p) (fun i => A.abelian i p))
      (ActualGauge.higgsCoordinates (action 1 R H))
      (fun i => ActualGauge.higgsCoordinates (action 1 R (dH i))) =
      BosonicJet.fullHiggsDensity G lam v
        (coupledHiggsConnection 0 (fun i => A.weak i p) (fun i => A.abelian i p))
        (ActualGauge.higgsCoordinates H) (fun i => ActualGauge.higgsCoordinates (dH i)) :=
  actual_zero_gprime_same_current_density _ _ R G lam v H dH
    (fun i => A.weakSkew i p) (fun i => A.weakTrace i p)

end AASCKleinGordon.StructuralSM.CustodialScalar
