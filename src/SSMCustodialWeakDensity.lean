import SSMCustodialWeakConnection

/-! The SAME current Higgs kinetic/density at a general weak connection,
with zero coupling-weighted hypercharge. This is Tcust1, not a matter or
quantum-source classification. The connection need not vanish. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialScalar
open Matrix AASCSemanticExhaustion

theorem actual_same_weak_covariant_pair (W Z : TwoMatrix) (H dH eH : Higgs) :
    BosonicJet.higgsPair
      (ActualGauge.higgsCoordinates dH + W.mulVec (ActualGauge.higgsCoordinates H))
      (ActualGauge.higgsCoordinates eH + Z.mulVec (ActualGauge.higgsCoordinates H)) =
      scalarPair (weakCovariant W H dH) (weakCovariant Z H eH) := by
  rw [← actual_weak_covariant_current_square, ← actual_weak_covariant_current_square,
    scalarPair_is_actual_current_pair]

theorem actual_weak_custodial_kinetic_invariant
    (W : Fin 4 → TwoMatrix) (R : SU2) (G : NativeRealMatrix)
    (H : Higgs) (dH : Fin 4 → Higgs)
    (hskew : ∀ i, star (W i) = -W i) (htrace : ∀ i, Matrix.trace (W i) = 0) :
    BosonicJet.fullHiggsKinetic G W (ActualGauge.higgsCoordinates (action 1 R H))
      (fun i => ActualGauge.higgsCoordinates (action 1 R (dH i))) =
      BosonicJet.fullHiggsKinetic G W (ActualGauge.higgsCoordinates H)
        (fun i => ActualGauge.higgsCoordinates (dH i)) := by
  unfold BosonicJet.fullHiggsKinetic BosonicJet.covariantHiggsJet
  simp_rw [actual_same_weak_covariant_pair,
    actual_weak_right_covariance _ _ _ _ (hskew _) (htrace _), action_scalarPair]

theorem actual_weak_custodial_density_invariant
    (W : Fin 4 → TwoMatrix) (R : SU2) (G : NativeRealMatrix) (lam v : ℝ)
    (H : Higgs) (dH : Fin 4 → Higgs)
    (hskew : ∀ i, star (W i) = -W i) (htrace : ∀ i, Matrix.trace (W i) = 0) :
    BosonicJet.fullHiggsDensity G lam v W (ActualGauge.higgsCoordinates (action 1 R H))
      (fun i => ActualGauge.higgsCoordinates (action 1 R (dH i))) =
      BosonicJet.fullHiggsDensity G lam v W (ActualGauge.higgsCoordinates H)
        (fun i => ActualGauge.higgsCoordinates (dH i)) := by
  unfold BosonicJet.fullHiggsDensity
  rw [actual_weak_custodial_kinetic_invariant W R G H dH hskew htrace]
  change _ * (-_ - LocalLaw.Higgs.potential lam v (action 1 R H)) =
    _ * (-_ - LocalLaw.Higgs.potential lam v H)
  rw [action_old_potential]

end AASCKleinGordon.StructuralSM.CustodialScalar
