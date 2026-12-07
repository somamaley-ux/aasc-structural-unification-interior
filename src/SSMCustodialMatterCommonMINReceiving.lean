import SSMCustodialMatterCommonAction
import SSMCustodialMatterMINEndpoints
import SSMCustodialWeakDensity
import SSMCustodialFormedGaugeHiggs

/-! The literal minimal fermion law is received in the SAME conservative
Higgs/fermion jet algebra. The bosonic part here is the actual inherited
numeric density; it is not called an unevaluated polynomial identity.
The full even evaluation square uses the same inverse-parameter pullback. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open GradedGauge CustodialScalar BosonicJet CommonBosonicJet PhysicalOperative AASCSemanticExhaustion
universe u
variable (I : Type u) [Fintype I]

theorem actual_MIN_common_fermion_invariance_iff
    (sigma : FermionSpinConvention) (p : AASCSemanticExhaustion.CoordinatePoint)
    (A : FormedConnectionAt p) (Y : ChargedSM.YukawaParameters I) :
    (∀ R : SU2,rightCommonAction I R
      (commonFermionLawInclude I (minimalCompletedLaw I sigma p A Y))=
        commonFermionLawInclude I (minimalCompletedLaw I sigma p A Y)) ↔
      Y.up=Y.down ∧ Y.chargedLepton=0 := by
  constructor
  · intro h
    apply (actual_MIN_completed_kinetic_law_invariance_iff I sigma p A Y).mp
    intro R
    apply actual_common_fermion_law_include_injective I
    rw [← actual_right_common_fermion_law_square]
    exact h R
  · intro h R
    rw [actual_right_common_fermion_law_square]
    rw [(actual_MIN_completed_kinetic_law_invariance_iff I sigma p A Y).mpr h R]

theorem actual_same_Higgs_MIN_common_response
    (sigma : FermionSpinConvention) (p : AASCSemanticExhaustion.CoordinatePoint)
    (A : FormedConnectionAt p) (Y : ChargedSM.YukawaParameters I)
    (hup : Y.up=Y.down) (he : Y.chargedLepton=0)
    (W : Fin 4 → TwoMatrix) (G : NativeRealMatrix) (lam v : ℝ)
    (H : Higgs) (dH : Fin 4 → Higgs)
    (hskew : ∀ mu,star (W mu)= -W mu) (htrace : ∀ mu,Matrix.trace (W mu)=0)
    (R : SU2) :
    rightCommonAction I R (commonFermionLawInclude I (minimalCompletedLaw I sigma p A Y))=
      commonFermionLawInclude I (minimalCompletedLaw I sigma p A Y) ∧
    fullHiggsDensity G lam v W (ActualGauge.higgsCoordinates (action 1 R⁻¹ H))
      (fun mu => ActualGauge.higgsCoordinates (action 1 R⁻¹ (dH mu)))=
      fullHiggsDensity G lam v W (ActualGauge.higgsCoordinates H)
        (fun mu => ActualGauge.higgsCoordinates (dH mu)) ∧
    (∀ P : HiggsJetPolynomial,
      sameJetEvaluation (realProfile H) (fun mu => realProfile (dH mu))
        (evenFirstAction (evenRightFree R) (fun _ => 0) P)=
        sameJetEvaluation (realProfile (action 1 R⁻¹ H))
          (fun mu => realProfile (action 1 R⁻¹ (dH mu))) P) := by
  refine ⟨(actual_MIN_common_fermion_invariance_iff I sigma p A Y).mpr ⟨hup,he⟩ R,?_,?_⟩
  · exact actual_weak_custodial_density_invariant W R⁻¹ G lam v H dH hskew htrace
  · exact actual_right_entire_physical_even_evaluation R H dH

theorem actual_same_formed_MIN_common_response
    (sigma : FermionSpinConvention) (law : LocalLaw.LocalLawParameters)
    (G : NativeRealMatrix) (p : AASCSemanticExhaustion.CoordinatePoint)
    (A : FormedConnectionAt p) (Y : ChargedSM.YukawaParameters I)
    (hup : Y.up=Y.down) (he : Y.chargedLepton=0)
    (H : Higgs) (dH : Fin 4 → Higgs) (R : SU2) :
    rightCommonAction I R (commonFermionLawInclude I (minimalCompletedLaw I sigma p A Y))=
      commonFermionLawInclude I (minimalCompletedLaw I sigma p A Y) ∧
    weakLimitGaugeHiggsDensity law G p A (action 1 R⁻¹ H)
      (fun mu => action 1 R⁻¹ (dH mu))=weakLimitGaugeHiggsDensity law G p A H dH := by
  exact ⟨(actual_MIN_common_fermion_invariance_iff I sigma p A Y).mpr ⟨hup,he⟩ R,
    actual_same_formed_weak_gauge_higgs_right_invariance law G p A R⁻¹ H dH⟩

end AASCKleinGordon.StructuralSM.CustodialMatter
