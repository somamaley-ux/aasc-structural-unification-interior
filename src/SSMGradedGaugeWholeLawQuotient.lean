import SSMGradedGaugeWholeKernel
import SSMGradedGaugeRealLaw

/-! H.c. and both real law branches on every declared central subquotient
contained in the computed common kernel. The chosen subgroup remains an
explicit source branch; this does not select a preferred global form. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open ActualGauge
universe u
variable (I : Type u) [Fintype I]

theorem chosen_central_hc_commutes (N : Subgroup SMGroup) [N.Normal]
    (hN : N≤smCommonKernel) (g : SMGroup ⧸ N) (x : ChargedSM.LawAlgebra I) :
    actualRetainedHc I (chosenCentralRetainedLawAction I N hN g x)=
      chosenCentralRetainedLawAction I N hN g (actualRetainedHc I x) := by
  refine QuotientGroup.induction_on g ?_
  intro k
  rw [chosen_central_retained_action_square]
  exact actual_retained_hc_gauge_commutes I k x

theorem chosen_central_real_charged_invariant (N : Subgroup SMGroup) [N.Normal]
    (hN : N≤smCommonKernel) (g : SMGroup ⧸ N) (Y : ChargedSM.YukawaParameters I) :
    chosenCentralRetainedLawAction I N hN g (realChargedOperation I Y)=realChargedOperation I Y := by
  refine QuotientGroup.induction_on g ?_
  intro k
  rw [chosen_central_retained_action_square]
  exact actual_real_charged_invariant I Y k

theorem chosen_central_real_D5_invariant (N : Subgroup SMGroup) [N.Normal]
    (hN : N≤smCommonKernel) (g : SMGroup ⧸ N) (Y : ChargedSM.YukawaParameters I)
    (κ : I → I → ℂ) :
    chosenCentralRetainedLawAction I N hN g (realChargedWithD5Operation I Y κ)=
      realChargedWithD5Operation I Y κ := by
  refine QuotientGroup.induction_on g ?_
  intro k
  rw [chosen_central_retained_action_square]
  exact actual_real_charged_D5_invariant I Y κ k

end AASCKleinGordon.StructuralSM.GradedGauge
