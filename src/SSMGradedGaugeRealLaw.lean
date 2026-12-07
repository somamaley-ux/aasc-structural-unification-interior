import SSMGradedGaugePhysicalHc
import SSMGradedGaugeNeutralGeneration
import SSMGradedGaugeScalarTensor

/-! Real charged branch and its separate same-field D5 extension. H.c. is
the actual conjugate-linear reversal on independent slots. Complex Yukawa
data are retained in the original monomials, not replaced by real parts. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u)

def realLawCompletion (x : ChargedSM.LawAlgebra I) : ChargedSM.LawAlgebra I :=
  x+actualRetainedHc I x

theorem real_law_completion_self_conjugate (x : ChargedSM.LawAlgebra I) :
    actualRetainedHc I (realLawCompletion I x)=realLawCompletion I x := by
  rw [realLawCompletion,actual_retained_hc_add,(actual_retained_hc_involutive I) x]
  exact add_comm _ _

theorem real_law_completion_gauge_invariant [Fintype I] (g : ActualGauge.SMGroup)
    (x : ChargedSM.LawAlgebra I) (hx : actualRetainedLawAction I g x=x) :
    actualRetainedLawAction I g (realLawCompletion I x)=realLawCompletion I x := by
  rw [realLawCompletion,map_add,← actual_retained_hc_gauge_commutes,hx]

variable [Fintype I]

def realChargedOperation (Y : ChargedSM.YukawaParameters I) : ChargedSM.LawAlgebra I :=
  realLawCompletion I (ChargedSM.chargedOperation I Y)

theorem actual_real_charged_invariant (Y : ChargedSM.YukawaParameters I)
    (g : ActualGauge.SMGroup) :
    actualRetainedLawAction I g (realChargedOperation I Y)=realChargedOperation I Y :=
  real_law_completion_gauge_invariant I g _ (actual_retained_charged_polynomial_invariant I Y g)

theorem actual_real_charged_self_conjugate (Y : ChargedSM.YukawaParameters I) :
    actualRetainedHc I (realChargedOperation I Y)=realChargedOperation I Y :=
  real_law_completion_self_conjugate I _

def realNeutralWeinbergOperation (κ : I → I → ℂ) : ChargedSM.LawAlgebra I :=
  realLawCompletion I (neutralWeinbergOperation I κ)

theorem actual_real_neutral_invariant (κ : I → I → ℂ) (g : ActualGauge.SMGroup) :
    actualRetainedLawAction I g (realNeutralWeinbergOperation I κ)=
      realNeutralWeinbergOperation I κ :=
  real_law_completion_gauge_invariant I g _ (actual_neutral_weinberg_invariant I κ g)

theorem actual_real_neutral_self_conjugate (κ : I → I → ℂ) :
    actualRetainedHc I (realNeutralWeinbergOperation I κ)=realNeutralWeinbergOperation I κ :=
  real_law_completion_self_conjugate I _

def realChargedWithD5Operation (Y : ChargedSM.YukawaParameters I) (κ : I → I → ℂ) :
    ChargedSM.LawAlgebra I := realChargedOperation I Y+realNeutralWeinbergOperation I κ

theorem actual_real_charged_D5_invariant (Y : ChargedSM.YukawaParameters I)
    (κ : I → I → ℂ) (g : ActualGauge.SMGroup) :
    actualRetainedLawAction I g (realChargedWithD5Operation I Y κ)=
      realChargedWithD5Operation I Y κ := by
  simp only [realChargedWithD5Operation,map_add,actual_real_charged_invariant,
    actual_real_neutral_invariant]

end AASCKleinGordon.StructuralSM.GradedGauge
