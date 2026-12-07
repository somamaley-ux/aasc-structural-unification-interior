import SSMActualSourceFieldLaws
import SSMActualLawCentralDivisor
import SSMGradedGaugeWholeLawQuotient

/-! Actual whole-field action of the SAME declared global form. This is a
successor to the nine-module receiving audit, not silently part of its scope.
The quotient acts on the entire retained algebra, and the physical Dirac law
plus the real same-L,H D5 branch are computed from the same source operands. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualLawReception
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open GenerationPacket RetainedSource GradedGauge ActualGauge
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

theorem selected_global_form_subgroup_in_actual_kernel (law : LocalLaw.LocalLawParameters) :
    coverSubgroup (selectedCentralKernel law) ≤ smCommonKernel := by
  rintro _ ⟨x,_hx,rfl⟩
  exact x.property

variable (I : Type) [Fintype I]

def sourceGlobalFieldAction (law : LocalLaw.LocalLawParameters) :
    ActualLawGaugeGroup law →* (ChargedSM.LawAlgebra I ≃ₐ[ℂ] ChargedSM.LawAlgebra I) :=
  chosenCentralRetainedLawAction I (coverSubgroup (selectedCentralKernel law))
    (selected_global_form_subgroup_in_actual_kernel law)

theorem actual_same_global_form_whole_field_square (law : LocalLaw.LocalLawParameters)
    (g : SMGroup) :
    sourceGlobalFieldAction I law (QuotientGroup.mk g)=actualRetainedLawAction I g := rfl

theorem actual_same_global_form_hc_commutes (law : LocalLaw.LocalLawParameters)
    (g : ActualLawGaugeGroup law) (field : ChargedSM.LawAlgebra I) :
    actualRetainedHc I (sourceGlobalFieldAction I law g field)=
      sourceGlobalFieldAction I law g (actualRetainedHc I field) :=
  chosen_central_hc_commutes I _ _ g field

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable [DecidableEq I]

def sourceRealNeutralFieldLaw (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) : ChargedSM.LawAlgebra I :=
  realNeutralWeinbergOperation I (sourceWeinberg a s Ω n I law x)

def sourceRealChargedAndD5Law (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) : ChargedSM.LawAlgebra I :=
  sourceChargedFieldLaw a s Ω n I x+sourceRealNeutralFieldLaw I a s Ω n law x

theorem actual_source_real_neutral_self_conjugate (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) :
    actualRetainedHc I (sourceRealNeutralFieldLaw I a s Ω n law x)=
      sourceRealNeutralFieldLaw I a s Ω n law x :=
  actual_real_neutral_self_conjugate I _

theorem actual_source_joint_real_law_self_conjugate (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) :
    actualRetainedHc I (sourceRealChargedAndD5Law I a s Ω n law x)=
      sourceRealChargedAndD5Law I a s Ω n law x := by
  rw [sourceRealChargedAndD5Law,actual_retained_hc_add,
    actual_charged_field_source_self_conjugate,actual_source_real_neutral_self_conjugate]

theorem actual_source_charged_field_selected_quotient_invariant (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (g : ActualLawGaugeGroup law) :
    sourceGlobalFieldAction I law g (sourceChargedFieldLaw a s Ω n I x)=
      sourceChargedFieldLaw a s Ω n I x := by
  refine QuotientGroup.induction_on g ?_
  intro k
  exact actual_charged_field_source_gauge_invariant a s Ω n I x k

theorem actual_source_neutral_field_selected_quotient_invariant (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (g : ActualLawGaugeGroup law) :
    sourceGlobalFieldAction I law g (sourceNeutralFieldLaw a s Ω n I law x)=
      sourceNeutralFieldLaw a s Ω n I law x := by
  refine QuotientGroup.induction_on g ?_
  intro k
  exact actual_neutral_field_source_gauge_invariant a s Ω n I law x k

theorem actual_source_real_neutral_selected_quotient_invariant (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (g : ActualLawGaugeGroup law) :
    sourceGlobalFieldAction I law g (sourceRealNeutralFieldLaw I a s Ω n law x)=
      sourceRealNeutralFieldLaw I a s Ω n law x := by
  refine QuotientGroup.induction_on g ?_
  intro k
  exact actual_real_neutral_invariant I _ k

theorem actual_source_joint_real_law_selected_quotient_invariant (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (g : ActualLawGaugeGroup law) :
    sourceGlobalFieldAction I law g (sourceRealChargedAndD5Law I a s Ω n law x)=
      sourceRealChargedAndD5Law I a s Ω n law x := by
  simp only [sourceRealChargedAndD5Law,map_add,
    actual_source_charged_field_selected_quotient_invariant,
    actual_source_real_neutral_selected_quotient_invariant]

end AASCKleinGordon.StructuralSM.ActualLawReception
