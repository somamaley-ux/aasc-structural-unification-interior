import SSMOriginalStopContinuation220

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalCentralLawAction221

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.ActualGauge
open AASCKleinGordon.StructuralSM.ActualLawReception
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.GradedGauge
open AASCKleinGordon.StructuralSM.RetainedSource
open AASC.SMOriginalNeutralContextTransport AASC.SMOriginalNeutralField
open AASC.SMA5 AASC.SMOriginalNeutralSourceInputs AASC.SMOriginalNeutralField213

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem selected_subgroup_in_common_kernel (law : LocalLaw.LocalLawParameters) :
    coverSubgroup (selectedCentralKernel law) ≤ smCommonKernel := by
  rintro _ ⟨g, _, rfl⟩
  exact g.property

/-- The law selects its own declared central divisor. The codomain is the
entire retained graded law algebra, including its original odd coordinates. -/
def selectedLawAction (law : LocalLaw.LocalLawParameters) :
    ActualLawGaugeGroup law →* (ChargedSM.LawAlgebra I ≃ₐ[ℂ] ChargedSM.LawAlgebra I) :=
  chosenCentralRetainedLawAction I _ (selected_subgroup_in_common_kernel law)

def lawOperands (z : EdgePhases I) (p : OriginalFamilyParameters)
    (g : SMGroup) (v : ChargedSM.LawAlgebra I) : SourceArgs z p (.lawAction g) :=
  fun i => Fin.cases v (fun j => Fin.elim0 j) i

theorem original_law_call_descends (law : LocalLaw.LocalLawParameters)
    (z : EdgePhases I) (p : OriginalFamilyParameters) (g : SMGroup)
    (v : ChargedSM.LawAlgebra I) :
    sourceResult z p (.lawAction g) (lawOperands z p g v) =
      .ok ((selectedLawAction law (QuotientGroup.mk g)) v) := rfl

theorem original_law_calls_detect_exact_common_kernel [Nonempty I]
    (z : EdgePhases I) (p : OriginalFamilyParameters) (g : SMGroup) :
    (∀ v : ChargedSM.LawAlgebra I,
      sourceResult z p (.lawAction g) (lawOperands z p g v) = .ok v) ↔
    g ∈ smCommonKernel := by
  rw [← actual_retained_action_kernel_iff I g]
  constructor
  · intro h
    apply AlgEquiv.ext
    intro v
    exact Except.ok.inj (h v)
  · intro h v
    change Except.ok (actualRetainedLawAction I g v) = Except.ok v
    rw [h]
    rfl

omit [DecidableEq I] in
/-- The exact ineffective part of each selected quotient is the image
of the original common kernel. -/
theorem selected_law_action_kernel_exact [Nonempty I] (law : LocalLaw.LocalLawParameters)
    (q : ActualLawGaugeGroup law) :
    selectedLawAction (I := I) law q = 1 ↔
      ∃ g : smCommonKernel, (QuotientGroup.mk g.val : ActualLawGaugeGroup law) = q := by
  refine Quotient.inductionOn q ?_
  intro g
  change selectedLawAction (I := I) law (QuotientGroup.mk g) = 1 ↔
    ∃ h : smCommonKernel, (QuotientGroup.mk h.val : ActualLawGaugeGroup law) = QuotientGroup.mk g
  constructor
  · intro h
    have mem : g ∈ smCommonKernel := (actual_retained_action_kernel_iff I g).mp h
    exact ⟨⟨g, mem⟩, rfl⟩
  · rintro ⟨h, hg⟩
    rw [← hg]
    exact (actual_retained_action_kernel_iff I h.val).mpr h.property

theorem formed_field_reply_fixed_by_selected_law_group
    {U : Type} {D : U} {y : OriginalYD U D} {owner : y.a1.Presentation y.target}
    (entry : SourceEntry y owner) (a : Parameters) (s : ℝ) (O : Opens CoordinatePoint) (n : ℕ)
    (law : LocalLaw.LocalLawParameters) (x : NeutralSource a s O n I)
    (formed : entry.CopyDomain I x.phases (fixedFamilyParameters a s O n I law x))
    (q : ActualLawGaugeGroup law) :
    let p := fixedFamilyParameters a s O n I law x
    let v := evaluateField x.phases p (Licence := (permissions entry.inherited x.phases p).field)
      (entry.fieldFormation I x.phases p formed)
    AASC.SMOriginalNetworkCoverage.evaluateProgram (sourceInventory x.phases p)
      (out := SourceSort.law) (neutralFieldLawProgram x.phases p) () = .inr v.law ∧
    selectedLawAction (I := I) law q v.law = v.law := by
  dsimp only
  refine ⟨neutral_field_law_program_exact _ _, ?_⟩
  refine Quotient.inductionOn q ?_
  intro g
  exact neutral_field_gauge_invariant (fixedFamilyParameters a s O n I law x) g

end AASC.SMOriginalCentralLawAction221

#check AASC.SMOriginalCentralLawAction221.selectedLawAction
#print axioms AASC.SMOriginalCentralLawAction221.selectedLawAction
#check AASC.SMOriginalCentralLawAction221.original_law_call_descends
#print axioms AASC.SMOriginalCentralLawAction221.original_law_call_descends
#check AASC.SMOriginalCentralLawAction221.original_law_calls_detect_exact_common_kernel
#print axioms AASC.SMOriginalCentralLawAction221.original_law_calls_detect_exact_common_kernel
#check AASC.SMOriginalCentralLawAction221.selected_law_action_kernel_exact
#print axioms AASC.SMOriginalCentralLawAction221.selected_law_action_kernel_exact
#check AASC.SMOriginalCentralLawAction221.formed_field_reply_fixed_by_selected_law_group
#print axioms AASC.SMOriginalCentralLawAction221.formed_field_reply_fixed_by_selected_law_group
