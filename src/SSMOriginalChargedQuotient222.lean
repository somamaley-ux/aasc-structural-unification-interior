import SSMOriginalCentralLawAction221

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalChargedQuotient222

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.ActualGauge
open AASCKleinGordon.StructuralSM.ActualLawReception
open AASCKleinGordon.StructuralSM.GenerationPacket AASCKleinGordon.StructuralSM.GradedGauge
open AASCKleinGordon.StructuralSM.InvariantTrilinears
open AASCKleinGordon.StructuralSM.RetainedSource
open AASC.SMOriginalNeutralContextTransport AASC.SMOriginalNeutralInventory
open AASC.SMA5 AASC.SMOriginalNeutralSourceInputs AASC.SMOriginalNeutralReceipt

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The original five chiral field actions on the same declared central
quotient used for the retained graded law. -/
def selectedFieldRepresentation (law : LocalLaw.LocalLawParameters) :
    ActualLawGaugeGroup law →* (ActualFieldTuple I ≃ₗ[ℂ] ActualFieldTuple I) :=
  productRepresentation (pointwiseRepresentation (I × Fin 2) (lawQuarkAction law))
    (productRepresentation (pointwiseRepresentation (I × Fin 2) (lawLeptonAction law))
      (productRepresentation (pointwiseRepresentation (I × Fin 2) (lawUpAction law))
        (productRepresentation (pointwiseRepresentation (I × Fin 2) (lawDownAction law))
          (pointwiseRepresentation (I × Fin 2) (lawChargedAction law)))))

def selectedChargedOperand (law : LocalLaw.LocalLawParameters)
    (z : EdgePhases I) (p : OriginalFamilyParameters)
    (g : ActualLawGaugeGroup law) (q : ContractionInput z p) : ContractionInput z p :=
  ⟨(lawHiggsAction law g q.higgs.1, (contragredient.comp (lawHiggsAction law)) g q.higgs.2),
    (fieldCoordinates z p).symm (selectedFieldRepresentation law g (fieldCoordinates z p q.left)),
    (fieldCoordinates z p).symm (selectedFieldRepresentation law g (fieldCoordinates z p q.right))⟩

theorem original_charged_operand_quotient_readback (law : LocalLaw.LocalLawParameters)
    (z : EdgePhases I) (p : OriginalFamilyParameters) (g : SMGroup) (q : ContractionInput z p) :
    selectedChargedOperand law z p (QuotientGroup.mk g) q =
      ⟨(smHiggs g q.higgs.1, actualConjugateHiggs g q.higgs.2),
        rootedRepresentation z p g q.left, rootedRepresentation z p g q.right⟩ := by
  change (⟨(smHiggs g q.higgs.1, actualConjugateHiggs g q.higgs.2),
    (fieldCoordinates z p).symm (actualFieldRepresentation I g (fieldCoordinates z p q.left)),
    (fieldCoordinates z p).symm (actualFieldRepresentation I g (fieldCoordinates z p q.right))⟩ :
    ContractionInput z p) = _
  rw [← field_coordinate_gauge_square z p g q.left, ← field_coordinate_gauge_square z p g q.right]
  simp only [LinearEquiv.symm_apply_apply]

theorem selected_charged_operand_preserves_native_reply (law : LocalLaw.LocalLawParameters)
    (z : EdgePhases I) (p : OriginalFamilyParameters)
    (g : ActualLawGaugeGroup law) (q : ContractionInput z p) :
    sourceResult z p .contraction (chargedArguments z p (selectedChargedOperand law z p g q)) =
      sourceResult z p .contraction (chargedArguments z p q) := by
  refine Quotient.inductionOn g ?_
  intro a
  rw [original_charged_operand_quotient_readback, required_charged_native_binding,
    required_charged_native_binding]
  exact congrArg Except.ok (rooted_contraction_gauge_invariant z p a q.higgs q.left q.right)

variable {U : Type} {D : U} {y : OriginalYD U D} {owner : y.a1.Presentation y.target}

/-- Two representatives of the same original quotient element have literally
the same transformed request and the same inherited permission fibre. -/
theorem charged_quotient_retains_original_permission_fibre (entry : SourceEntry y owner)
    (law : LocalLaw.LocalLawParameters) (z : EdgePhases I) (p : OriginalFamilyParameters)
    (g h : SMGroup) (same : (QuotientGroup.mk g : ActualLawGaugeGroup law) = QuotientGroup.mk h)
    (q : ContractionInput z p) :
    let request := fun a : SMGroup => (⟨
      (smHiggs a q.higgs.1, actualConjugateHiggs a q.higgs.2),
        rootedRepresentation z p a q.left, rootedRepresentation z p a q.right⟩ :
        ContractionInput z p)
    request g = request h ∧
      entry.inherited.useLic I z p (.charged (request g)) =
        entry.inherited.useLic I z p (.charged (request h)) := by
  dsimp only
  have eq := (original_charged_operand_quotient_readback law z p g q).symm.trans
    ((congrArg (fun a => selectedChargedOperand law z p a q) same).trans
      (original_charged_operand_quotient_readback law z p h q))
  exact ⟨eq, congrArg (fun operand => entry.inherited.useLic I z p (.charged operand)) eq⟩

/-- Both uses come from the same original owner and finite copy. Their
charged-domain terms are issued inputs, and the equality is of full operands. -/
theorem issued_charged_quotient_reply_exact (entry : SourceEntry y owner)
    (a : Parameters) (s : ℝ) (O : Opens CoordinatePoint) (n : ℕ)
    (law : LocalLaw.LocalLawParameters) (x : NeutralSource a s O n I)
    (formed : entry.CopyDomain I x.phases (fixedFamilyParameters a s O n I law x))
    (original changed : entry.ChargedDomain I x.phases (fixedFamilyParameters a s O n I law x))
    (g : ActualLawGaugeGroup law)
    (same : entry.chargedRequest I x.phases (fixedFamilyParameters a s O n I law x) changed =
      selectedChargedOperand law x.phases (fixedFamilyParameters a s O n I law x) g
        (entry.chargedRequest I x.phases (fixedFamilyParameters a s O n I law x) original)) :
    let p := fixedFamilyParameters a s O n I law x
    let permit := fun q : ContractionInput x.phases p => entry.inherited.useLic I x.phases p (.charged q)
    let oldCall := entry.chargedRequest I x.phases p original
    let newCall := entry.chargedRequest I x.phases p changed
    let oldEvent := evaluateContraction x.phases p (Permit := permit) oldCall
      (entry.chargedFormation I x.phases p formed original)
    let newEvent := evaluateContraction x.phases p (Permit := permit) newCall
      (entry.chargedFormation I x.phases p formed changed)
    oldEvent.permission = entry.chargedFormation I x.phases p formed original ∧
    newEvent.permission = entry.chargedFormation I x.phases p formed changed ∧
    sourceResult x.phases p .contraction (chargedArguments x.phases p newEvent.request) =
      .ok oldEvent.value ∧ newEvent.value = oldEvent.value := by
  dsimp only
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change sourceResult x.phases _ .contraction (chargedArguments x.phases _
      (entry.chargedRequest I x.phases _ changed)) = .ok _
    rw [same, selected_charged_operand_preserves_native_reply, required_charged_native_binding]
    rfl
  · apply Except.ok.inj
    change Except.ok (contractionValue x.phases _ (entry.chargedRequest I x.phases _ changed)) = Except.ok _
    rw [← required_charged_native_binding, same, selected_charged_operand_preserves_native_reply,
      required_charged_native_binding]
    rfl

end AASC.SMOriginalChargedQuotient222

#check AASC.SMOriginalChargedQuotient222.selectedFieldRepresentation
#print axioms AASC.SMOriginalChargedQuotient222.selectedFieldRepresentation
#check AASC.SMOriginalChargedQuotient222.selectedChargedOperand
#print axioms AASC.SMOriginalChargedQuotient222.selectedChargedOperand
#check AASC.SMOriginalChargedQuotient222.original_charged_operand_quotient_readback
#print axioms AASC.SMOriginalChargedQuotient222.original_charged_operand_quotient_readback
#check AASC.SMOriginalChargedQuotient222.selected_charged_operand_preserves_native_reply
#print axioms AASC.SMOriginalChargedQuotient222.selected_charged_operand_preserves_native_reply
#check AASC.SMOriginalChargedQuotient222.charged_quotient_retains_original_permission_fibre
#print axioms AASC.SMOriginalChargedQuotient222.charged_quotient_retains_original_permission_fibre
#check AASC.SMOriginalChargedQuotient222.issued_charged_quotient_reply_exact
#print axioms AASC.SMOriginalChargedQuotient222.issued_charged_quotient_reply_exact
