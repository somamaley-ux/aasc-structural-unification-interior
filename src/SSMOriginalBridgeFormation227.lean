import SSMOriginalOccurrenceFormation226

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalBridgeFormation227

open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
open AASC.SMOriginalNativeSourceBinding AASC.SMOriginalBridgeWitnessReduction
open AASC.SMOriginalJointSourceBridge

variable {I : Type} {D : I} {y : OriginalYD I D}
variable {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
variable {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
variable {m : SourceModules y} {p : ReductionData y b vs v assemble} {rs : ResidualSchema p}
variable {s : SourceCandidate m p rs}
variable {d : DeformationInput s} {o : OriginalOrderInput d} (a : OriginalBridgeInput o)

private theorem rawReceiptReindex (f : DeformationFormation s) {w w' : Wdef s}
    (h : w' = w) (receipt : FormationReceipt f w) :
    (⟨w', h.symm ▸ receipt⟩ : FormedRaw f) = ⟨w, receipt⟩ := by
  cases h
  rfl

/-- Build the actual A6 leg from the issued bridge's own deformation receipt.
Only the identity of the inherited witness at the chosen occurrence is needed. -/
def issuedBridgeA6Formation (w : BridgeAdmitted a) (event : Occurrence p)
    (same : actualA6Witness s event = (deformationPoint a w).val.1) : ActualFormation d :=
  ⟨event, same.symm ▸ (deformationPoint a w).val.2⟩

/-- Every original deformation condition travels with the identical raw formed leg. -/
def admittedIssuedBridgeA6 (w : BridgeAdmitted a) (event : Occurrence p)
    (same : actualA6Witness s event = (deformationPoint a w).val.1) :
    Admitted (nativeDeformationFamily d) := by
  refine ⟨issuedBridgeA6Formation a w event same, ?_⟩
  intro c
  change d.condition c (actualFormedRaw d (issuedBridgeA6Formation a w event same))
  rw [show actualFormedRaw d (issuedBridgeA6Formation a w event same) =
      (deformationPoint a w).val from rawReceiptReindex d.formation same (deformationPoint a w).val.2]
  exact (deformationPoint a w).property c

theorem issued_bridge_A6_presentation_at_occurrence
    (w : BridgeAdmitted a) (event : Occurrence p)
    (same : actualA6Witness s event = (deformationPoint a w).val.1) :
    let x := admittedIssuedBridgeA6 a w event same
    x.val.1 = event ∧ intoOriginalPresentation d x = deformationPoint a w := by
  dsimp only
  refine ⟨rfl, Subtype.ext ?_⟩
  exact rawReceiptReindex d.formation same (deformationPoint a w).val.2

/-- Exact attainment at this occurrence before quotienting. The reverse
direction recovers the original witness identity from the raw presentation. -/
theorem issued_bridge_A6_attainment_iff
    (w : BridgeAdmitted a) (event : Occurrence p) :
    (∃ x : Admitted (nativeDeformationFamily d),
      x.val.1 = event ∧ intoOriginalPresentation d x = deformationPoint a w) ↔
    actualA6Witness s event = (deformationPoint a w).val.1 := by
  constructor
  · rintro ⟨x, occurrence, presentation⟩
    have raw := congrArg (fun t : SourceAdmitted d => t.val.1) presentation
    change actualA6Witness s x.val.1 = (deformationPoint a w).val.1 at raw
    simpa only [occurrence] using raw
  · intro same
    exact ⟨admittedIssuedBridgeA6 a w event same,
      issued_bridge_A6_presentation_at_occurrence a w event same⟩

theorem issued_bridge_A6_reduced_mediation_readback
    (laws : SourceOperationUniqueness a) (w : BridgeAdmitted a)
    (event : Occurrence p) (same : actualA6Witness s event = (deformationPoint a w).val.1) :
    let x := admittedIssuedBridgeA6 a w event same
    reducedMediation a laws (supportedOrder a w) =
      intoOriginalQuotient d (endpointClass (nativeDeformationFamily d) x) ∧
    (∀ q, record (nativeDeformationFamily d) x q =
      protocolRecord d.protocol (deformationPoint a w).val q) ∧
    p.deformationRelation (reducedDatum p event).deformation (v.profile y.target).deformation := by
  dsimp only
  let x := admittedIssuedBridgeA6 a w event same
  have original := issued_bridge_A6_presentation_at_occurrence a w event same
  change reducedMediation a laws (supportedOrder a w) =
    intoOriginalQuotient d (endpointClass (nativeDeformationFamily d) x) ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [actual_source_reduced_readback a laws w, original_quotient_readback d x, original.2]
  · intro q
    rw [all_original_protocol_records_retained d x q, original.2]
  · have baseline := actual_bound_endpoint_keeps_baseline d x
    rw [received_deformation_is_actual_A6 d x, original.1] at baseline
    exact baseline

end AASC.SMOriginalBridgeFormation227


#check AASC.SMOriginalBridgeFormation227.issuedBridgeA6Formation
#print axioms AASC.SMOriginalBridgeFormation227.issuedBridgeA6Formation
#check AASC.SMOriginalBridgeFormation227.admittedIssuedBridgeA6
#print axioms AASC.SMOriginalBridgeFormation227.admittedIssuedBridgeA6
#check AASC.SMOriginalBridgeFormation227.issued_bridge_A6_presentation_at_occurrence
#print axioms AASC.SMOriginalBridgeFormation227.issued_bridge_A6_presentation_at_occurrence
#check AASC.SMOriginalBridgeFormation227.issued_bridge_A6_attainment_iff
#print axioms AASC.SMOriginalBridgeFormation227.issued_bridge_A6_attainment_iff
#check AASC.SMOriginalBridgeFormation227.issued_bridge_A6_reduced_mediation_readback
#print axioms AASC.SMOriginalBridgeFormation227.issued_bridge_A6_reduced_mediation_readback
