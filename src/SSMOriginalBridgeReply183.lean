import SSMOriginalClassReceipt182

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace AASC.SMOriginalBridgeReply183
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
open AASC.SMOriginalBridgeWitnessReduction AASC.SMOriginalNativeSourceBinding
open AASC.SMOriginalJointSourceBridge AASC.SMOriginalNeutralSourceInputs
open AASC.SMOriginalNeutralInventory AASC.SMOriginalNeutralCanonicalCore
open AASC.SMOriginalNeutralContextTransport AASC.SMOriginalNeutralReceipt
open AASC.SMOriginalNeutralField
open AASC.SMOriginalCouplingBinding AASC.SMOriginalCouplingQuotient
open AASC.SMOriginalRootedChain AASC.SMOriginalRootedRestrictions AASC.SMOriginalOldNativeIncidence
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.ActualGauge
open AASCKleinGordon.StructuralSM.GradedGauge AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.InvariantTrilinears

variable {U : Type} {D : U} {y : OriginalYD U D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  {m : SourceModules y} {red : ReductionData y b vs v assemble} {rs : ResidualSchema red}
  {src : SourceCandidate m red rs} {d : DeformationInput src}
  {o : OriginalOrderInput d} {a : OriginalBridgeInput o}
  {owner : y.a1.Presentation y.target} {entry : SourceEntry y owner}
  {I : Type} [Fintype I] [DecidableEq I]
  {z : EdgePhases I} {p : OriginalFamilyParameters} {formed : entry.CopyDomain I z p}
  {F : OldFixedTarget} {T : Type}

variable (old : CompleteSource (a := a) (entry := entry) (z := z) (p := p) (formed := formed))
  (rows : OriginalBetaPayload (a := a) (F := F) (T := T) (I := I) (y := y))
  (ports : OriginalSourceComparisonPorts old rows)

local notation "P" => bridgeProtocol a
local notation "R" => bridgeRestriction old rows ports

/-- Class membership of a specific decoded reply represents actual original
    full-row receipts at every supplied representative of the issued bridge. -/
theorem issued_reply_has_full_row_receipt
    (laws : OriginalComparisonLaws old.coupling)
    (w : CouplingWitness old.coupling) (use : ApplicationReceipt old.coupling w)
    (t : BridgeAdmitted a)
    (same : bridgeClass a t = bridgeOnClass old.coupling laws (couplingClass old.coupling laws w))
    (q : (P).Request) (answer : Quotient ((P).replyEq q)) :
    let B := bridgeOnClass old.coupling laws (couplingClass old.coupling laws w)
    let Rq := (R).query q
    (evaluated old.coupling w use).2.1 = use.2 ∧
    (recordReplies (((oldRead old rows ports).bridge.1 B).1 q) answer ↔
      rows.fullBridge.Licensed t Rq ∧
        ∃ h : rows.fullBridge.Domain t Rq,
          Quotient.mk ((P).replyEq q) ((R).replyRead q (rows.fullBridge.reply t Rq h)) = answer) := by
  classical
  intro B Rq
  refine ⟨(original_receipts_retained old.coupling w use).1,?_⟩
  change recordReplies ((decodedBridgeSignature old rows ports B).1 q) answer ↔ _
  have sameB : bridgeClass a t = B := same
  rw [decoded_bridge_law_readback old rows ports, ← sameB,
    AASC.SMOriginalJointSourceBridge.bridge_signature_readback]
  change recordReplies (protocolRecord P t q) answer ↔ _
  have readback : (R).observation q (protocolRecord rows.fullBridge t ((R).query q)) =
      protocolRecord P t q := (R).original_record_readback t q
  rw [← readback]
  change _ ↔ rows.fullBridge.Licensed t ((R).query q) ∧
    ∃ h : rows.fullBridge.Domain t ((R).query q),
      Quotient.mk ((P).replyEq q) ((R).replyRead q (rows.fullBridge.reply t ((R).query q) h)) = answer
  by_cases licence : rows.fullBridge.Licensed t ((R).query q)
  · simp only [protocolRecord, licence, if_true, ProtocolRestriction.observation, recordReplies, true_and]
    constructor
    · rintro ⟨v,⟨h,rfl⟩,actual⟩
      exact ⟨h,((R).reply_class_readback q _).symm.trans actual⟩
    · rintro ⟨h,actual⟩
      exact ⟨_,⟨h,rfl⟩,((R).reply_class_readback q _).trans actual⟩
  · simp [protocolRecord, licence, ProtocolRestriction.observation, recordReplies]

/-- Run the original backward-domain reader for the witness of that specific
    reply. The returned typed receipt belongs to the same supplied t. -/
theorem issued_reply_has_original_bridge_receipt
    (laws : OriginalComparisonLaws old.coupling)
    (w : CouplingWitness old.coupling) (use : ApplicationReceipt old.coupling w)
    (t : BridgeAdmitted a)
    (same : bridgeClass a t = bridgeOnClass old.coupling laws (couplingClass old.coupling laws w))
    (q : (P).Request) (answer : Quotient ((P).replyEq q))
    (observed : recordReplies
      (((oldRead old rows ports).bridge.1
        (bridgeOnClass old.coupling laws (couplingClass old.coupling laws w))).1 q) answer) :
    (P).Licensed t q ∧ ∃ h : (P).Domain t q, Quotient.mk ((P).replyEq q) ((P).reply t q h) = answer := by
  obtain ⟨licence,h,answerEq⟩ :=
    (issued_reply_has_full_row_receipt old rows ports laws w use t same q answer).2.mp observed
  exact ⟨((R).licence t q).mp licence, (R).backwardDomain t q licence h,
    (Quotient.sound ((R).backwardReply t q licence h)).symm.trans answerEq⟩

end AASC.SMOriginalBridgeReply183


#check AASC.SMOriginalBridgeReply183.issued_reply_has_full_row_receipt
#print axioms AASC.SMOriginalBridgeReply183.issued_reply_has_full_row_receipt
#check AASC.SMOriginalBridgeReply183.issued_reply_has_original_bridge_receipt
#print axioms AASC.SMOriginalBridgeReply183.issued_reply_has_original_bridge_receipt
