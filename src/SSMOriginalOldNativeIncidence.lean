import SSMOriginalRootedRestrictions

/-! Frozen N2, CSP-S Th5.3 / Lem6.3; original OLD fixed-target receiving slice.
The old source is independent of the current source. Original full response,
boundary, continuation, provenance and failure records stay attached. Their
physical interpretation and the original per-query receiving laws are supplied
source hypotheses; no unconditional physical existence is asserted.
The native readout executes the OLD full protocol through its actual query,
status, reply and witnessed-domain maps. No theta or assembled reduct equality
is an input. This unit does not construct the prior eta/chi/beta vertices, the
whole If groupoid or the old/current Eq6 comparison.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASC.SMOriginalOldNativeIncidence
open AASC.SMOriginalRootedRestrictions
open AASC.SMOriginalMarkedRoleIncidence
open AASC.SMOriginalCouplingQuotient
open AASC.SMOriginalCouplingBinding
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
  AASC.SMOriginalBridgeWitnessReduction AASC.SMOriginalNativeSourceBinding
  AASC.SMOriginalJointSourceBridge AASC.SMOriginalNeutralSourceInputs
  AASC.SMOriginalNeutralInventory AASC.SMOriginalNeutralCanonicalCore
  AASC.SMOriginalNeutralContextTransport AASC.SMOriginalNeutralReceipt
  AASC.SMOriginalNeutralField
  AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.ActualGauge
  AASCKleinGordon.StructuralSM.GradedGauge AASCKleinGordon.StructuralSM.GenerationPacket
  AASCKleinGordon.StructuralSM.InvariantTrilinears

variable {U : Type} {D : U} {y : OriginalYD U D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  {m : SourceModules y} {red : ReductionData y b vs v assemble} {rs : ResidualSchema red}
  {src : SourceCandidate m red rs} {d : DeformationInput src}
  {o : OriginalOrderInput d} {a : OriginalBridgeInput o}
  {owner : y.a1.Presentation y.target} {entry : SourceEntry y owner}
  {I : Type} [Fintype I] [DecidableEq I]
  {z : EdgePhases I} {p : OriginalFamilyParameters}



open AASCKleinGordon.StructuralSM.ActualLawReception
open AASCKleinGordon.StructuralSM.LocalLaw

variable {formed : entry.CopyDomain I z p}


/-- Original fixed-target OLD response/interface sorts, received with their
source meaning. These are retained complete records, not branch selectors. -/
structure OldFixedTarget where
  kind : MatterKind
  Occurrence : Type
  Component : Type
  ResponseSlot : Type
  CompleteResponse : ResponseSlot → Type
  BoundaryRecord : ResponseSlot → Type
  ContinuationRecord : ResponseSlot → Type
  Provenance : ResponseSlot → Type
  FailureRecord : ResponseSlot → Type

/-- Concrete old incidence receiving record. The entire OLD native source is
an index, not the new/current source or an array of finished cell profiles.
A structural slot is independent of positive coupling-slot occupancy. -/
structure OldIncidence (F : OldFixedTarget)
    (_old : CompleteSource (a := a) (entry := entry) (z := z) (p := p) (formed := formed))
    (T : Type) where
  root : T
  nativeFamily : I
  sourcePresentation : y.a1.Presentation y.target
  sourceComparison : A1SourceArrow y.a1 y.target y.target sourcePresentation owner
  occurrence : F.Occurrence
  component : F.Component
  responseSlot : F.ResponseSlot
  response : F.CompleteResponse responseSlot
  boundary : F.BoundaryRecord responseSlot
  continuation : F.ContinuationRecord responseSlot
  provenance : F.Provenance responseSlot
  failure : F.FailureRecord responseSlot

/-- The original old target fixes its kind before formation and comparison. -/
def OldIncidence.kind {F : OldFixedTarget}
    {old : CompleteSource (a := a) (entry := entry) (z := z) (p := p) (formed := formed)}
    {T : Type} (_h : OldIncidence F old T) : MatterKind := F.kind

variable {F : OldFixedTarget}
  (old : CompleteSource (a := a) (entry := entry) (z := z) (p := p) (formed := formed))
  {T : Type}

abbrev OldH := OldIncidence F old T

def nativeArgument (h : OldH old (F := F) (T := T)) := (h.kind,h.nativeFamily)

/-- Original full OLD source protocols and their one-end native query
interpretations. The maps retain actual domain witnesses in both directions;
no raw-witness bijection or new total failure classifier is demanded. -/
structure OldIncidenceNativeReader where
  fullResponse : SourceProtocol (OldH old (F := F) (T := T))
  fullBridge : SourceProtocol (OldH old (F := F) (T := T) × BridgeAdmitted a)
  status : ProtocolRestriction old.roles.operatorStatus fullResponse (nativeArgument old)
  bridge : ProtocolRestriction (bridgeProtocol a) fullBridge Prod.snd

variable (reader : OldIncidenceNativeReader old (F := F) (T := T))
  (h : OldH old (F := F) (T := T))

/-- Execute the original OLD response graph and decode its actual reply.
In particular Domain is the OLD graph's witness type, not a manufactured
witness of the expected native outcome. -/
def decodedStatus : SourceProtocol Unit where
  Request := old.roles.operatorStatus.Request
  Status := old.roles.operatorStatus.Status
  Reply := old.roles.operatorStatus.Reply
  replyEq := old.roles.operatorStatus.replyEq
  Licensed := fun _ q => reader.fullResponse.Licensed h (reader.status.query q)
  Domain := fun _ q => reader.fullResponse.Domain h (reader.status.query q)
  status := fun _ q => reader.status.statusRead q
    (reader.fullResponse.status h (reader.status.query q))
  reply := fun _ q witness => reader.status.replyRead q
    (reader.fullResponse.reply h (reader.status.query q) witness)
  ledger := fun _ k => reader.fullResponse.ledger h k

/-- Literal native source view extracted from the OLD record. -/
def nativeView : CurrentRecord (a := a) (entry := entry) (z := z) (p := p)
    (formed := formed) I := ⟨old,Equiv.refl I,h.nativeFamily,h.kind⟩

/-- Whole OLD bridge law decoded for EVERY admitted bridge argument. No
bridge witness or positive coupling is selected at the old rooted slot. -/
def decodedBridgeSignature : BridgeClass a → ProtocolSignature (bridgeProtocol a) :=
  Quotient.lift
    (fun w => reader.bridge.projectSignature
      (protocolSignature reader.fullBridge (h,w)))
    (by
      intro x w same
      change reader.bridge.projectSignature (protocolSignature reader.fullBridge (h,x)) =
        reader.bridge.projectSignature (protocolSignature reader.fullBridge (h,w))
      rw [reader.bridge.original_signature_readback (h,x),
        reader.bridge.original_signature_readback (h,w)]
      exact same)

/-- Original raw source readout, before any old/current comparison. Status and
bridge fields execute OLD graph readers; all other displayed fields are
computed native coordinates of the extracted OLD source. -/
def oldRead : CountFreeRecord (a := a) T where
  root := h.root
  kind := h.kind
  leftSpecies := leftSpecies (nativeView old h)
  rightSpecies := rightSpecies (nativeView old h)
  weakMember := weakMember (nativeView old h)
  leftColor := leftColor (nativeView old h)
  rightColor := rightColor (nativeView old h)
  leftAction := leftAction (nativeView old h)
  rightAction := rightAction (nativeView old h)
  status := decodedStatus old reader h
  bridge := (decodedBridgeSignature old reader h,
    orderProjection a old.queryRestrictions,
    deformationProjection a old.queryRestrictions,
    ReducedRelation a,reducedMediation a old.mediationLaw)
  BoundaryQuery := boundaryQueries (y := y)
  BoundaryAnswer := boundaryAnswers
  Continuation := continuationType (y := y)

theorem old_source_and_argument_readback :
    (nativeView old h).source = old ∧
    nativeFamily (nativeView old h) = h.nativeFamily ∧
    (nativeView old h).kind = h.kind := ⟨rfl,rfl,rfl⟩

theorem old_authority_readback : (nativeView old h).source.nativeAuthority =
    receivedRoleLicence entry z p formed := rfl

theorem decoded_actual_domain (q : old.roles.operatorStatus.Request) :
    (decodedStatus old reader h).Domain () q =
      reader.fullResponse.Domain h (reader.status.query q) := rfl

theorem decoded_actual_reply (q : old.roles.operatorStatus.Request)
    (w : reader.fullResponse.Domain h (reader.status.query q)) :
    (decodedStatus old reader h).reply () q w = reader.status.replyRead q
      (reader.fullResponse.reply h (reader.status.query q) w) := rfl

/-- Derive the whole attained reply graph, including empty-domain and
unlicensed cases, from primitive one-end source laws. -/
theorem decoded_record_readback (q : old.roles.operatorStatus.Request) :
    protocolRecord (decodedStatus old reader h) () q =
      protocolRecord old.roles.operatorStatus (nativeArgument old h) q := by
  classical
  by_cases hq : reader.fullResponse.Licensed h (reader.status.query q)
  · have hp := (reader.status.licence h q).mp hq
    simp only [protocolRecord,decodedStatus,if_pos hq,if_pos hp]
    have hd : Nonempty (reader.fullResponse.Domain h (reader.status.query q)) =
        Nonempty (old.roles.operatorStatus.Domain (nativeArgument old h) q) :=
      propext ⟨fun ⟨w⟩ => ⟨reader.status.backwardDomain h q hq w⟩,
        fun ⟨w⟩ => ⟨reader.status.forwardDomain h q hp w⟩⟩
    have hr :
        (fun v => ∃ w : reader.fullResponse.Domain h (reader.status.query q),
          Quotient.mk (old.roles.operatorStatus.replyEq q)
            (reader.status.replyRead q (reader.fullResponse.reply h (reader.status.query q) w)) = v) =
        (fun v => ∃ w : old.roles.operatorStatus.Domain (nativeArgument old h) q,
          Quotient.mk (old.roles.operatorStatus.replyEq q)
            (old.roles.operatorStatus.reply (nativeArgument old h) q w) = v) := by
      funext v
      apply propext
      constructor
      · rintro ⟨w,hw⟩
        exact ⟨reader.status.backwardDomain h q hq w,
          (Quotient.sound (reader.status.backwardReply h q hq w)).symm.trans hw⟩
      · rintro ⟨w,hw⟩
        exact ⟨reader.status.forwardDomain h q hp w,
          (Quotient.sound (reader.status.forwardReply h q hp w)).trans hw⟩
    rw [hd,reader.status.statusReadback h q hq,hr]
  · have hp : ¬ old.roles.operatorStatus.Licensed (nativeArgument old h) q :=
      fun hp => hq ((reader.status.licence h q).mpr hp)
    simp only [protocolRecord,decodedStatus,if_neg hq,if_neg hp]

theorem decoded_signature_readback :
    protocolSignature (decodedStatus old reader h) () =
      protocolSignature old.roles.operatorStatus (nativeArgument old h) := by
  apply Prod.ext
  · funext q
    exact decoded_record_readback old reader h q
  · funext k
    exact propext (reader.status.ledgerReadback h k)

theorem old_full_status_record (q : old.roles.operatorStatus.Request) :
    protocolRecord (oldRead old reader h).status () q =
      protocolRecord old.roles.operatorStatus (h.kind,h.nativeFamily) q :=
  decoded_record_readback old reader h q

theorem decoded_bridge_readback (w : BridgeAdmitted a) :
    decodedBridgeSignature old reader h (bridgeClass a w) =
      protocolSignature (bridgeProtocol a) w :=
  reader.bridge.original_signature_readback (h,w)

theorem decoded_bridge_law_readback :
    decodedBridgeSignature old reader h = bridgeSignature a := by
  funext w
  induction w using Quotient.inductionOn with
  | _ w => exact decoded_bridge_readback old reader h w

theorem old_bridge_carrier_readback :
    (oldRead old reader h).bridge = bridgeLaw (nativeView old h) := by
  change (decodedBridgeSignature old reader h,_,_,_,_) = _
  rw [decoded_bridge_law_readback old reader h]
  rfl

theorem old_root_kind_readback :
    (oldRead old reader h).root = h.root ∧ (oldRead old reader h).kind = h.kind := ⟨rfl,rfl⟩


end AASC.SMOriginalOldNativeIncidence
