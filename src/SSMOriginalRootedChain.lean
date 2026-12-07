import SSMOriginalOldNativeIncidence

/-! Frozen N2: literal FCGS-I6.5/6.6/7.4 eta/chi and received FCGS-III5.1 beta.
The original canonical quotient outputs and actual beta invocation graph are
source-qualified inputs under their ORIGINAL fixed-target hypotheses. We do not
construct a raw response representative from a quotient slot. The original
incidence object, application witness and complete source rows remain retained.
This unit computes the chain and executes original per-invocation readers. It does not
classify all If, assert a categorical Eq6 inverse, or prove new physical existence.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASC.SMOriginalRootedChain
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
open AASC.SMOriginalOldNativeIncidence



variable {F : OldFixedTarget} {T : Type}
  (old : CompleteSource (a := a) (entry := entry) (z := z) (p := p) (formed := formed))

/-- The ACTUAL canonical zero-truncated outputs of the original fixed R_f/C_f
source, received under F1-F9/H1-H7/R1-R9. Their source interpretation is an
explicit original input; arbitrary equal-cardinality bijections do not certify it.
No finished Standard Model table or old/current comparison is received here. -/
structure OriginalQuotientOutputs (F : OldFixedTarget) (T : Type) where
  positionedOccurrence : Positioned T F.kind ≃ F.Occurrence
  rootedProjection : F.Component ≃ F.Occurrence
  responseProjection : F.ResponseSlot ≃ F.Occurrence

variable (q : OriginalQuotientOutputs F T)

/-- FCGS-I6.2: inverse canonical zero-truncation map after positioned occupancy. -/
def eta (e : Positioned T F.kind) : F.Component :=
  q.rootedProjection.symm (q.positionedOccurrence e)

/-- FCGS-I7.2: the unique response CLASS over the projected occurrence. No raw
response, boundary history or complete target representative is selected. -/
def chi (x : F.Component) : F.ResponseSlot :=
  q.responseProjection.symm (q.rootedProjection x)

/-- Exact original beta output rows and its source-owned per-invocation raw
readers, fixed BEFORE any comparison is received. No reader at other raw OldH
records is required. Complete old target rows are retained without identifying
those histories with current source arguments. -/
structure OriginalBetaPayload where
  root : T
  nativeFamily : I
  sourcePresentation : y.a1.Presentation y.target
  occurrence : F.Occurrence
  component : F.Component
  responseSlot : F.ResponseSlot
  response : F.CompleteResponse responseSlot
  boundary : F.BoundaryRecord responseSlot
  continuation : F.ContinuationRecord responseSlot
  provenance : F.Provenance responseSlot
  failure : F.FailureRecord responseSlot
  fullResponse : SourceProtocol Unit
  fullBridge : SourceProtocol (BridgeAdmitted a)

variable (rows : OriginalBetaPayload (a := a) (F := F) (T := T) (I := I) (y := y))

/-- Receiving PORTS of the ACTUAL original full SOURCE comparison and its
inverse, at this already fixed beta payload. The source interpretation is an
original conditional input, not certified by the name of this record. A1 is
only a computed forgetful projection; native restrictions are computed from the
same owned primitive fields. No theta, endpoint signature equality, raw-domain
bijection or full-target arrow to a newly activated target is an input. -/
structure OriginalSourceComparisonPorts where
  interface : y.a1.Interface y.target y.target
  sourceContinuation : y.roles.continuation y.target y.target
  supported : y.a1.supports interface sourceContinuation
  omega : y.a1.BoundaryWitness interface sourceContinuation rows.sourcePresentation owner
  preserves : A1Preserves (y.a1.values interface)
    (y.a1.sourceReading interface rows.sourcePresentation)
    (y.a1.targetReading interface owner)
  inverseInterface : y.a1.Interface y.target y.target
  inverseContinuation : y.roles.continuation y.target y.target
  inverseSupported : y.a1.supports inverseInterface inverseContinuation
  inverseOmega : y.a1.BoundaryWitness inverseInterface inverseContinuation owner rows.sourcePresentation
  inversePreserves : A1Preserves (y.a1.values inverseInterface)
    (y.a1.sourceReading inverseInterface owner)
    (y.a1.targetReading inverseInterface rows.sourcePresentation)
  status_query : (old.roles.operatorStatus).Request → rows.fullResponse.Request
  status_statusRead : (q : (old.roles.operatorStatus).Request) → rows.fullResponse.Status (status_query q) → (old.roles.operatorStatus).Status q
  status_replyRead : (q : (old.roles.operatorStatus).Request) → rows.fullResponse.Reply (status_query q) → (old.roles.operatorStatus).Reply q
  status_replyRespects : ∀ q a b, (rows.fullResponse.replyEq (status_query q)).r a b →
    ((old.roles.operatorStatus).replyEq q).r (status_replyRead q a) (status_replyRead q b)
  status_licence : ∀ y q, rows.fullResponse.Licensed y (status_query q) ↔ (old.roles.operatorStatus).Licensed (F.kind,rows.nativeFamily) q
  status_forwardDomain : (y : Unit) → (q : (old.roles.operatorStatus).Request) →
    (old.roles.operatorStatus).Licensed (F.kind,rows.nativeFamily) q → (old.roles.operatorStatus).Domain (F.kind,rows.nativeFamily) q → rows.fullResponse.Domain y (status_query q)
  status_backwardDomain : (y : Unit) → (q : (old.roles.operatorStatus).Request) →
    rows.fullResponse.Licensed y (status_query q) → rows.fullResponse.Domain y (status_query q) → (old.roles.operatorStatus).Domain (F.kind,rows.nativeFamily) q
  status_statusReadback : ∀ y q, rows.fullResponse.Licensed y (status_query q) → status_statusRead q (rows.fullResponse.status y (status_query q)) = (old.roles.operatorStatus).status (F.kind,rows.nativeFamily) q
  status_forwardReply : ∀ y q (licensed : (old.roles.operatorStatus).Licensed (F.kind,rows.nativeFamily) q) (h : (old.roles.operatorStatus).Domain (F.kind,rows.nativeFamily) q), ((old.roles.operatorStatus).replyEq q).r
    (status_replyRead q (rows.fullResponse.reply y (status_query q) (status_forwardDomain y q licensed h))) ((old.roles.operatorStatus).reply (F.kind,rows.nativeFamily) q h)
  status_backwardReply : ∀ y q (licensed : rows.fullResponse.Licensed y (status_query q)) (h : rows.fullResponse.Domain y (status_query q)), ((old.roles.operatorStatus).replyEq q).r
    (status_replyRead q (rows.fullResponse.reply y (status_query q) h)) ((old.roles.operatorStatus).reply (F.kind,rows.nativeFamily) q (status_backwardDomain y q licensed h))
  status_ledgerReadback : ∀ y k, rows.fullResponse.ledger y k ↔ (old.roles.operatorStatus).ledger (F.kind,rows.nativeFamily) k
  bridge_query : (bridgeProtocol a).Request → rows.fullBridge.Request
  bridge_statusRead : (q : (bridgeProtocol a).Request) → rows.fullBridge.Status (bridge_query q) → (bridgeProtocol a).Status q
  bridge_replyRead : (q : (bridgeProtocol a).Request) → rows.fullBridge.Reply (bridge_query q) → (bridgeProtocol a).Reply q
  bridge_replyRespects : ∀ q x w, (rows.fullBridge.replyEq (bridge_query q)).r x w →
    ((bridgeProtocol a).replyEq q).r (bridge_replyRead q x) (bridge_replyRead q w)
  bridge_licence : ∀ y q, rows.fullBridge.Licensed y (bridge_query q) ↔ (bridgeProtocol a).Licensed y q
  bridge_forwardDomain : (y : BridgeAdmitted a) → (q : (bridgeProtocol a).Request) →
    (bridgeProtocol a).Licensed y q → (bridgeProtocol a).Domain y q → rows.fullBridge.Domain y (bridge_query q)
  bridge_backwardDomain : (y : BridgeAdmitted a) → (q : (bridgeProtocol a).Request) →
    rows.fullBridge.Licensed y (bridge_query q) → rows.fullBridge.Domain y (bridge_query q) → (bridgeProtocol a).Domain y q
  bridge_statusReadback : ∀ y q, rows.fullBridge.Licensed y (bridge_query q) → bridge_statusRead q (rows.fullBridge.status y (bridge_query q)) = (bridgeProtocol a).status y q
  bridge_forwardReply : ∀ y q (licensed : (bridgeProtocol a).Licensed y q) (h : (bridgeProtocol a).Domain y q), ((bridgeProtocol a).replyEq q).r
    (bridge_replyRead q (rows.fullBridge.reply y (bridge_query q) (bridge_forwardDomain y q licensed h))) ((bridgeProtocol a).reply y q h)
  bridge_backwardReply : ∀ y q (licensed : rows.fullBridge.Licensed y (bridge_query q)) (h : rows.fullBridge.Domain y (bridge_query q)), ((bridgeProtocol a).replyEq q).r
    (bridge_replyRead q (rows.fullBridge.reply y (bridge_query q) h)) ((bridgeProtocol a).reply y q (bridge_backwardDomain y q licensed h))
  bridge_ledgerReadback : ∀ y k, rows.fullBridge.ledger y k ↔ (bridgeProtocol a).ledger y k

variable (ports : OriginalSourceComparisonPorts old rows)

def sourceArrow : A1SourceArrow y.a1 y.target y.target rows.sourcePresentation owner :=
  ⟨ports.interface,ports.sourceContinuation,ports.supported,ports.omega,ports.preserves⟩

def inverseSourceArrow : A1SourceArrow y.a1 y.target y.target owner rows.sourcePresentation :=
  ⟨ports.inverseInterface,ports.inverseContinuation,ports.inverseSupported,
    ports.inverseOmega,ports.inversePreserves⟩

def toOldIncidence : OldH old (F := F) (T := T) where
  root := rows.root
  nativeFamily := rows.nativeFamily
  sourcePresentation := rows.sourcePresentation
  sourceComparison := sourceArrow old rows ports
  occurrence := rows.occurrence
  component := rows.component
  responseSlot := rows.responseSlot
  response := rows.response
  boundary := rows.boundary
  continuation := rows.continuation
  provenance := rows.provenance
  failure := rows.failure

def statusRestriction : ProtocolRestriction old.roles.operatorStatus rows.fullResponse
    (fun _ : Unit => (F.kind,rows.nativeFamily)) where
  query := ports.status_query
  statusRead := ports.status_statusRead
  replyRead := ports.status_replyRead
  replyRespects := ports.status_replyRespects
  licence := ports.status_licence
  forwardDomain := ports.status_forwardDomain
  backwardDomain := ports.status_backwardDomain
  statusReadback := ports.status_statusReadback
  forwardReply := ports.status_forwardReply
  backwardReply := ports.status_backwardReply
  ledgerReadback := ports.status_ledgerReadback

def bridgeRestriction : ProtocolRestriction (bridgeProtocol a) rows.fullBridge id where
  query := ports.bridge_query
  statusRead := ports.bridge_statusRead
  replyRead := ports.bridge_replyRead
  replyRespects := ports.bridge_replyRespects
  licence := ports.bridge_licence
  forwardDomain := ports.bridge_forwardDomain
  backwardDomain := ports.bridge_backwardDomain
  statusReadback := ports.bridge_statusReadback
  forwardReply := ports.bridge_forwardReply
  backwardReply := ports.bridge_backwardReply
  ledgerReadback := ports.bridge_ledgerReadback

def decodedStatus : SourceProtocol Unit where
  Request := old.roles.operatorStatus.Request
  Status := old.roles.operatorStatus.Status
  Reply := old.roles.operatorStatus.Reply
  replyEq := old.roles.operatorStatus.replyEq
  Licensed := fun _ q => rows.fullResponse.Licensed () (ports.status_query q)
  Domain := fun _ q => rows.fullResponse.Domain () (ports.status_query q)
  status := fun _ q => ports.status_statusRead q
    (rows.fullResponse.status () (ports.status_query q))
  reply := fun _ q w => ports.status_replyRead q
    (rows.fullResponse.reply () (ports.status_query q) w)
  ledger := fun _ k => rows.fullResponse.ledger () k

theorem decoded_record_readback (q : old.roles.operatorStatus.Request) :
    protocolRecord (decodedStatus old rows ports) () q =
      protocolRecord old.roles.operatorStatus (F.kind,rows.nativeFamily) q := by
  classical
  by_cases hq : rows.fullResponse.Licensed () (ports.status_query q)
  · have hp := (ports.status_licence () q).mp hq
    simp only [protocolRecord,decodedStatus,if_pos hq,if_pos hp]
    have hd : Nonempty (rows.fullResponse.Domain () (ports.status_query q)) =
        Nonempty (old.roles.operatorStatus.Domain (F.kind,rows.nativeFamily) q) :=
      propext ⟨fun ⟨w⟩ => ⟨ports.status_backwardDomain () q hq w⟩,
        fun ⟨w⟩ => ⟨ports.status_forwardDomain () q hp w⟩⟩
    have hr :
        (fun v => ∃ w : rows.fullResponse.Domain () (ports.status_query q),
          Quotient.mk (old.roles.operatorStatus.replyEq q)
            (ports.status_replyRead q (rows.fullResponse.reply () (ports.status_query q) w)) = v) =
        (fun v => ∃ w : old.roles.operatorStatus.Domain (F.kind,rows.nativeFamily) q,
          Quotient.mk (old.roles.operatorStatus.replyEq q)
            (old.roles.operatorStatus.reply (F.kind,rows.nativeFamily) q w) = v) := by
      funext v
      apply propext
      constructor
      · rintro ⟨w,hw⟩
        exact ⟨ports.status_backwardDomain () q hq w,
          (Quotient.sound (ports.status_backwardReply () q hq w)).symm.trans hw⟩
      · rintro ⟨w,hw⟩
        exact ⟨ports.status_forwardDomain () q hp w,
          (Quotient.sound (ports.status_forwardReply () q hp w)).trans hw⟩
    rw [hd,ports.status_statusReadback () q hq,hr]
  · have hp : ¬ old.roles.operatorStatus.Licensed (F.kind,rows.nativeFamily) q :=
      fun hp => hq ((ports.status_licence () q).mpr hp)
    simp only [protocolRecord,decodedStatus,if_neg hq,if_neg hp]


theorem decoded_signature_readback :
    protocolSignature (decodedStatus old rows ports) () =
      protocolSignature old.roles.operatorStatus (F.kind,rows.nativeFamily) := by
  apply Prod.ext
  · funext q
    exact decoded_record_readback old rows ports q
  · funext k
    exact propext (ports.status_ledgerReadback () k)

def decodedBridgeSignature : BridgeClass a → ProtocolSignature (bridgeProtocol a) :=
  Quotient.lift
    (fun w => (bridgeRestriction old rows ports).projectSignature
      (protocolSignature rows.fullBridge w))
    (by
      intro x w same
      change (bridgeRestriction old rows ports).projectSignature (protocolSignature rows.fullBridge x) =
        (bridgeRestriction old rows ports).projectSignature (protocolSignature rows.fullBridge w)
      rw [(bridgeRestriction old rows ports).original_signature_readback x,
        (bridgeRestriction old rows ports).original_signature_readback w]
      exact same)

theorem decoded_bridge_law_readback :
    decodedBridgeSignature old rows ports = bridgeSignature a := by
  funext w
  induction w using Quotient.inductionOn with
  | _ w => exact (bridgeRestriction old rows ports).original_signature_readback w

def oldRead : CountFreeRecord (a := a) T where
  root := rows.root
  kind := F.kind
  leftSpecies := leftSpecies (nativeView old (toOldIncidence old rows ports))
  rightSpecies := rightSpecies (nativeView old (toOldIncidence old rows ports))
  weakMember := weakMember (nativeView old (toOldIncidence old rows ports))
  leftColor := leftColor (nativeView old (toOldIncidence old rows ports))
  rightColor := rightColor (nativeView old (toOldIncidence old rows ports))
  leftAction := leftAction (nativeView old (toOldIncidence old rows ports))
  rightAction := rightAction (nativeView old (toOldIncidence old rows ports))
  status := decodedStatus old rows ports
  bridge := (decodedBridgeSignature old rows ports,orderProjection a old.queryRestrictions,
    deformationProjection a old.queryRestrictions,ReducedRelation a,reducedMediation a old.mediationLaw)
  BoundaryQuery := boundaryQueries (y := y)
  BoundaryAnswer := boundaryAnswers
  Continuation := continuationType (y := y)

/-- The new concrete old record uses the A1 projection of the SAME actual
comparison whose own primitive fields execute the OLD protocols. -/
theorem old_record_source_arrow :
    (toOldIncidence old rows ports).sourceComparison = sourceArrow old rows ports := rfl

theorem old_full_status_record (q : old.roles.operatorStatus.Request) :
    protocolRecord (oldRead old rows ports).status () q =
      protocolRecord old.roles.operatorStatus (F.kind,rows.nativeFamily) q :=
  decoded_record_readback old rows ports q

theorem old_bridge_carrier_readback :
    (oldRead old rows ports).bridge =
      bridgeLaw (nativeView old (toOldIncidence old rows ports)) := by
  change (decodedBridgeSignature old rows ports,_,_,_,_) = _
  rw [decoded_bridge_law_readback old rows ports]
  rfl


/-- Actual admitted beta invocation and payload; its local protocols are fixed
before receiving the original source-comparison port maps. Only the actual
source operation's selected output needs such a comparison. -/
structure OriginalBetaVertex (marking : T ≃ I) (H : Type) where
  Application : F.ResponseSlot → H → Type
  invoke : (slot : F.ResponseSlot) → (h : H) × Application slot h
  originalRows : H → OriginalBetaPayload (a := a) (F := F) (T := T) (I := I) (y := y)
  originalComparison : (slot : F.ResponseSlot) →
    OriginalSourceComparisonPorts old (originalRows (invoke slot).1)
  occurrence : ∀ slot h, Application slot h →
    (originalRows h).occurrence = q.responseProjection slot
  responseSlot : ∀ slot h, Application slot h →
    (originalRows h).responseSlot = slot
  component : ∀ slot h, Application slot h →
    (originalRows h).component = q.rootedProjection.symm (q.responseProjection slot)
  root : ∀ slot h, Application slot h →
    (originalRows h).root = (q.positionedOccurrence.symm (q.responseProjection slot)).1
  nativeFamily : ∀ slot h, Application slot h →
    (originalRows h).nativeFamily = marking (originalRows h).root

variable {H : Type} {marking : T ≃ I}
  (betaSource : OriginalBetaVertex old q marking H)

/-- Literal original invocation, including the original output object and its
application witness. It is kept independently of its native receiving image. -/
def betaInvocation (slot : F.ResponseSlot) := betaSource.invoke slot

def betaPayload (slot : F.ResponseSlot) :=
  betaSource.originalRows (betaInvocation old q betaSource slot).1

def betaComparison (slot : F.ResponseSlot) := betaSource.originalComparison slot

def beta (slot : F.ResponseSlot) : OldH old (F := F) (T := T) :=
  toOldIncidence old (betaPayload old q betaSource slot) (betaComparison old q betaSource slot)

def chainInvocation (e : Positioned T F.kind) :=
  betaInvocation old q betaSource (chi q (eta q e))

def chainPayload (e : Positioned T F.kind) :=
  betaPayload old q betaSource (chi q (eta q e))

def chainComparison (e : Positioned T F.kind) :=
  betaComparison old q betaSource (chi q (eta q e))

def chainRecord (e : Positioned T F.kind) : OldH old (F := F) (T := T) :=
  beta old q betaSource (chi q (eta q e))

omit [Fintype I] [DecidableEq I] in
theorem eta_occurrence (e : Positioned T F.kind) :
    q.rootedProjection (eta q e) = q.positionedOccurrence e :=
  q.rootedProjection.apply_symm_apply _

omit [Fintype I] [DecidableEq I] in
theorem chi_occurrence (x : F.Component) :
    q.responseProjection (chi q x) = q.rootedProjection x :=
  q.responseProjection.apply_symm_apply _

omit [Fintype I] [DecidableEq I] in
theorem chain_slot (e : Positioned T F.kind) :
    chi q (eta q e) = q.responseProjection.symm (q.positionedOccurrence e) := by
  unfold chi
  rw [eta_occurrence]

theorem chain_is_actual_beta (e : Positioned T F.kind) :
    chainRecord old q betaSource e = beta old q betaSource (chi q (eta q e)) := rfl

def chain_original_application (e : Positioned T F.kind) :
    betaSource.Application (chi q (eta q e)) (chainInvocation old q betaSource e).1 :=
  (chainInvocation old q betaSource e).2

theorem chain_occurrence (e : Positioned T F.kind) :
    (chainRecord old q betaSource e).occurrence = q.positionedOccurrence e := by
  exact (betaSource.occurrence _ _ (chain_original_application old q betaSource e)).trans
    ((chi_occurrence q (eta q e)).trans (eta_occurrence q e))

theorem chain_response_slot (e : Positioned T F.kind) :
    (chainRecord old q betaSource e).responseSlot = chi q (eta q e) :=
  betaSource.responseSlot _ _ (chain_original_application old q betaSource e)

theorem chain_component (e : Positioned T F.kind) :
    (chainRecord old q betaSource e).component = eta q e := by
  rw [show (chainRecord old q betaSource e).component =
    q.rootedProjection.symm (q.responseProjection (chi q (eta q e))) from
      betaSource.component _ _ (chain_original_application old q betaSource e)]
  rw [chi_occurrence, Equiv.symm_apply_apply]

theorem chain_root (e : Positioned T F.kind) :
    (chainRecord old q betaSource e).root = e.1 := by
  rw [show (chainRecord old q betaSource e).root =
    (q.positionedOccurrence.symm (q.responseProjection (chi q (eta q e)))).1 from
      betaSource.root _ _ (chain_original_application old q betaSource e)]
  rw [chi_occurrence, eta_occurrence, Equiv.symm_apply_apply]

theorem chain_native_argument (e : Positioned T F.kind) :
    nativeArgument old (chainRecord old q betaSource e) = (F.kind, marking e.1) := by
  apply Prod.ext
  · rfl
  · exact (betaSource.nativeFamily _ _ (chain_original_application old q betaSource e)).trans
      (congrArg marking (chain_root old q betaSource e))



def chainRead (e : Positioned T F.kind) :=
  oldRead old (chainPayload old q betaSource e) (chainComparison old q betaSource e)

/-- Current restriction of the SAME native source, with no identification of
independently qualified points or of the old realized histories. -/
def currentRestriction (marking : T ≃ I) (e : Positioned T F.kind) :
    CurrentRecord (a := a) (entry := entry) (z := z) (p := p) (formed := formed) T :=
  ⟨old,marking,e.1,F.kind⟩

theorem current_is_original_restriction (e : Positioned T F.kind) :
    currentRestriction old marking e =
      rho old.coupling old.roles old.queryRestrictions old.mediationLaw marking F.kind e := by
  rcases e with ⟨i,k,hk⟩
  cases hk
  rfl

/-- This exact comparison owns both the A1 projection recorded on the OLD
incidence and the native query maps used to execute that incidence's OLD graph. -/
theorem chain_source_arrow (e : Positioned T F.kind) :
    (chainRecord old q betaSource e).sourceComparison =
      sourceArrow old (chainPayload old q betaSource e) (chainComparison old q betaSource e) := rfl

theorem chain_full_status (e : Positioned T F.kind)
    (request : old.roles.operatorStatus.Request) :
    protocolRecord (chainRead old q betaSource e).status () request =
      protocolRecord old.roles.operatorStatus (F.kind,marking e.1) request := by
  have native := chain_native_argument old q betaSource e
  have family := congrArg Prod.snd native
  exact (old_full_status_record old (chainPayload old q betaSource e)
    (chainComparison old q betaSource e) request).trans
      (congrArg (fun i => protocolRecord old.roles.operatorStatus (F.kind,i) request) family)

theorem chain_status_signature (e : Positioned T F.kind) :
    protocolSignature (chainRead old q betaSource e).status () =
      protocolSignature (commonReduct (currentRestriction old marking e)).status () := by
  have native := chain_native_argument old q betaSource e
  have family := congrArg Prod.snd native
  exact (decoded_signature_readback old (chainPayload old q betaSource e)
    (chainComparison old q betaSource e)).trans
      (congrArg (fun i => protocolSignature old.roles.operatorStatus (F.kind,i)) family)

theorem chain_full_bridge (e : Positioned T F.kind) :
    (chainRead old q betaSource e).bridge =
      (commonReduct (currentRestriction old marking e)).bridge :=
  old_bridge_carrier_readback old (chainPayload old q betaSource e)
    (chainComparison old q betaSource e)

/-- Every other displayed count-free cell field, including the actual whole
native action ports and dependent boundary/continuation TYPES. Protocol and
bridge are compared separately by the complete law readbacks above. -/
theorem chain_static_cell (e : Positioned T F.kind) :
    let x := chainRead old q betaSource e
    let y := commonReduct (currentRestriction old marking e)
    x.root = y.root ∧ x.kind = y.kind ∧
    x.leftSpecies = y.leftSpecies ∧ x.rightSpecies = y.rightSpecies ∧
    x.weakMember = y.weakMember ∧ x.leftColor = y.leftColor ∧ x.rightColor = y.rightColor ∧
    x.leftAction = y.leftAction ∧ x.rightAction = y.rightAction ∧
    x.BoundaryQuery = y.BoundaryQuery ∧ HEq x.BoundaryAnswer y.BoundaryAnswer ∧
    x.Continuation = y.Continuation :=
  ⟨chain_root old q betaSource e,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,HEq.rfl,rfl⟩

end AASC.SMOriginalRootedChain
