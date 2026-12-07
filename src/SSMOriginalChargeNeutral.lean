import SSMOriginalAbelianAction

/-! ORIGINAL PSM4 section9.1/Prop9.1 and Th14.1 clause5.
Neutrality means triviality of all ORIGINAL admitted Abelian charge-response
probes on the original witness quotient, never a coordinate value 0. The action
family/interpretation and domain/quotient-square laws are precisely the original
conditional561 inputs. No new action or erasure law is received here.
Single requests precede neutrality, their native coverage is derived, and
source/native neutrality is equivalent. Source charge-class preservation and
Neutral -> AbResp then connect this original clause to accepted561. Whole
PSM4/SR4 qualification and existence of a global neutral class remain separate. -/
namespace AASC.SMChargeNeutral
open AASC.SMA5 AASC.SMChargeAttachment AASC.SMAbelianAction
set_option autoImplicit false
variable {I : Type} {D : I} {y : OriginalYD I D} {m : SourceModules y}
  {c : ResponseCore m} {s : ChargeActions c}

/-- The fixed original admitted single-action request family, BEFORE a
neutrality/pass criterion. It retains actual source/product provenance. -/
structure SingleRequest (s : ChargeActions c) where
  input : CoreUse c
  action : s.Action
  admission : s.originalAdmission action
  sourceDomain : s.SourceDomain action input.response.index input.response.original

structure SingleLift (r : SingleRequest s) where
  domain : s.NativeDomain r.action r.input.response.index r.input.response.realized

def sourceAfter (r : SingleRequest s) : m.responseSource.E r.input.response.index :=
  s.sourceAct r.action r.input.response.index r.input.response.original r.sourceDomain

def nativeAfter {r : SingleRequest s} (n : SingleLift r) : m.V c.A.val r.input.response.index :=
  s.nativeAct r.action r.input.response.index r.input.response.realized n.domain

def sourceAfterReply (r : SingleRequest s) (role : LedgerRole) (q : m.chargeSite.Query role) :=
  m.responseSource.W_R r.input.response.index (sourceAfter r) role q

def sourceBeforeReply (r : SingleRequest s) (role : LedgerRole) (q : m.chargeSite.Query role) :=
  m.responseSource.W_R r.input.response.index r.input.response.original role q

def nativeAfterReply {r : SingleRequest s} (n : SingleLift r) (role : LedgerRole) (q : m.chargeSite.Query role) :=
  m.algebraRead c.A.val r.input.response.index (nativeAfter n) role q

def nativeBeforeReply (r : SingleRequest s) (role : LedgerRole) (q : m.chargeSite.Query role) :=
  m.algebraRead c.A.val r.input.response.index r.input.response.realized role q

theorem every_original_single_request_has_native_lift (r : SingleRequest s) : Nonempty (SingleLift r) := by
  cases s.domainLift r.action r.admission r.input.response.index r.input.response.original
      r.input.response.realized (original_input_has_witness_comparison r.input) r.sourceDomain with
  | intro nd => exact ⟨⟨nd⟩⟩

theorem single_action_witness_square {r : SingleRequest s} (n : SingleLift r) :
    WitnessComparison c r.input.response.index (sourceAfter r) (nativeAfter n) :=
  s.actionSquare r.action r.admission r.input.response.index r.input.response.original
    r.input.response.realized (original_input_has_witness_comparison r.input) r.sourceDomain n.domain

/-- ORIGINAL witness-neutrality test on the whole admitted single-action family.
The source family must have its original Abelian charge-probe interpretation;
its name alone does not establish that interpretation or positive standing. -/
def SourceNeutral (s : ChargeActions c) (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) : Prop :=
  ∀ r : SingleRequest s, inputCharge r.input = ch → ∀ role q,
    (m.chargeSite.answerEq role q).r (sourceAfterReply r role q) (sourceBeforeReply r role q)

def NativeNeutral (s : ChargeActions c) (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) : Prop :=
  ∀ r : SingleRequest s, inputCharge r.input = ch → ∀ n : SingleLift r, ∀ role q,
    (m.chargeSite.answerEq role q).r (nativeAfterReply n role q) (nativeBeforeReply r role q)

theorem source_neutrality_derives_native_triviality
    (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) (h : SourceNeutral s ch) : NativeNeutral s ch := by
  intro r same n role q
  exact (m.chargeSite.answerEq role q).trans
    ((m.chargeSite.answerEq role q).symm (single_action_witness_square n role q))
    ((m.chargeSite.answerEq role q).trans (h r same role q)
      (original_input_has_witness_comparison r.input role q))

theorem native_triviality_reflects_original_neutrality
    (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) (h : NativeNeutral s ch) : SourceNeutral s ch := by
  intro r same role q
  cases every_original_single_request_has_native_lift r with
  | intro n =>
    exact (m.chargeSite.answerEq role q).trans (single_action_witness_square n role q)
      ((m.chargeSite.answerEq role q).trans (h r same n role q)
        ((m.chargeSite.answerEq role q).symm (original_input_has_witness_comparison r.input role q)))

theorem original_neutrality_is_received_exactly
    (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) : SourceNeutral s ch ↔ NativeNeutral s ch :=
  ⟨source_neutrality_derives_native_triviality ch,native_triviality_reflects_original_neutrality ch⟩

def afterCharge (r : SingleRequest s) : AASC.SMChargeAttachment.ChargeClass m.chargeSite :=
  chargeClass m.chargeSite ⟨r.input.response.index,sourceAfter r⟩

theorem original_neutrality_preserves_source_charge_class
    (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) (h : SourceNeutral s ch)
    (r : SingleRequest s) (same : inputCharge r.input = ch) : afterCharge r = inputCharge r.input :=
  (source_charge_class_exact m.chargeSite ⟨r.input.response.index,sourceAfter r⟩
    (m.responseCharge c.A.val r.input.response)).mpr (h r same)

def coordinateAfter (Q : ChargeCoordinate m.chargeSite) (r : SingleRequest s)
    (role : LedgerRole) (q : m.chargeSite.Query role) := Q.read (Q.Q (afterCharge r)) role q

def coordinateBefore (Q : ChargeCoordinate m.chargeSite) (r : SingleRequest s)
    (role : LedgerRole) (q : m.chargeSite.Query role) := Q.read (Q.Q (inputCharge r.input)) role q

theorem after_coordinate_matches_actual_native_reply (Q : ChargeCoordinate m.chargeSite)
    {r : SingleRequest s} (n : SingleLift r) (role : LedgerRole) (q : m.chargeSite.Query role) :
    coordinateAfter Q r role q = Quotient.mk (m.chargeSite.answerEq role q) (nativeAfterReply n role q) :=
  (Q.readback _ role q).trans ((source_charge_readback m.chargeSite _ role q).trans
    (Quotient.sound (single_action_witness_square n role q)))

theorem before_coordinate_matches_actual_native_reply (Q : ChargeCoordinate m.chargeSite)
    (r : SingleRequest s) (role : LedgerRole) (q : m.chargeSite.Query role) :
    coordinateBefore Q r role q = Quotient.mk (m.chargeSite.answerEq role q) (nativeBeforeReply r role q) :=
  (Q.readback _ role q).trans ((source_charge_readback m.chargeSite _ role q).trans
    (Quotient.sound (original_input_has_witness_comparison r.input role q)))

theorem source_neutrality_preserves_coordinate_reply (Q : ChargeCoordinate m.chargeSite)
    (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) (h : SourceNeutral s ch)
    (r : SingleRequest s) (same : inputCharge r.input = ch) (role : LedgerRole) (q : m.chargeSite.Query role) :
    coordinateAfter Q r role q = coordinateBefore Q r role q :=
  congrArg (fun x => Q.read (Q.Q x) role q) (original_neutrality_preserves_source_charge_class ch h r same)

/-- Crucial witness comparison is to INITIAL V, not an invented alpha graph
or retained CoreUse at the intermediate E endpoint. -/
theorem neutral_after_compares_to_initial_native
    (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) (h : SourceNeutral s ch)
    (r : SingleRequest s) (same : inputCharge r.input = ch) :
    WitnessComparison c r.input.response.index (sourceAfter r) r.input.response.realized :=
  fun role q => (m.chargeSite.answerEq role q).trans (h r same role q)
    (original_input_has_witness_comparison r.input role q)

def requestA (r : AASC.SMAbelianAction.SourceRequest s) : SingleRequest s :=
  ⟨r.input,r.a,r.aAdmission,r.sourceA⟩

def requestB (r : AASC.SMAbelianAction.SourceRequest s) : SingleRequest s :=
  ⟨r.input,r.b,r.bAdmission,r.sourceB⟩

theorem source_neutrality_implies_original_AbResp
    (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) (h : SourceNeutral s ch) : SourceAbResp s ch := by
  intro r same role q
  cases every_original_source_request_has_native_lift r with
  | intro n =>
    have shiftedAB : WitnessComparison c r.input.response.index (sourceAB r)
        (s.nativeAct r.a r.input.response.index r.input.response.realized n.nativeA) :=
      s.actionSquare r.a r.aAdmission r.input.response.index (sourceAfter (requestB r))
        r.input.response.realized (neutral_after_compares_to_initial_native ch h (requestB r) same)
        r.sourceAfterB n.nativeA
    have shiftedBA : WitnessComparison c r.input.response.index (sourceBA r)
        (s.nativeAct r.b r.input.response.index r.input.response.realized n.nativeB) :=
      s.actionSquare r.b r.bAdmission r.input.response.index (sourceAfter (requestA r))
        r.input.response.realized (neutral_after_compares_to_initial_native ch h (requestA r) same)
        r.sourceAfterA n.nativeB
    have initialA := single_action_witness_square (⟨n.nativeA⟩ : SingleLift (requestA r)) role q
    have initialB := single_action_witness_square (⟨n.nativeB⟩ : SingleLift (requestB r)) role q
    have ab := (m.chargeSite.answerEq role q).trans (shiftedAB role q)
      ((m.chargeSite.answerEq role q).trans ((m.chargeSite.answerEq role q).symm initialA)
        (h (requestA r) same role q))
    have ba := (m.chargeSite.answerEq role q).trans (shiftedBA role q)
      ((m.chargeSite.answerEq role q).trans ((m.chargeSite.answerEq role q).symm initialB)
        (h (requestB r) same role q))
    exact (m.chargeSite.answerEq role q).trans ab ((m.chargeSite.answerEq role q).symm ba)

theorem native_neutrality_implies_native_AbResp
    (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) (h : NativeNeutral s ch) : NativeAbResp s ch :=
  original_source_erasure_derives_native_AbResp ch
    (source_neutrality_implies_original_AbResp ch (native_triviality_reflects_original_neutrality ch h))

structure ActionChange (s : ChargeActions c) where
  request : SingleRequest s
  lift : SingleLift request
  role : LedgerRole
  query : m.chargeSite.Query role
  detected : ¬ (m.chargeSite.answerEq role query).r
    (nativeAfterReply lift role query) (nativeBeforeReply request role query)

theorem actual_action_change_refutes_native_neutrality (w : ActionChange s) :
    ¬ NativeNeutral s (inputCharge w.request.input) :=
  fun h => w.detected (h w.request rfl w.lift w.role w.query)

theorem actual_action_change_refutes_source_neutrality (w : ActionChange s) :
    ¬ SourceNeutral s (inputCharge w.request.input) :=
  fun h => actual_action_change_refutes_native_neutrality w (source_neutrality_derives_native_triviality _ h)

theorem accepted_commutator_residue_also_blocks_neutrality (w : AASC.SMAbelianAction.NativeResidue s) :
    ¬ NativeNeutral s (inputCharge w.request.input) :=
  fun h => actual_commutator_residue_refutes_native_AbResp w (native_neutrality_implies_native_AbResp _ h)

def NeutralWitness (s : ChargeActions c) (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) : Type :=
  Subtype (fun _ : Unit => NativeNeutral s ch)

def installNeutral (C : AbelianRefinement m.chargeSite) (s : ChargeActions c) : AbelianRefinement m.chargeSite :=
  {C with Neutral := NeutralWitness s}

def sourceNeutralWitness (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite)
    (h : SourceNeutral s ch) : NeutralWitness s ch := ⟨(),source_neutrality_derives_native_triviality ch h⟩

theorem installed_Neutral_is_original_source_criterion (C : AbelianRefinement m.chargeSite)
    (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) :
    Nonempty ((installNeutral C s).Neutral ch) ↔ SourceNeutral s ch := by
  constructor
  · intro witness
    cases witness with
    | intro w => exact native_triviality_reflects_original_neutrality ch w.property
  · intro h
    exact ⟨sourceNeutralWitness ch h⟩

theorem actual_action_change_blocks_installed_Neutral (C : AbelianRefinement m.chargeSite)
    (w : ActionChange s) : ¬ Nonempty ((installNeutral C s).Neutral (inputCharge w.request.input)) := by
  intro witness
  exact actual_action_change_refutes_source_neutrality w
    ((installed_Neutral_is_original_source_criterion C _).mp witness)

theorem commutator_residue_blocks_installed_Neutral (C : AbelianRefinement m.chargeSite)
    (w : AASC.SMAbelianAction.NativeResidue s) :
    ¬ Nonempty ((installNeutral C s).Neutral (inputCharge w.request.input)) := by
  intro witness
  cases witness with
  | intro value => exact accepted_commutator_residue_also_blocks_neutrality w value.property

/-- This is a native representation of the ORIGINAL Neutral slot; no old opaque
qualification or whole original PSM4/SR4 license is transported across it. -/
def joinedWithNeutral {g : OriginalQualifications m} {p : RepresentationPoint m g}
    (relative : AASC.SMRelativePresentation.OriginalRelativeSource p) (actions : ChargeActions (coreFrom p)) :
    AbelianRefinement m.chargeSite := installNeutral (AASC.SMAbelianAction.joinedRefinement relative actions) actions

theorem joined_Neutral_is_original_source_criterion {g : OriginalQualifications m} {p : RepresentationPoint m g}
    (relative : AASC.SMRelativePresentation.OriginalRelativeSource p) (actions : ChargeActions (coreFrom p))
    (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) :
    Nonempty ((joinedWithNeutral relative actions).Neutral ch) ↔ SourceNeutral actions ch :=
  installed_Neutral_is_original_source_criterion (AASC.SMAbelianAction.joinedRefinement relative actions) ch

theorem joined_keeps_accepted_AbResp_and_Ratio {g : OriginalQualifications m} {p : RepresentationPoint m g}
    (relative : AASC.SMRelativePresentation.OriginalRelativeSource p) (actions : ChargeActions (coreFrom p)) :
    (joinedWithNeutral relative actions).AbResp = AbRespWitness actions ∧
      (joinedWithNeutral relative actions).Ratio = AASC.SMRelativePresentation.Ratio relative := ⟨rfl,rfl⟩

theorem installed_Neutral_keeps_original_guard_flags (C : AbelianRefinement m.chargeSite) (actions : ChargeActions c) :
    (installNeutral C actions).anomalyGuardFail = C.anomalyGuardFail ∧
      (installNeutral C actions).vacuumGuardFail = C.vacuumGuardFail := ⟨rfl,rfl⟩

end AASC.SMChargeNeutral
