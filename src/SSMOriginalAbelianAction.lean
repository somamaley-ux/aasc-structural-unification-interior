import SSMOriginalRelativePresentation

/-! ORIGINAL PSM4 Def4.2/Th6.1 Abelian-response receiving clause.
The response/product core is independent of C and its opaque qualifications.
Actual E actions and V actions are evaluated in both orders. Their ORIGINAL
partial-domain and witness-quotient action-square laws are conditional source
inputs; exact membership of computed V outputs in alpha is NOT assumed.
Raw source requests precede erasure. Native domain coverage is derived as
Nonempty, without a selector. Whole original source/native guard equivalence
then constructs the native AbResp field, including its fail-closed branch.
No new whole PSM4/SR2/SR3 qualification or SR4 survivor is inferred. -/
namespace AASC.SMAbelianAction
open AASC.SMA5 AASC.SMChargeAttachment
set_option autoImplicit false
variable {I : Type} {D : I} {y : OriginalYD I D} {m : SourceModules y}

structure ResponseCore (m : SourceModules y) where
  sectors : m.SectorLedger
  product : m.ProductStatus sectors
  coupled : m.CoupledLedger sectors
  A : {a : m.Algebra // m.algebraQualified a}
  Z : m.Anomaly
  residual : m.Residual
  baseline : m.DefBase
  productCoverage : ∀ z : m.Response A.val, m.retainedResponse A.val z →
    Nonempty (Σ r : m.ProductRole sectors product coupled,
      m.productIncidence sectors product coupled A.val z r)

structure CoreUse (c : ResponseCore m) where
  response : m.Response c.A.val
  retained : m.retainedResponse c.A.val response
  productRole : m.ProductRole c.sectors c.product c.coupled
  productWitness : m.productIncidence c.sectors c.product c.coupled c.A.val response productRole

def coreFrom {g : OriginalQualifications m} (p : RepresentationPoint m g) : ResponseCore m :=
  ⟨p.parent.val.sectors,p.parent.val.product,p.parent.val.coupled,p.parent.val.A,
    p.parent.val.Z,p.parent.val.V,p.parent.val.DefBase,p.originalProductCoverage⟩

def coreUseFrom {g : OriginalQualifications m} {p : RepresentationPoint m g}
    (u : RepresentationUse p) : CoreUse (coreFrom p) :=
  ⟨u.response,u.retained,u.productRole,u.productWitness⟩

variable {c : ResponseCore m}

def inputCharge (u : CoreUse c) : AASC.SMChargeAttachment.ChargeClass m.chargeSite :=
  chargeClass m.chargeSite (m.responseCharge c.A.val u.response)

/-- ORIGINAL action-square comparison, at the full original answer quotient. -/
def WitnessComparison (c : ResponseCore m) (i : m.responseSource.ParticleLocalIndex)
    (e : m.responseSource.E i) (v : m.V c.A.val i) : Prop :=
  ∀ (r : LedgerRole) (q : m.chargeSite.Query r),
    (m.chargeSite.answerEq r q).r (m.responseSource.W_R i e r q) (m.algebraRead c.A.val i v r q)

theorem original_input_has_witness_comparison (u : CoreUse c) :
    WitnessComparison c u.response.index u.response.original u.response.realized :=
  m.alphaPreserves c.A.val u.response.index u.response.original u.response.realized u.response.realization

/-- The actual original charge-relevant action family, admission and partial
source/native domains are fixed before any AbResp erasure/success criterion.
The action square and domain lift are received ORIGINAL licensed realization
laws (PSM3 quotient/action/domain compatibility), not consequences of merely
naming a function or alpha preservation. No commutativity is an input here. -/
structure ChargeActions (c : ResponseCore m) where
  Action : Type
  originalAdmission : Action → Type
  SourceDomain : Action → (i : m.responseSource.ParticleLocalIndex) → m.responseSource.E i → Type
  sourceAct : (a : Action) → (i : m.responseSource.ParticleLocalIndex) →
    (e : m.responseSource.E i) → SourceDomain a i e → m.responseSource.E i
  NativeDomain : Action → (i : m.responseSource.ParticleLocalIndex) → m.V c.A.val i → Type
  nativeAct : (a : Action) → (i : m.responseSource.ParticleLocalIndex) →
    (v : m.V c.A.val i) → NativeDomain a i v → m.V c.A.val i
  domainLift : ∀ (a : Action), originalAdmission a →
    ∀ (i : m.responseSource.ParticleLocalIndex) (e : m.responseSource.E i) (v : m.V c.A.val i),
    WitnessComparison c i e v → SourceDomain a i e → Nonempty (NativeDomain a i v)
  actionSquare : ∀ (a : Action), originalAdmission a →
    ∀ (i : m.responseSource.ParticleLocalIndex) (e : m.responseSource.E i) (v : m.V c.A.val i),
    WitnessComparison c i e v → ∀ (sd : SourceDomain a i e) (nd : NativeDomain a i v),
    WitnessComparison c i (sourceAct a i e sd) (nativeAct a i v nd)

variable {s : ChargeActions c}

/-- BOTH source action orders, with original domains and no erasure field. -/
structure SourceRequest (s : ChargeActions c) where
  input : CoreUse c
  a : s.Action
  b : s.Action
  aAdmission : s.originalAdmission a
  bAdmission : s.originalAdmission b
  sourceB : s.SourceDomain b input.response.index input.response.original
  sourceAfterB : s.SourceDomain a input.response.index
    (s.sourceAct b input.response.index input.response.original sourceB)
  sourceA : s.SourceDomain a input.response.index input.response.original
  sourceAfterA : s.SourceDomain b input.response.index
    (s.sourceAct a input.response.index input.response.original sourceA)

def sourceAB (r : SourceRequest s) : m.responseSource.E r.input.response.index :=
  s.sourceAct r.a r.input.response.index
    (s.sourceAct r.b r.input.response.index r.input.response.original r.sourceB) r.sourceAfterB

def sourceBA (r : SourceRequest s) : m.responseSource.E r.input.response.index :=
  s.sourceAct r.b r.input.response.index
    (s.sourceAct r.a r.input.response.index r.input.response.original r.sourceA) r.sourceAfterA

/-- Actual native domain witnesses, again with no commutator-erasure filter. -/
structure NativeLift (r : SourceRequest s) where
  nativeB : s.NativeDomain r.b r.input.response.index r.input.response.realized
  nativeAfterB : s.NativeDomain r.a r.input.response.index
    (s.nativeAct r.b r.input.response.index r.input.response.realized nativeB)
  nativeA : s.NativeDomain r.a r.input.response.index r.input.response.realized
  nativeAfterA : s.NativeDomain r.b r.input.response.index
    (s.nativeAct r.a r.input.response.index r.input.response.realized nativeA)

def nativeAB {r : SourceRequest s} (n : NativeLift r) : m.V c.A.val r.input.response.index :=
  s.nativeAct r.a r.input.response.index
    (s.nativeAct r.b r.input.response.index r.input.response.realized n.nativeB) n.nativeAfterB

def nativeBA {r : SourceRequest s} (n : NativeLift r) : m.V c.A.val r.input.response.index :=
  s.nativeAct r.b r.input.response.index
    (s.nativeAct r.a r.input.response.index r.input.response.realized n.nativeA) n.nativeAfterA

/-- Coverage is derived BEFORE erasure from original domain/action laws. The
result is Nonempty, never a chosen global lift or source preimage. -/
theorem every_original_source_request_has_native_lift (r : SourceRequest s) : Nonempty (NativeLift r) := by
  have initial := original_input_has_witness_comparison r.input
  cases s.domainLift r.b r.bAdmission r.input.response.index r.input.response.original
      r.input.response.realized initial r.sourceB with
  | intro nb =>
    have afterB := s.actionSquare r.b r.bAdmission r.input.response.index r.input.response.original
      r.input.response.realized initial r.sourceB nb
    cases s.domainLift r.a r.aAdmission r.input.response.index
        (s.sourceAct r.b r.input.response.index r.input.response.original r.sourceB)
        (s.nativeAct r.b r.input.response.index r.input.response.realized nb) afterB r.sourceAfterB with
    | intro nab =>
      cases s.domainLift r.a r.aAdmission r.input.response.index r.input.response.original
          r.input.response.realized initial r.sourceA with
      | intro na =>
        have afterA := s.actionSquare r.a r.aAdmission r.input.response.index r.input.response.original
          r.input.response.realized initial r.sourceA na
        cases s.domainLift r.b r.bAdmission r.input.response.index
            (s.sourceAct r.a r.input.response.index r.input.response.original r.sourceA)
            (s.nativeAct r.a r.input.response.index r.input.response.realized na) afterA r.sourceAfterA with
        | intro nba => exact ⟨⟨nb,nab,na,nba⟩⟩

theorem AB_action_square {r : SourceRequest s} (n : NativeLift r) :
    WitnessComparison c r.input.response.index (sourceAB r) (nativeAB n) :=
  s.actionSquare r.a r.aAdmission r.input.response.index
    (s.sourceAct r.b r.input.response.index r.input.response.original r.sourceB)
    (s.nativeAct r.b r.input.response.index r.input.response.realized n.nativeB)
    (s.actionSquare r.b r.bAdmission r.input.response.index r.input.response.original
      r.input.response.realized (original_input_has_witness_comparison r.input) r.sourceB n.nativeB)
    r.sourceAfterB n.nativeAfterB

theorem BA_action_square {r : SourceRequest s} (n : NativeLift r) :
    WitnessComparison c r.input.response.index (sourceBA r) (nativeBA n) :=
  s.actionSquare r.b r.bAdmission r.input.response.index
    (s.sourceAct r.a r.input.response.index r.input.response.original r.sourceA)
    (s.nativeAct r.a r.input.response.index r.input.response.realized n.nativeA)
    (s.actionSquare r.a r.aAdmission r.input.response.index r.input.response.original
      r.input.response.realized (original_input_has_witness_comparison r.input) r.sourceA n.nativeA)
    r.sourceAfterA n.nativeAfterA

def sourceReplyAB (r : SourceRequest s) (role : LedgerRole) (q : m.chargeSite.Query role) :=
  m.responseSource.W_R r.input.response.index (sourceAB r) role q

def sourceReplyBA (r : SourceRequest s) (role : LedgerRole) (q : m.chargeSite.Query role) :=
  m.responseSource.W_R r.input.response.index (sourceBA r) role q

def nativeReplyAB {r : SourceRequest s} (n : NativeLift r) (role : LedgerRole) (q : m.chargeSite.Query role) :=
  m.algebraRead c.A.val r.input.response.index (nativeAB n) role q

def nativeReplyBA {r : SourceRequest s} (n : NativeLift r) (role : LedgerRole) (q : m.chargeSite.Query role) :=
  m.algebraRead c.A.val r.input.response.index (nativeBA n) role q

/-- ORIGINAL source erasure test over the WHOLE fixed request family. -/
def SourceAbResp (s : ChargeActions c) (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) : Prop :=
  ∀ r : SourceRequest s, inputCharge r.input = ch →
    ∀ role q, (m.chargeSite.answerEq role q).r (sourceReplyAB r role q) (sourceReplyBA r role q)

/-- Native qualification criterion, with all actual lifts and all original
queries. No empty target-domain choice can erase a required source request. -/
def NativeAbResp (s : ChargeActions c) (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) : Prop :=
  ∀ r : SourceRequest s, inputCharge r.input = ch → ∀ n : NativeLift r,
    ∀ role q, (m.chargeSite.answerEq role q).r (nativeReplyAB n role q) (nativeReplyBA n role q)

theorem original_source_erasure_derives_native_AbResp
    (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) (h : SourceAbResp s ch) : NativeAbResp s ch := by
  intro r same n role q
  exact (m.chargeSite.answerEq role q).trans ((m.chargeSite.answerEq role q).symm (AB_action_square n role q))
    ((m.chargeSite.answerEq role q).trans (h r same role q) (BA_action_square n role q))

theorem native_AbResp_reflects_original_source_erasure
    (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) (h : NativeAbResp s ch) : SourceAbResp s ch := by
  intro r same role q
  cases every_original_source_request_has_native_lift r with
  | intro n =>
    exact (m.chargeSite.answerEq role q).trans (AB_action_square n role q)
      ((m.chargeSite.answerEq role q).trans (h r same n role q)
        ((m.chargeSite.answerEq role q).symm (BA_action_square n role q)))

theorem original_AbResp_clause_is_received_exactly
    (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) :
    SourceAbResp s ch ↔ NativeAbResp s ch :=
  ⟨original_source_erasure_derives_native_AbResp ch,native_AbResp_reflects_original_source_erasure ch⟩

def coordinateReplyAB (Q : ChargeCoordinate m.chargeSite) (r : SourceRequest s)
    (role : LedgerRole) (q : m.chargeSite.Query role) :=
  Q.read (Q.Q (chargeClass m.chargeSite ⟨r.input.response.index,sourceAB r⟩)) role q

def coordinateReplyBA (Q : ChargeCoordinate m.chargeSite) (r : SourceRequest s)
    (role : LedgerRole) (q : m.chargeSite.Query role) :=
  Q.read (Q.Q (chargeClass m.chargeSite ⟨r.input.response.index,sourceBA r⟩)) role q

theorem AB_coordinate_readback_is_actual_native (Q : ChargeCoordinate m.chargeSite)
    {r : SourceRequest s} (n : NativeLift r) (role : LedgerRole) (q : m.chargeSite.Query role) :
    coordinateReplyAB Q r role q = Quotient.mk (m.chargeSite.answerEq role q) (nativeReplyAB n role q) :=
  (Q.readback _ role q).trans ((source_charge_readback m.chargeSite _ role q).trans
    (Quotient.sound (AB_action_square n role q)))

theorem BA_coordinate_readback_is_actual_native (Q : ChargeCoordinate m.chargeSite)
    {r : SourceRequest s} (n : NativeLift r) (role : LedgerRole) (q : m.chargeSite.Query role) :
    coordinateReplyBA Q r role q = Quotient.mk (m.chargeSite.answerEq role q) (nativeReplyBA n role q) :=
  (Q.readback _ role q).trans ((source_charge_readback m.chargeSite _ role q).trans
    (Quotient.sound (BA_action_square n role q)))

theorem source_AbResp_derives_coordinate_cross_order_equality (Q : ChargeCoordinate m.chargeSite)
    (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) (h : SourceAbResp s ch)
    (r : SourceRequest s) (same : inputCharge r.input = ch) (role : LedgerRole) (q : m.chargeSite.Query role) :
    coordinateReplyAB Q r role q = coordinateReplyBA Q r role q := by
  cases every_original_source_request_has_native_lift r with
  | intro n =>
    exact (AB_coordinate_readback_is_actual_native Q n role q).trans
      ((Quotient.sound ((original_source_erasure_derives_native_AbResp ch h) r same n role q)).trans
        (BA_coordinate_readback_is_actual_native Q n role q).symm)

/-- A detected actual commutator, on the same request family. No source erasure
or positive qualification premise is needed to construct or use this witness. -/
structure NativeResidue (s : ChargeActions c) where
  request : SourceRequest s
  lift : NativeLift request
  role : LedgerRole
  query : m.chargeSite.Query role
  detected : ¬ (m.chargeSite.answerEq role query).r
    (nativeReplyAB lift role query) (nativeReplyBA lift role query)

theorem actual_commutator_residue_refutes_native_AbResp (w : NativeResidue s) :
    ¬ NativeAbResp s (inputCharge w.request.input) :=
  fun h => w.detected (h w.request rfl w.lift w.role w.query)

theorem actual_commutator_residue_refutes_original_AbResp (w : NativeResidue s) :
    ¬ SourceAbResp s (inputCharge w.request.input) :=
  fun h => actual_commutator_residue_refutes_native_AbResp w
    (original_source_erasure_derives_native_AbResp _ h)

/-- The Type-valued native AbResp field means the operational guard above,
not an arbitrary flag. Only this PSM4 qualifier clause is installed here. -/
def AbRespWitness (s : ChargeActions c) (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) : Type :=
  Subtype (fun _ : Unit => NativeAbResp s ch)

def installAbResp (C : AbelianRefinement m.chargeSite) (s : ChargeActions c) : AbelianRefinement m.chargeSite :=
  {C with AbResp := AbRespWitness s}

def sourceAbelianWitness (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite)
    (h : SourceAbResp s ch) : AbRespWitness s ch :=
  ⟨(),original_source_erasure_derives_native_AbResp ch h⟩

theorem installed_AbResp_is_original_qualifier_exactly (C : AbelianRefinement m.chargeSite)
    (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) :
    Nonempty ((installAbResp C s).AbResp ch) ↔ SourceAbResp s ch := by
  constructor
  · intro witness
    cases witness with
    | intro w => exact native_AbResp_reflects_original_source_erasure ch w.property
  · intro h
    exact ⟨sourceAbelianWitness ch h⟩

theorem actual_residue_blocks_installed_qualification (C : AbelianRefinement m.chargeSite)
    (w : NativeResidue s) : ¬ Nonempty ((installAbResp C s).AbResp (inputCharge w.request.input)) := by
  intro h
  exact actual_commutator_residue_refutes_original_AbResp w
    ((installed_AbResp_is_original_qualifier_exactly C _).mp h)

/-- Concrete join to560, preserving its actual richer Ratio family. Receiving
whole original PSM4/SR2/SR3 qualifications on this object remains separate. -/
def joinedRefinement {g : OriginalQualifications m} {p : RepresentationPoint m g}
    (relative : AASC.SMRelativePresentation.OriginalRelativeSource p) (actions : ChargeActions (coreFrom p)) :
    AbelianRefinement m.chargeSite := installAbResp (AASC.SMRelativePresentation.richRefinement relative) actions

theorem joined_packet_keeps_actual_native_ratio {g : OriginalQualifications m} {p : RepresentationPoint m g}
    (relative : AASC.SMRelativePresentation.OriginalRelativeSource p) (actions : ChargeActions (coreFrom p)) :
    (joinedRefinement relative actions).Ratio = AASC.SMRelativePresentation.Ratio relative := rfl

theorem joined_packet_AbResp_is_original_source_clause {g : OriginalQualifications m} {p : RepresentationPoint m g}
    (relative : AASC.SMRelativePresentation.OriginalRelativeSource p) (actions : ChargeActions (coreFrom p))
    (ch : AASC.SMChargeAttachment.ChargeClass m.chargeSite) :
    Nonempty ((joinedRefinement relative actions).AbResp ch) ↔ SourceAbResp actions ch :=
  installed_AbResp_is_original_qualifier_exactly (AASC.SMRelativePresentation.richRefinement relative) ch

end AASC.SMAbelianAction
