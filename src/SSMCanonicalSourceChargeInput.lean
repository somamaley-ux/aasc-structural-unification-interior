import SSMOriginalChargeNormalization

/-! Direct repair of the ORIGINAL SR4 charge-input binding.
The feature/operand/query inventory and both readers below are computed from
actual accepted556 source data. No new observer, empty BeforeDomain, status
filter, scalar hypothesis, or target-survival flag chooses the charge channel.
The protocol extension consumes that channel as a mandatory summand.
This is unary operand charge-input coverage only: joint relative/periodic/lattice
operation tests and all downstream guards remain separate original duties. -/
namespace AASC.SMSourceChargeInput
open AASC.SMA5 AASC.SMChargeAttachment
set_option autoImplicit false
variable {I : Type} {D : I} {y : OriginalYD I D}
  {m : SourceModules y} {g : OriginalQualifications m}

inductive SourceFeature (p : RepresentationPoint m g) : Type where
  | coordinate : CoordinateUse p → SourceFeature p
  | ratio : RatioUse p → SourceFeature p
  | character : CharacterUse p → SourceFeature p
  | lattice : LatticeUse p → SourceFeature p

def SourceOperand {p : RepresentationPoint m g} : SourceFeature p → Type
  | .coordinate _ => Unit
  | .ratio _ => Bool
  | .character _ => Unit
  | .lattice _ => Unit

def operandUse {p : RepresentationPoint m g} : (f : SourceFeature p) → SourceOperand f → RepresentationUse p
  | .coordinate u, _ => u
  | .ratio u, false => u.left
  | .ratio u, true => u.right
  | .character u, _ => u.source
  | .lattice u, _ => u.source

/-- The ORIGINAL input inventory. Every existing role/query is retained for
each actual source operand. The actual feature and all its Type-valued witness
receipts are stored, not replaced by an old charge quotient class. -/
structure NativeRequest (p : RepresentationPoint m g) where
  feature : SourceFeature p
  operand : SourceOperand feature
  role : LedgerRole
  query : m.chargeSite.Query role

variable {p : RepresentationPoint m g}

def requestUse (q : NativeRequest p) : RepresentationUse p := operandUse q.feature q.operand

def originalInput (q : NativeRequest p) : m.Response p.parent.val.A.val := (requestUse q).response

def originalIndex (q : NativeRequest p) : m.responseSource.ParticleLocalIndex := (originalInput q).index

def originalE (q : NativeRequest p) : m.responseSource.E (originalIndex q) := (originalInput q).original

def realizedV (q : NativeRequest p) : m.V p.parent.val.A.val (originalIndex q) := (originalInput q).realized

def actualAlpha (q : NativeRequest p) :
    m.alpha p.parent.val.A.val (originalIndex q) (originalE q) (realizedV q) := (originalInput q).realization

def actualProductRole (q : NativeRequest p) :
    m.ProductRole p.parent.val.sectors p.parent.val.product p.parent.val.coupled := (requestUse q).productRole

def actualProductReceipt (q : NativeRequest p) :
    m.productIncidence p.parent.val.sectors p.parent.val.product p.parent.val.coupled
      p.parent.val.A.val (originalInput q) (actualProductRole q) := (requestUse q).productWitness

abbrev NativeAnswer (q : NativeRequest p) := m.chargeSite.Answer q.role q.query
abbrev NativeAnswerClass (q : NativeRequest p) := Quotient (m.chargeSite.answerEq q.role q.query)

/-- Independent ORIGINAL pre-linear E/W_R answer. -/
def originalEReply (q : NativeRequest p) : NativeAnswer q :=
  m.chargeSite.rawRead (m.responseCharge p.parent.val.A.val (originalInput q)) q.role q.query

/-- Independent ORIGINAL algebraic V answer on this actual alpha incidence. -/
def originalVReply (q : NativeRequest p) : NativeAnswer q :=
  m.responseChargeRead p.parent.val.A.val (originalInput q) q.role q.query

/-- The actual original native PSM4 Q operation and reader, not a supplied new
function with a charge-channel name. -/
def canonicalChargeReply (q : NativeRequest p) : NativeAnswerClass q :=
  p.parent.val.C.val.Q.read
    (p.parent.val.C.val.Q.Q (responseChargeClass p (originalInput q))) q.role q.query

def originalVReplyClass (q : NativeRequest p) : NativeAnswerClass q :=
  Quotient.mk (m.chargeSite.answerEq q.role q.query) (originalVReply q)

theorem actual_E_to_V_witness_equivalence (q : NativeRequest p) :
    (m.chargeSite.answerEq q.role q.query).r (originalEReply q) (originalVReply q) :=
  m.responseChargeReadback p.parent.val.A.val (originalInput q) q.role q.query

theorem canonical_charge_reply_matches_original_E (q : NativeRequest p) :
    canonicalChargeReply q = Quotient.mk (m.chargeSite.answerEq q.role q.query) (originalEReply q) :=
  (p.parent.val.C.val.Q.readback (responseChargeClass p (originalInput q)) q.role q.query).trans
    (source_charge_readback m.chargeSite
      (m.responseCharge p.parent.val.A.val (originalInput q)) q.role q.query)

theorem canonical_charge_reply_matches_original_V (q : NativeRequest p) :
    canonicalChargeReply q = originalVReplyClass q :=
  (canonical_charge_reply_matches_original_E q).trans (Quotient.sound (actual_E_to_V_witness_equivalence q))

/-- Computed audit output retains the COMPLETE request and unquotiented
original V answer outside the coordinate-answer quotient. No desired equality
or new success flag is supplied as an output constructor premise. -/
abbrev SourceReadout (p : RepresentationPoint m g) :=
  Σ q : NativeRequest p, NativeAnswer q × NativeAnswerClass q

def evaluate (q : NativeRequest p) : SourceReadout p := ⟨q,originalVReply q,canonicalChargeReply q⟩

theorem evaluate_keeps_whole_request (q : NativeRequest p) : (evaluate q).1 = q := rfl

theorem evaluate_keeps_original_E_and_V (q : NativeRequest p) :
    originalE (evaluate q).1 = originalE q ∧ realizedV (evaluate q).1 = realizedV q := ⟨rfl,rfl⟩

theorem evaluate_keeps_actual_alpha (q : NativeRequest p) : actualAlpha (evaluate q).1 = actualAlpha q := rfl

theorem evaluate_keeps_actual_product_receipt (q : NativeRequest p) :
    actualProductReceipt (evaluate q).1 = actualProductReceipt q := rfl

theorem evaluate_keeps_unquotiented_original_answer (q : NativeRequest p) :
    (evaluate q).2.1 = originalVReply q := rfl

def coordinateRequest (u : CoordinateUse p) (r : LedgerRole) (q : m.chargeSite.Query r) : NativeRequest p :=
  ⟨.coordinate u,(),r,q⟩

def ratioLeftRequest (u : RatioUse p) (r : LedgerRole) (q : m.chargeSite.Query r) : NativeRequest p :=
  ⟨.ratio u,false,r,q⟩

def ratioRightRequest (u : RatioUse p) (r : LedgerRole) (q : m.chargeSite.Query r) : NativeRequest p :=
  ⟨.ratio u,true,r,q⟩

def characterRequest (u : CharacterUse p) (r : LedgerRole) (q : m.chargeSite.Query r) : NativeRequest p :=
  ⟨.character u,(),r,q⟩

def latticeRequest (u : LatticeUse p) (r : LedgerRole) (q : m.chargeSite.Query r) : NativeRequest p :=
  ⟨.lattice u,(),r,q⟩

theorem ratio_requests_keep_both_actual_operands (u : RatioUse p) (r : LedgerRole) (q : m.chargeSite.Query r) :
    requestUse (ratioLeftRequest u r q) = u.left ∧ requestUse (ratioRightRequest u r q) = u.right := ⟨rfl,rfl⟩

theorem character_request_keeps_complete_original_readiness (u : CharacterUse p)
    (r : LedgerRole) (q : m.chargeSite.Query r) :
    (characterRequest u r q).feature = .character u := rfl

theorem lattice_request_keeps_complete_original_readiness (u : LatticeUse p)
    (r : LedgerRole) (q : m.chargeSite.Query r) :
    (latticeRequest u r q).feature = .lattice u := rfl

/-- Each constructor retains the EXACT original probe without any outcome,
readiness-success or downstream-standing filter. -/
theorem original_query_is_not_filtered (f : SourceFeature p) (a : SourceOperand f)
    (r : LedgerRole) (q : m.chargeSite.Query r) :
    canonicalChargeReply (⟨f,a,r,q⟩ : NativeRequest p) =
      Quotient.mk (m.chargeSite.answerEq r q)
        (m.responseChargeRead p.parent.val.A.val (operandUse f a).response r q) :=
  canonical_charge_reply_matches_original_V ⟨f,a,r,q⟩

/-- Underlying original retained-response coverage is received from the actual
source product-incidence theorem, not a chosen representative/parent. -/
theorem every_retained_response_has_source_bound_request (p : RepresentationPoint m g)
    (z : m.Response p.parent.val.A.val) (retained : m.retainedResponse p.parent.val.A.val z)
    (r : LedgerRole) (q : m.chargeSite.Query r) :
    Nonempty {u : CoordinateUse p // u.response = z ∧
      canonicalChargeReply (coordinateRequest u r q) =
        Quotient.mk (m.chargeSite.answerEq r q) (m.responseChargeRead p.parent.val.A.val z r q)} := by
  cases original_retained_response_has_source_charge_use p z retained with
  | intro w =>
    cases w with
    | mk u same =>
      exact ⟨⟨u,same,(canonical_charge_reply_matches_original_V (coordinateRequest u r q)).trans
        (congrArg (fun t => Quotient.mk (m.chargeSite.answerEq r q)
          (m.responseChargeRead p.parent.val.A.val t r q)) same)⟩⟩

theorem every_original_ratio_has_both_source_bound_requests (p : RepresentationPoint m g)
    (x z : m.Response p.parent.val.A.val)
    (hx : m.retainedResponse p.parent.val.A.val x) (hz : m.retainedResponse p.parent.val.A.val z)
    (w : p.parent.val.C.val.Ratio (responseChargeClass p x) (responseChargeClass p z))
    (r : LedgerRole) (q : m.chargeSite.Query r) (s : LedgerRole) (t : m.chargeSite.Query s) :
    Nonempty {u : RatioUse p // u.left.response = x ∧ u.right.response = z ∧
      canonicalChargeReply (ratioLeftRequest u r q) =
        Quotient.mk (m.chargeSite.answerEq r q) (m.responseChargeRead p.parent.val.A.val x r q) ∧
      canonicalChargeReply (ratioRightRequest u s t) =
        Quotient.mk (m.chargeSite.answerEq s t) (m.responseChargeRead p.parent.val.A.val z s t)} := by
  cases original_supported_ratio_enters_projected_domain p x z hx hz w with
  | intro witness =>
    cases witness with
    | mk u same =>
      exact ⟨⟨u,same.1,same.2,
        (canonical_charge_reply_matches_original_V (ratioLeftRequest u r q)).trans
          (congrArg (fun a => Quotient.mk (m.chargeSite.answerEq r q)
            (m.responseChargeRead p.parent.val.A.val a r q)) same.1),
        (canonical_charge_reply_matches_original_V (ratioRightRequest u s t)).trans
          (congrArg (fun a => Quotient.mk (m.chargeSite.answerEq s t)
            (m.responseChargeRead p.parent.val.A.val a s t)) same.2)⟩⟩

theorem every_original_periodic_use_has_source_bound_request (p : RepresentationPoint m g)
    (z : m.Response p.parent.val.A.val) (hz : m.retainedResponse p.parent.val.A.val z)
    (w : p.parent.val.C.val.U1Like (responseChargeClass p z))
    (r : LedgerRole) (q : m.chargeSite.Query r) :
    Nonempty {u : CharacterUse p // u.source.response = z ∧
      canonicalChargeReply (characterRequest u r q) =
        Quotient.mk (m.chargeSite.answerEq r q) (m.responseChargeRead p.parent.val.A.val z r q)} := by
  cases original_supported_character_enters_projected_domain p z hz w with
  | intro witness =>
    cases witness with
    | mk u same =>
      exact ⟨⟨u,same,(canonical_charge_reply_matches_original_V (characterRequest u r q)).trans
        (congrArg (fun a => Quotient.mk (m.chargeSite.answerEq r q)
          (m.responseChargeRead p.parent.val.A.val a r q)) same)⟩⟩

theorem every_original_lattice_use_has_source_bound_request (p : RepresentationPoint m g)
    (z : m.Response p.parent.val.A.val) (hz : m.retainedResponse p.parent.val.A.val z)
    (entry : p.parent.val.C.val.Lambda.Entry)
    (member : p.parent.val.C.val.Lambda.member entry (responseChargeClass p z))
    (ready : p.parent.val.C.val.Lambda.ready entry) (r : LedgerRole) (q : m.chargeSite.Query r) :
    Nonempty {u : LatticeUse p // u.source.response = z ∧ u.entry = entry ∧
      canonicalChargeReply (latticeRequest u r q) =
        Quotient.mk (m.chargeSite.answerEq r q) (m.responseChargeRead p.parent.val.A.val z r q)} := by
  cases original_supported_lattice_enters_projected_domain p z hz entry member ready with
  | intro witness =>
    cases witness with
    | mk u same =>
      exact ⟨⟨u,same.1,same.2,(canonical_charge_reply_matches_original_V (latticeRequest u r q)).trans
        (congrArg (fun a => Quotient.mk (m.chargeSite.answerEq r q)
          (m.responseChargeRead p.parent.val.A.val a r q)) same.1)⟩⟩

/-- A consumed protocol with a MANDATORY computed charge branch. Additional
questions/replies remain independent of the old charge quotient and may contain
original downstream graphs/statuses. No completeness or survival is inferred
from supplying this additional family, which may be optional. -/
abbrev ProtocolQuestion (p : RepresentationPoint m g) (Downstream : Type) := Sum (NativeRequest p) Downstream

def ProtocolAnswer {Downstream : Type} (Answer : Downstream → Type) : ProtocolQuestion p Downstream → Type
  | .inl q => NativeAnswerClass q
  | .inr q => Answer q

def sourceProtocolReply {Downstream : Type} (Answer : Downstream → Type)
    (downstreamReply : (q : Downstream) → Answer q) :
    (q : ProtocolQuestion p Downstream) → ProtocolAnswer Answer q
  | .inl q => canonicalChargeReply q
  | .inr q => downstreamReply q

def includeChargeRequest {Downstream : Type} (q : NativeRequest p) : ProtocolQuestion p Downstream := .inl q

theorem charge_embedding_retains_exact_inventory {Downstream : Type} (a b : NativeRequest p)
    (same : (includeChargeRequest a : ProtocolQuestion p Downstream) = includeChargeRequest b) : a = b :=
  Sum.inl.inj same

theorem consumed_charge_channel_is_the_computed_native_reader {Downstream : Type}
    (Answer : Downstream → Type) (downstreamReply : (q : Downstream) → Answer q) (q : NativeRequest p) :
    sourceProtocolReply Answer downstreamReply (includeChargeRequest q) = canonicalChargeReply q := rfl

theorem consumed_charge_channel_matches_original_source {Downstream : Type}
    (Answer : Downstream → Type) (downstreamReply : (q : Downstream) → Answer q) (q : NativeRequest p) :
    sourceProtocolReply Answer downstreamReply (includeChargeRequest q) = originalVReplyClass q :=
  canonical_charge_reply_matches_original_V q

theorem independent_downstream_reply_is_unchanged {Downstream : Type}
    (Answer : Downstream → Type) (downstreamReply : (q : Downstream) → Answer q) (q : Downstream) :
    sourceProtocolReply (p := p) Answer downstreamReply (.inr q) = downstreamReply q := rfl

theorem consumed_protocol_covers_every_source_operand_query {Downstream : Type}
    (Answer : Downstream → Type) (downstreamReply : (q : Downstream) → Answer q)
    (f : SourceFeature p) (a : SourceOperand f) (r : LedgerRole) (q : m.chargeSite.Query r) :
    sourceProtocolReply Answer downstreamReply (includeChargeRequest (⟨f,a,r,q⟩ : NativeRequest p)) =
      Quotient.mk (m.chargeSite.answerEq r q)
        (m.responseChargeRead p.parent.val.A.val (operandUse f a).response r q) :=
  consumed_charge_channel_matches_original_source Answer downstreamReply ⟨f,a,r,q⟩

end AASC.SMSourceChargeInput
