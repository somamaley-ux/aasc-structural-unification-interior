import SSMOriginalJointConsumer

/-! Source-first PSM4 unit-orbit normalization. The descriptor is the actual
unit relating displayed Q and coupling to a fixed original witness presentation.
Its skin relation is populated before the original qualification is received.
All inherited A4 response probes and combined-response coordinates are tested.
This is not full SR4 shared-ledger completeness, a new qualification transport,
or a proof that an independent physical coupling is calibrated by gQ. -/
namespace AASC.SMAuthoritativeNormalization
open AASC.SMA5 AASC.SMChargeAttachment AASC.SMChargeNormalization
  AASC.SMAuthoritativeRatio AASC.SMAbelianAction
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D} {m : SourceModules y}
  {site : ChargeWitnessSite y}

/-- Constructed unit-orbit presentations of the SAME original charge ledger.
The full source domain precedes a choice of presentation; it is never indexed
by a successful-only probe test or by the normalization to be proved. -/
abbrev Description (Q : ChargeCoordinate site) [Monoid Q.Carrier] := Units Q.Carrier

def displayedQ (Q : ChargeCoordinate site) [Monoid Q.Carrier] (u : Description Q) :
    ChargeCoordinate site := rescaleCoordinate Q u

def displayedCoupling (Q : ChargeCoordinate site) [Monoid Q.Carrier]
    (baseCoupling : Q.Carrier) (u : Description Q) : Q.Carrier := rescaleCoupling u baseCoupling

/-- PSM4 Def4.3 on the actual unit orbit: inherited original charge-probe
agreement together with the actual combined coordinate. No finished skin arrow,
SR4 predicate, covariance equation or newly qualified point is an input. -/
def sourceSkin (Q : ChargeCoordinate site) [Monoid Q.Carrier]
    (baseCoupling : Q.Carrier) (u v : Description Q) : Type :=
  PLift ((∀ (c : ChargeClass site) (r : LedgerRole) (p : site.Query r),
    (displayedQ Q u).read ((displayedQ Q u).Q c) r p =
      (displayedQ Q v).read ((displayedQ Q v).Q c) r p) ∧
    ∀ c : ChargeClass site,
      displayedCoupling Q baseCoupling u * (show Q.Carrier from (displayedQ Q u).Q c) =
        displayedCoupling Q baseCoupling v * (show Q.Carrier from (displayedQ Q v).Q c))

theorem every_inherited_original_probe_is_preserved (Q : ChargeCoordinate site)
    [Monoid Q.Carrier] (u : Description Q) (c : ChargeClass site)
    (r : LedgerRole) (p : site.Query r) :
    (displayedQ Q u).read ((displayedQ Q u).Q c) r p = chargeRead site r p c :=
  rescaled_coordinate_preserves_original_charge_reply Q u c r p

theorem displayed_pair_preserves_combined_response (Q : ChargeCoordinate site)
    [Monoid Q.Carrier] (baseCoupling : Q.Carrier) (u : Description Q) (c : ChargeClass site) :
    displayedCoupling Q baseCoupling u * (show Q.Carrier from (displayedQ Q u).Q c) = baseCoupling * Q.Q c :=
  original_coupling_charge_response_is_preserved u baseCoupling (Q.Q c)

/-- The normalization arrow is DERIVED from inverse laws and original readback.
It is not supplied as an admission certificate. -/
def unitArrow (Q : ChargeCoordinate site) [Monoid Q.Carrier]
    (baseCoupling : Q.Carrier) (u v : Description Q) : sourceSkin Q baseCoupling u v :=
  ⟨⟨fun c r p =>
    (every_inherited_original_probe_is_preserved Q u c r p).trans
      (every_inherited_original_probe_is_preserved Q v c r p).symm,
    fun c => (displayed_pair_preserves_combined_response Q baseCoupling u c).trans
      (displayed_pair_preserves_combined_response Q baseCoupling v c).symm⟩⟩

/-- Install the SOURCE carrier BEFORE qualification, as in565's authoritative
Ratio construction. Other source fields, whole original ratio/readiness witnesses
and guard flags are retained. Qualification of an opaque predecessor is not used. -/
def sourceRest (rest : OriginalChargeRest site) [Monoid rest.Q.Carrier]
    (baseCoupling : rest.Q.Carrier) : OriginalChargeRest site :=
  { rest with
    NormalizationDescription := Description rest.Q
    normalizationSkin := sourceSkin rest.Q baseCoupling }

theorem source_rest_keeps_original_features (rest : OriginalChargeRest site)
    [Monoid rest.Q.Carrier] (baseCoupling : rest.Q.Carrier) :
    (sourceRest rest baseCoupling).Q = rest.Q ∧
    (sourceRest rest baseCoupling).AbResp = rest.AbResp ∧
    (sourceRest rest baseCoupling).Neutral = rest.Neutral ∧
    (sourceRest rest baseCoupling).ConjCh = rest.ConjCh ∧
    (sourceRest rest baseCoupling).Lambda = rest.Lambda ∧
    (sourceRest rest baseCoupling).U1Like = rest.U1Like ∧
    (sourceRest rest baseCoupling).anomalyGuardFail = rest.anomalyGuardFail ∧
    (sourceRest rest baseCoupling).vacuumGuardFail = rest.vacuumGuardFail :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {c : ResponseCore m} {g : OriginalQualifications m}
  (rest : OriginalChargeRest m.chargeSite) [Monoid rest.Q.Carrier]
  (baseCoupling : rest.Q.Carrier) (s : SourceRatioProgramme c)

/-- The old accepted source-defined receiver is reused at this exact source C.
The original PSM4/SR2/SR3 conditions remain explicit upstream modular premises. -/
abbrev QualifiedSource := OriginalSourceQualification g (sourceRest rest baseCoupling) s

def authoritative_normalization_slot_is_source_defined
    (q : QualifiedSource (g := g) rest baseCoupling s)
    (u v : Description rest.Q) :
    (receivePoint q).parent.val.C.val.normalizationSkin u v :=
  unitArrow rest.Q baseCoupling u v


/-- Eliminate the ACTUAL installed authoritative slot. These are original source
observations of its two displayed presentations, not an unrelated skin relation. -/
theorem authoritative_skin_eliminates_to_original_probe_agreement
    (q : QualifiedSource (g := g) rest baseCoupling s) (u v : Description rest.Q)
    (arrow : (receivePoint q).parent.val.C.val.normalizationSkin u v)
    (x : ChargeClass m.chargeSite) (r : LedgerRole) (p : m.chargeSite.Query r) :
    (displayedQ rest.Q u).read ((displayedQ rest.Q u).Q x) r p =
      (displayedQ rest.Q v).read ((displayedQ rest.Q v).Q x) r p := arrow.down.1 x r p

theorem authoritative_skin_eliminates_to_combined_response
    (q : QualifiedSource (g := g) rest baseCoupling s) (u v : Description rest.Q)
    (arrow : (receivePoint q).parent.val.C.val.normalizationSkin u v)
    (x : ChargeClass m.chargeSite) :
    displayedCoupling rest.Q baseCoupling u * (show rest.Q.Carrier from (displayedQ rest.Q u).Q x) =
      displayedCoupling rest.Q baseCoupling v * (show rest.Q.Carrier from (displayedQ rest.Q v).Q x) := arrow.down.2 x

theorem authoritative_ratio_is_still_the_same_source
    (q : QualifiedSource (g := g) rest baseCoupling s) :
    (receivePoint q).parent.val.C.val.Ratio = sourceRatio s := rfl

theorem authoritative_source_payload_is_retained
    (q : QualifiedSource (g := g) rest baseCoupling s) :
    (receivePoint q).parent.val.Z = c.Z ∧
    (receivePoint q).parent.val.V = c.residual ∧
    (receivePoint q).parent.val.DefBase = c.baseline := ⟨rfl,rfl,rfl⟩

/-- Covers every actual original relative application and inherited query,
including its complete original domain and output realization. No ratio token
or output selector is supplied to make this equation hold. -/
theorem actual_ratio_output_readback_survives_normalization
    (q : QualifiedSource (g := g) rest baseCoupling s) (u : Description rest.Q)
    {k : s.Probe} (w : SourceApplication s k) (r : LedgerRole) (p : m.chargeSite.Query r) :
    (displayedQ rest.Q u).read
      ((displayedQ rest.Q u).Q
        (chargeClass m.chargeSite ⟨s.outputIndex k,sourceOutput w⟩)) r p =
      Quotient.mk (m.chargeSite.answerEq r p) (sourceReply w r p) :=
  (authoritative_skin_eliminates_to_original_probe_agreement rest baseCoupling s q u 1
    (authoritative_normalization_slot_is_source_defined rest baseCoupling s q u 1)
    _ r p).trans
    ((every_inherited_original_probe_is_preserved rest.Q 1 _ r p).trans
      (source_charge_readback m.chargeSite ⟨s.outputIndex k,sourceOutput w⟩ r p))

/-- Entire original domain and result of a ratio application remain unchanged;
normalization affects its coordinate reader, not its source operation. -/
theorem normalized_ratio_reply_is_actual_native_reply
    (q : QualifiedSource (g := g) rest baseCoupling s) (u : Description rest.Q)
    {k : s.Probe} (w : SourceApplication s k) (r : LedgerRole) (p : m.chargeSite.Query r) :
    (displayedQ rest.Q u).read
      ((displayedQ rest.Q u).Q
        (chargeClass m.chargeSite ⟨s.outputIndex k,sourceOutput w⟩)) r p =
      Quotient.mk (m.chargeSite.answerEq r p)
        (AASC.SMRelativePresentation.nativeReply (receiveApplication q w) r p) :=
  (actual_ratio_output_readback_survives_normalization rest baseCoupling s q u w r p).trans
    (every_original_application_query_has_native_readback q w r p)

end AASC.SMAuthoritativeNormalization
