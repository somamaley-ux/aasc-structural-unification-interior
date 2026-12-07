import SSMOriginalAnomalyHandoff

/-! Original SR4 Def6.1/Eq13 receiving projection.
The source-owned upstream output/qualification families below are ORIGINAL
conditional module inputs, not newly proved SR2/SR3 producers or target SR4
certificates. Full original output values remain in the source packet.
Consumed source incidence/readers are active, not replaced by qualification flags.
A4 E/W_R and PSM3 V/alpha are received as original qualified output fragments;
the charge site is constructed from E/W_R, and alpha preservation is consumed.
No unique parent, total charge support, compact U1, fixed coupling, or SR4 survival.
-/
namespace AASC.SMChargeAttachment
open AASC.SMA5
set_option autoImplicit false
variable {I : Type} {D : I}

structure ChargeWitnessSite (y : OriginalYD I D) where
  sourceLedger : y.roles.charge y.target
  sameSource : sourceLedger = y.anchors.charge
  Raw : Type
  Query : LedgerRole → Type
  Answer : (r : LedgerRole) → Query r → Type
  answerEq : (r : LedgerRole) → (q : Query r) → Setoid (Answer r q)
  rawRead : Raw → (r : LedgerRole) → (q : Query r) → Answer r q


/-- Consumed fragment of the ORIGINAL A4 response output in the fixed y context.
ParticleLocalIndex records the source's persistence class and its local domain.
E is its pre-linear response carrier; W_R is the original admitted-probe reader,
fixed before charge quotienting. These are original conditional source data,
not a newly claimed unconditional producer or a choice of raw charge label. -/
structure OriginalResponseSource (y : OriginalYD I D) where
  sourceLedger : y.roles.charge y.target
  sameSource : sourceLedger = y.anchors.charge
  ParticleLocalIndex : Type
  E : ParticleLocalIndex → Type
  Query : LedgerRole → Type
  Answer : (r : LedgerRole) → Query r → Type
  answerEq : (r : LedgerRole) → (q : Query r) → Setoid (Answer r q)
  W_R : (i : ParticleLocalIndex) → E i → (r : LedgerRole) → (q : Query r) → Answer r q

/-- The source-entry profile presentation of A4 Defs4.6–4.9. No representative
is selected from a charge class: the actual E witness is retained before quotient. -/
def OriginalResponseSource.chargeSite {y : OriginalYD I D} (s : OriginalResponseSource y) :
    ChargeWitnessSite y where
  sourceLedger := s.sourceLedger
  sameSource := s.sameSource
  Raw := Σ i : s.ParticleLocalIndex, s.E i
  Query := s.Query
  Answer := s.Answer
  answerEq := s.answerEq
  rawRead := fun e => s.W_R e.1 e.2

/-- Actual source/algebraic carrier incidence, retaining both states and the
original alpha receipt. This is not an unconstrained tag on a raw charge label. -/
structure NativeResponse {y : OriginalYD I D} (s : OriginalResponseSource y)
    (V : s.ParticleLocalIndex → Type)
    (alpha : (i : s.ParticleLocalIndex) → s.E i → V i → Type) where
  index : s.ParticleLocalIndex
  original : s.E index
  realized : V index
  realization : alpha index original realized

abbrev ChargeClass {y : OriginalYD I D} (s : ChargeWitnessSite y) :=
  StandingClass (sourceNormalizedRead s.answerEq s.rawRead)

def chargeClass {y : OriginalYD I D} (s : ChargeWitnessSite y) (q : s.Raw) : ChargeClass s :=
  standingClass (sourceNormalizedRead s.answerEq s.rawRead) q

def chargeRead {y : OriginalYD I D} (s : ChargeWitnessSite y) (r : LedgerRole) (q : s.Query r) :
    ChargeClass s → Quotient (s.answerEq r q) :=
  standingRead (sourceNormalizedRead s.answerEq s.rawRead) r q

theorem source_charge_class_exact {y : OriginalYD I D} (s : ChargeWitnessSite y) (a b : s.Raw) :
    chargeClass s a = chargeClass s b ↔ originalStanding s.answerEq s.rawRead a b :=
  (standing_class_eq_iff _ a b).trans (normalized_standing_iff_original _ _ a b)

theorem source_charge_readback {y : OriginalYD I D} (s : ChargeWitnessSite y)
    (a : s.Raw) (r : LedgerRole) (q : s.Query r) :
    chargeRead s r q (chargeClass s a) = Quotient.mk (s.answerEq r q) (s.rawRead a r q) := rfl

structure ChargeCoordinate {y : OriginalYD I D} (s : ChargeWitnessSite y) where
  Carrier : Type
  Q : ChargeClass s → Carrier
  read : Carrier → (r : LedgerRole) → (q : s.Query r) → Quotient (s.answerEq r q)
  readback : ∀ c r q, read (Q c) r q = chargeRead s r q c

structure LatticeData {y : OriginalYD I D} (s : ChargeWitnessSite y) where
  Entry : Type
  member : Entry → ChargeClass s → Type
  ready : Entry → Type

/-- Full ORIGINAL AbRef consumed at its lawful output boundary. Readiness graphs
may be empty. Guard flags remain original downstream markers, never new proofs. -/
structure AbelianRefinement {y : OriginalYD I D} (s : ChargeWitnessSite y) where
  Q : ChargeCoordinate s
  AbResp : ChargeClass s → Type
  NormalizationDescription : Type
  normalizationSkin : NormalizationDescription → NormalizationDescription → Type
  Ratio : ChargeClass s → ChargeClass s → Type
  Neutral : ChargeClass s → Type
  ConjCh : ChargeClass s → ChargeClass s → Type
  Lambda : LatticeData s
  U1Like : ChargeClass s → Type
  anomalyGuardFail : Prop
  vacuumGuardFail : Prop

structure ChargeCoordinates {y : OriginalYD I D} (s : ChargeWitnessSite y) where
  Q : ChargeCoordinate s
  Ratio : ChargeClass s → ChargeClass s → Type
  Lambda : LatticeData s
  U1Like : ChargeClass s → Type

def retainedChargeCoordinates {y : OriginalYD I D} (s : ChargeWitnessSite y)
    (c : AbelianRefinement s) : ChargeCoordinates s := ⟨c.Q,c.Ratio,c.Lambda,c.U1Like⟩

/-- Actual original full output carriers at SAME y, with consumed native readers.
Algebra/Anomaly/Residual/DefBase retain the entire original source objects; this
receiver does not substitute the previously proved partial readout for them.
Original producer qualification is an INPUT below, not inferred from a Type name.
-/
structure SourceModules (y : OriginalYD I D) where
  responseSource : OriginalResponseSource y
  SectorLedger : Type
  ProductStatus : SectorLedger → Type
  CoupledLedger : SectorLedger → Type
  ProductRole : (s : SectorLedger) → ProductStatus s → CoupledLedger s → Type
  Algebra : Type
  algebraQualified : Algebra → Prop
  V : Algebra → responseSource.ParticleLocalIndex → Type
  alpha : (a : Algebra) → (i : responseSource.ParticleLocalIndex) →
    responseSource.E i → V a i → Type
  algebraRead : (a : Algebra) → (i : responseSource.ParticleLocalIndex) → V a i →
    (r : LedgerRole) → (q : responseSource.Query r) → responseSource.Answer r q
  alphaPreserves : ∀ a i e v, alpha a i e v → ∀ r q,
    (responseSource.answerEq r q).r (responseSource.W_R i e r q) (algebraRead a i v r q)
  retainedResponse : (a : Algebra) → NativeResponse responseSource (V a) (alpha a) → Prop
  repLedger : Algebra → y.roles.representation y.target
  repLedgerSource : ∀ a, repLedger a = y.anchors.representation
  chLedger : Algebra → y.roles.charge y.target
  chLedgerSource : ∀ a, chLedger a = responseSource.sourceLedger
  productIncidence : (s : SectorLedger) → (p : ProductStatus s) → (c : CoupledLedger s) →
    (a : Algebra) → NativeResponse responseSource (V a) (alpha a) → ProductRole s p c → Type
  chargeQualified : AbelianRefinement responseSource.chargeSite → Prop
  Anomaly : Type
  Residual : Type
  DefBase : Type

abbrev SourceModules.chargeSite {y : OriginalYD I D} (m : SourceModules y) :=
  m.responseSource.chargeSite

abbrev SourceModules.Response {y : OriginalYD I D} (m : SourceModules y) (a : m.Algebra) :=
  NativeResponse m.responseSource (m.V a) (m.alpha a)

/-- Computed from the retained original E witness, without choosing a quotient
representative or assuming coverage by a global raw-label section. -/
def SourceModules.responseCharge {y : OriginalYD I D} (m : SourceModules y)
    (a : m.Algebra) (z : m.Response a) : m.chargeSite.Raw := ⟨z.index,z.original⟩

/-- Independent original algebraic response reader on the realized V state. -/
def SourceModules.responseChargeRead {y : OriginalYD I D} (m : SourceModules y)
    (a : m.Algebra) (z : m.Response a) (r : LedgerRole) (q : m.chargeSite.Query r) :
    m.chargeSite.Answer r q := m.algebraRead a z.index z.realized r q

/-- PSM3 Defs4.1–4.3 witness preservation, applied to this actual alpha receipt;
the two independently received source readers are not defined to be equal. -/
theorem SourceModules.responseChargeReadback {y : OriginalYD I D} (m : SourceModules y)
    (a : m.Algebra) (z : m.Response a) (r : LedgerRole) (q : m.chargeSite.Query r) :
    (m.chargeSite.answerEq r q).r (m.chargeSite.rawRead (m.responseCharge a z) r q)
      (m.responseChargeRead a z r q) :=
  m.alphaPreserves a z.index z.original z.realized z.realization r q

structure ProductData {y : OriginalYD I D} (m : SourceModules y) where
  sectors : m.SectorLedger
  product : m.ProductStatus sectors
  coupled : m.CoupledLedger sectors
  A : {a : m.Algebra // m.algebraQualified a}
  C : {c : AbelianRefinement m.chargeSite // m.chargeQualified c}
  Z : m.Anomaly
  V : m.Residual
  DefBase : m.DefBase

structure RepresentationData {y : OriginalYD I D} (m : SourceModules y) where
  parentProduct : ProductData m
  A : {a : m.Algebra // m.algebraQualified a}
  RepLedger : y.roles.representation y.target
  ChWit : y.roles.charge y.target
  C : {c : AbelianRefinement m.chargeSite // m.chargeQualified c}
  Z : m.Anomaly
  V : m.Residual
  DefBase : m.DefBase

def projectRepresentation {y : OriginalYD I D} (m : SourceModules y)
    (p : ProductData m) : RepresentationData m :=
  ⟨p,p.A,m.repLedger p.A.val,m.chLedger p.A.val,p.C,p.Z,p.V,p.DefBase⟩

inductive SR2Clause where
  | sector | coScope | quotient | mixed | representation | charge
  | anomaly | vacuum | residual | deformation | parameter

/-- Kprod is consumed as actual incidence below; these are the other fifteen
ORIGINAL source SR3 clauses, received from the upstream producer. -/
inductive OtherSR3Clause where
  | carrier | action | subcarrier | directSum | tensor | dual | asymmetric
  | dimension | multiplicity | charge | anomaly | residual | vacuum | deformation | parameter

structure OriginalQualifications {y : OriginalYD I D} (m : SourceModules y) where
  SR2 : SR2Clause → ProductData m → Prop
  SR3 : OtherSR3Clause → RepresentationData m → Prop

abbrev ProductPoint {y : OriginalYD I D} (m : SourceModules y) (g : OriginalQualifications m) :=
  {p : ProductData m // ∀ k, g.SR2 k p}

structure RepresentationPoint {y : OriginalYD I D} (m : SourceModules y)
    (g : OriginalQualifications m) where
  parent : ProductPoint m g
  originalOtherClauses : ∀ k, g.SR3 k (projectRepresentation m parent.val)
  originalProductCoverage : ∀ z : m.Response parent.val.A.val,
    m.retainedResponse parent.val.A.val z →
      Nonempty (Σ role : m.ProductRole parent.val.sectors parent.val.product parent.val.coupled,
        m.productIncidence parent.val.sectors parent.val.product parent.val.coupled parent.val.A.val z role)

def representationData {y : OriginalYD I D} {m : SourceModules y} {g : OriginalQualifications m}
    (p : RepresentationPoint m g) : RepresentationData m := projectRepresentation m p.parent.val

/-- Source-qualified actual use: many roles may support one response and many
responses may share a charge. No inverse or preferred parent is selected. -/
structure RepresentationUse {y : OriginalYD I D} {m : SourceModules y} {g : OriginalQualifications m}
    (p : RepresentationPoint m g) where
  response : m.Response p.parent.val.A.val
  retained : m.retainedResponse p.parent.val.A.val response
  productRole : m.ProductRole p.parent.val.sectors p.parent.val.product p.parent.val.coupled
  productWitness : m.productIncidence p.parent.val.sectors p.parent.val.product p.parent.val.coupled
    p.parent.val.A.val response productRole

def responseChargeClass {y : OriginalYD I D} {m : SourceModules y} {g : OriginalQualifications m}
    (p : RepresentationPoint m g) (z : m.Response p.parent.val.A.val) : ChargeClass m.chargeSite :=
  chargeClass m.chargeSite (m.responseCharge p.parent.val.A.val z)

structure ChargeData {y : OriginalYD I D} (m : SourceModules y) where
  parentRepresentation : RepresentationData m
  C : ChargeCoordinates m.chargeSite
  ChWit : y.roles.charge y.target
  Char : ChargeClass m.chargeSite → Type
  Rat : ChargeClass m.chargeSite → ChargeClass m.chargeSite → Type
  Lat : LatticeData m.chargeSite
  Z : m.Anomaly
  V : m.Residual
  DefBase : m.DefBase

def projectCharge {y : OriginalYD I D} {m : SourceModules y} {g : OriginalQualifications m}
    (p : RepresentationPoint m g) : ChargeData m :=
  let r := representationData p
  ⟨r,retainedChargeCoordinates m.chargeSite r.C.val,r.ChWit,
    r.C.val.U1Like,r.C.val.Ratio,r.C.val.Lambda,r.Z,r.V,r.DefBase⟩

abbrev ChargeImage {y : OriginalYD I D} (m : SourceModules y) (g : OriginalQualifications m) :=
  Σ c : ChargeData m, {p : RepresentationPoint m g // projectCharge p = c}

def presentCharge {y : OriginalYD I D} {m : SourceModules y} {g : OriginalQualifications m}
    (p : RepresentationPoint m g) : ChargeImage m g := ⟨projectCharge p,⟨p,rfl⟩⟩

structure ChargeAttachment {y : OriginalYD I D} {m : SourceModules y} {g : OriginalQualifications m}
    (p : RepresentationPoint m g) (c : ChargeClass m.chargeSite) where
  use : RepresentationUse p
  actualCharge : responseChargeClass p use.response = c

abbrev CoordinateUse {y : OriginalYD I D} {m : SourceModules y} {g : OriginalQualifications m}
    (p : RepresentationPoint m g) := RepresentationUse p

structure RatioUse {y : OriginalYD I D} {m : SourceModules y} {g : OriginalQualifications m}
    (p : RepresentationPoint m g) where
  left : RepresentationUse p
  right : RepresentationUse p
  witnessed : p.parent.val.C.val.Ratio (responseChargeClass p left.response)
    (responseChargeClass p right.response)

structure CharacterUse {y : OriginalYD I D} {m : SourceModules y} {g : OriginalQualifications m}
    (p : RepresentationPoint m g) where
  source : RepresentationUse p
  witnessed : p.parent.val.C.val.U1Like (responseChargeClass p source.response)

structure LatticeUse {y : OriginalYD I D} {m : SourceModules y} {g : OriginalQualifications m}
    (p : RepresentationPoint m g) where
  source : RepresentationUse p
  entry : p.parent.val.C.val.Lambda.Entry
  member : p.parent.val.C.val.Lambda.member entry (responseChargeClass p source.response)
  ready : p.parent.val.C.val.Lambda.ready entry

def coordinateValue {y : OriginalYD I D} {m : SourceModules y} {g : OriginalQualifications m}
    {p : RepresentationPoint m g} (u : CoordinateUse p) : p.parent.val.C.val.Q.Carrier :=
  (projectCharge p).C.Q.Q (responseChargeClass p u.response)

def coordinateAttachment {y : OriginalYD I D} {m : SourceModules y} {g : OriginalQualifications m}
    {p : RepresentationPoint m g} (u : CoordinateUse p) :
    ChargeAttachment p (responseChargeClass p u.response) := ⟨u,rfl⟩

def ratioAttachments {y : OriginalYD I D} {m : SourceModules y} {g : OriginalQualifications m}
    {p : RepresentationPoint m g} (u : RatioUse p) :
    ChargeAttachment p (responseChargeClass p u.left.response) ×
      ChargeAttachment p (responseChargeClass p u.right.response) :=
  (⟨u.left,rfl⟩,⟨u.right,rfl⟩)

def characterAttachment {y : OriginalYD I D} {m : SourceModules y} {g : OriginalQualifications m}
    {p : RepresentationPoint m g} (u : CharacterUse p) :
    ChargeAttachment p (responseChargeClass p u.source.response) := ⟨u.source,rfl⟩

def latticeAttachment {y : OriginalYD I D} {m : SourceModules y} {g : OriginalQualifications m}
    {p : RepresentationPoint m g} (u : LatticeUse p) :
    ChargeAttachment p (responseChargeClass p u.source.response) := ⟨u.source,rfl⟩

variable {y : OriginalYD I D} {m : SourceModules y} {g : OriginalQualifications m}

theorem projected_charge_has_actual_image_origin (p : RepresentationPoint m g) :
    (presentCharge p).2.val = p := rfl

theorem projected_charge_has_original_SR3_parent (p : RepresentationPoint m g) :
    (projectCharge p).parentRepresentation = representationData p := rfl

theorem projected_charge_has_original_SR2_ancestor (p : RepresentationPoint m g) :
    (projectCharge p).parentRepresentation.parentProduct = p.parent.val := rfl

theorem projected_charge_keeps_A (p : RepresentationPoint m g) :
    (projectCharge p).parentRepresentation.A = p.parent.val.A := rfl

theorem projected_charge_keeps_representation_ledger_source (p : RepresentationPoint m g) :
    (projectCharge p).parentRepresentation.RepLedger = y.anchors.representation :=
  m.repLedgerSource p.parent.val.A.val

theorem projected_charge_keeps_original_charge_ledger (p : RepresentationPoint m g) :
    (projectCharge p).ChWit = y.anchors.charge :=
  (m.chLedgerSource p.parent.val.A.val).trans m.chargeSite.sameSource

theorem projected_charge_keeps_Q (p : RepresentationPoint m g) :
    (projectCharge p).C.Q = p.parent.val.C.val.Q := rfl

theorem projected_charge_keeps_ratio (p : RepresentationPoint m g) :
    (projectCharge p).Rat = p.parent.val.C.val.Ratio := rfl

theorem projected_charge_keeps_character_readiness (p : RepresentationPoint m g) :
    (projectCharge p).Char = p.parent.val.C.val.U1Like := rfl

theorem projected_charge_keeps_lattice_and_readiness (p : RepresentationPoint m g) :
    (projectCharge p).Lat = p.parent.val.C.val.Lambda := rfl

theorem projected_charge_keeps_full_Z (p : RepresentationPoint m g) :
    (projectCharge p).Z = p.parent.val.Z := rfl

theorem projected_charge_keeps_full_V (p : RepresentationPoint m g) :
    (projectCharge p).V = p.parent.val.V := rfl

theorem projected_charge_keeps_full_deformation_baseline (p : RepresentationPoint m g) :
    (projectCharge p).DefBase = p.parent.val.DefBase := rfl

theorem projected_charge_preserves_original_guard_flags (p : RepresentationPoint m g) :
    (projectCharge p).parentRepresentation.C.val.anomalyGuardFail = p.parent.val.C.val.anomalyGuardFail ∧
      (projectCharge p).parentRepresentation.C.val.vacuumGuardFail = p.parent.val.C.val.vacuumGuardFail :=
  ⟨rfl,rfl⟩

theorem projected_coordinate_preserves_original_response_witness
    {p : RepresentationPoint m g} (u : CoordinateUse p)
    (r : LedgerRole) (q : m.chargeSite.Query r) :
    p.parent.val.C.val.Q.read (coordinateValue u) r q =
      Quotient.mk (m.chargeSite.answerEq r q)
        (m.responseChargeRead p.parent.val.A.val u.response r q) :=
  (p.parent.val.C.val.Q.readback (responseChargeClass p u.response) r q).trans
    ((source_charge_readback m.chargeSite (m.responseCharge p.parent.val.A.val u.response) r q).trans
      (Quotient.sound (m.responseChargeReadback p.parent.val.A.val u.response r q)))


theorem coordinate_attachment_retains_original_E
    {p : RepresentationPoint m g} (u : CoordinateUse p) :
    (coordinateAttachment u).use.response.original = u.response.original := rfl

theorem coordinate_attachment_retains_realized_V
    {p : RepresentationPoint m g} (u : CoordinateUse p) :
    (coordinateAttachment u).use.response.realized = u.response.realized := rfl

theorem coordinate_attachment_retains_original_alpha_receipt
    {p : RepresentationPoint m g} (u : CoordinateUse p) :
    (coordinateAttachment u).use.response.realization = u.response.realization := rfl

theorem original_retained_response_has_source_charge_use (p : RepresentationPoint m g)
    (z : m.Response p.parent.val.A.val) (retained : m.retainedResponse p.parent.val.A.val z) :
    Nonempty {u : RepresentationUse p // u.response = z} := by
  cases p.originalProductCoverage z retained with
  | intro w => exact ⟨⟨⟨z,retained,w.1,w.2⟩,rfl⟩⟩

/-- These reverse coverage statements describe the ORIGINAL source-induced
image: every retained response and every native readiness witness on it appears.
They do NOT assert support for every global/ambient charge class. -/
theorem original_supported_ratio_enters_projected_domain (p : RepresentationPoint m g)
    (x z : m.Response p.parent.val.A.val)
    (hx : m.retainedResponse p.parent.val.A.val x) (hz : m.retainedResponse p.parent.val.A.val z)
    (witness : p.parent.val.C.val.Ratio (responseChargeClass p x) (responseChargeClass p z)) :
    Nonempty {u : RatioUse p // u.left.response = x ∧ u.right.response = z} := by
  cases original_retained_response_has_source_charge_use p x hx with
  | intro left =>
    cases left with
    | mk l hl =>
      cases hl
      cases original_retained_response_has_source_charge_use p z hz with
      | intro right =>
        cases right with
        | mk r hr => cases hr; exact ⟨⟨⟨l,r,witness⟩,⟨rfl,rfl⟩⟩⟩

theorem original_supported_character_enters_projected_domain (p : RepresentationPoint m g)
    (z : m.Response p.parent.val.A.val) (hz : m.retainedResponse p.parent.val.A.val z)
    (witness : p.parent.val.C.val.U1Like (responseChargeClass p z)) :
    Nonempty {u : CharacterUse p // u.source.response = z} := by
  cases original_retained_response_has_source_charge_use p z hz with
  | intro source =>
    cases source with
    | mk r hr => cases hr; exact ⟨⟨⟨r,witness⟩,rfl⟩⟩

theorem original_supported_lattice_enters_projected_domain (p : RepresentationPoint m g)
    (z : m.Response p.parent.val.A.val) (hz : m.retainedResponse p.parent.val.A.val z)
    (entry : p.parent.val.C.val.Lambda.Entry)
    (member : p.parent.val.C.val.Lambda.member entry (responseChargeClass p z))
    (ready : p.parent.val.C.val.Lambda.ready entry) :
    Nonempty {u : LatticeUse p // u.source.response = z ∧ u.entry = entry} := by
  cases original_retained_response_has_source_charge_use p z hz with
  | intro source =>
    cases source with
    | mk r hr => cases hr; exact ⟨⟨⟨r,entry,member,ready⟩,⟨rfl,rfl⟩⟩⟩

theorem coordinate_attachment_retains_actual_product_witness
    {p : RepresentationPoint m g} (u : CoordinateUse p) :
    (coordinateAttachment u).use.productWitness = u.productWitness := rfl

theorem original_charge_projection_has_all_feature_attachments (p : RepresentationPoint m g) :
    (∀ u : CoordinateUse p, Nonempty (ChargeAttachment p (responseChargeClass p u.response))) ∧
    (∀ u : RatioUse p, Nonempty (ChargeAttachment p (responseChargeClass p u.left.response) ×
      ChargeAttachment p (responseChargeClass p u.right.response))) ∧
    (∀ u : CharacterUse p, Nonempty (ChargeAttachment p (responseChargeClass p u.source.response))) ∧
    (∀ u : LatticeUse p, Nonempty (ChargeAttachment p (responseChargeClass p u.source.response))) :=
  ⟨fun u => ⟨coordinateAttachment u⟩,fun u => ⟨ratioAttachments u⟩,
    fun u => ⟨characterAttachment u⟩,fun u => ⟨latticeAttachment u⟩⟩

/-- Original target observations retain parent data and inspect the payload;
only source qualification/image-receipt identity is absent from this readout. -/
def imageRead {A : Type} (read : ChargeData m → A) (x : ChargeImage m g) : A := read x.1

theorem image_receipt_identity_adds_no_payload_observation {A : Type}
    (read : ChargeData m → A) (x z : ChargeImage m g) (samePayload : x.1 = z.1) :
    imageRead read x = imageRead read z := congrArg read samePayload

theorem actual_source_point_constructs_a_charge_image (p : RepresentationPoint m g) :
    Nonempty (ChargeImage m g) := ⟨presentCharge p⟩

end AASC.SMChargeAttachment
