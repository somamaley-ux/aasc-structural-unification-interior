import SSMCanonicalSourceChargeInput

/-! A native ORIGINAL PSM4 relative-operation presentation, at its conditional
source boundary. The operation is a supplied licensed primitive on actual V
inputs, and its V output is COMPUTED. Each partial application retains a
particular actual E/alpha realization of that output; none is selected globally.
The original relative-change relation and its detection witness are conditional
source data. They are not a finished SR4 covariance/admission certificate.

Ratio is constructed as a witnessed dependent image. No arbitrary old Ratio is
claimed to factor through this particular source presentation, and no old opaque
qualification is transported after changing C. Concrete normalization below is
exactly the licensed multiplicative-unit branch of PSM4 Def4.3, using the accepted
557 inverse action. It is not all SR4 redescription or downstream guard closure. -/
namespace AASC.SMRelativePresentation
open AASC.SMA5 AASC.SMChargeAttachment AASC.SMChargeNormalization
set_option autoImplicit false
variable {I : Type} {D : I} {y : OriginalYD I D}
  {m : SourceModules y} {g : OriginalQualifications m}

/-- Consumed ORIGINAL source fragment. Probe, original relative admission,
application domain, operation and relative-change incidence precede coordinates.
They come from the original licensed relative comparison, not a free target
reader. Only the native operation is used to compute the joint V reply. -/
structure OriginalRelativeSource (p : RepresentationPoint m g) where
  Probe : Type
  originalRelativeAdmission : Probe → Type
  outputIndex : Probe → m.responseSource.ParticleLocalIndex
  Domain : (k : Probe) → (i j : m.responseSource.ParticleLocalIndex) →
    m.V p.parent.val.A.val i → m.V p.parent.val.A.val j → Type
  operation : (k : Probe) → (i j : m.responseSource.ParticleLocalIndex) →
    (x : m.V p.parent.val.A.val i) → (z : m.V p.parent.val.A.val j) →
    Domain k i j x z → m.V p.parent.val.A.val (outputIndex k)
  RelativeChange : (k : Probe) →
    (i j i' j' : m.responseSource.ParticleLocalIndex) →
    (x : m.V p.parent.val.A.val i) → (z : m.V p.parent.val.A.val j) →
    (x' : m.V p.parent.val.A.val i') → (z' : m.V p.parent.val.A.val j') →
    Domain k i j x z → Domain k i' j' x' z' → Type

variable {p : RepresentationPoint m g}

structure Application (s : OriginalRelativeSource p) (k : s.Probe) where
  sourceAdmission : s.originalRelativeAdmission k
  left : RepresentationUse p
  right : RepresentationUse p
  domain : s.Domain k left.response.index right.response.index
    left.response.realized right.response.realized
  originalOutput : m.responseSource.E (s.outputIndex k)
  realization : m.alpha p.parent.val.A.val (s.outputIndex k) originalOutput
    (s.operation k left.response.index right.response.index
      left.response.realized right.response.realized domain)

variable {s : OriginalRelativeSource p} {k : s.Probe}

def computedV (a : Application s k) : m.V p.parent.val.A.val (s.outputIndex k) :=
  s.operation k a.left.response.index a.right.response.index
    a.left.response.realized a.right.response.realized a.domain

def sourceOutput (a : Application s k) : m.Response p.parent.val.A.val :=
  ⟨s.outputIndex k,a.originalOutput,computedV a,a.realization⟩

def relativeChange (a b : Application s k) : Type :=
  s.RelativeChange k a.left.response.index a.right.response.index
    b.left.response.index b.right.response.index a.left.response.realized
    a.right.response.realized b.left.response.realized b.right.response.realized a.domain b.domain

def nativeReply (a : Application s k) (r : LedgerRole) (q : m.chargeSite.Query r) :
    m.chargeSite.Answer r q := m.algebraRead p.parent.val.A.val (s.outputIndex k) (computedV a) r q

def originalReply (a : Application s k) (r : LedgerRole) (q : m.chargeSite.Query r) :
    m.chargeSite.Answer r q := m.responseSource.W_R (s.outputIndex k) a.originalOutput r q

def jointClass (a : Application s k) : AASC.SMChargeAttachment.ChargeClass m.chargeSite :=
  responseChargeClass p (sourceOutput a)

def coordinateReply (c : ChargeCoordinate m.chargeSite) (a : Application s k)
    (r : LedgerRole) (q : m.chargeSite.Query r) : Quotient (m.chargeSite.answerEq r q) :=
  c.read (c.Q (jointClass a)) r q

theorem joint_V_output_is_computed (a : Application s k) :
    (sourceOutput a).realized = s.operation k a.left.response.index a.right.response.index
      a.left.response.realized a.right.response.realized a.domain := rfl

theorem joint_reply_uses_actual_source_operation (a : Application s k)
    (r : LedgerRole) (q : m.chargeSite.Query r) :
    nativeReply a r q = m.algebraRead p.parent.val.A.val (s.outputIndex k)
      (s.operation k a.left.response.index a.right.response.index
        a.left.response.realized a.right.response.realized a.domain) r q := rfl

theorem original_joint_realization_preserves_reply (a : Application s k)
    (r : LedgerRole) (q : m.chargeSite.Query r) :
    (m.chargeSite.answerEq r q).r (originalReply a r q) (nativeReply a r q) :=
  m.alphaPreserves p.parent.val.A.val (s.outputIndex k) a.originalOutput (computedV a) a.realization r q

theorem coordinate_joint_reply_matches_computed_native (c : ChargeCoordinate m.chargeSite)
    (a : Application s k) (r : LedgerRole) (q : m.chargeSite.Query r) :
    coordinateReply c a r q = Quotient.mk (m.chargeSite.answerEq r q) (nativeReply a r q) :=
  (c.readback (jointClass a) r q).trans
    ((source_charge_readback m.chargeSite (m.responseCharge p.parent.val.A.val (sourceOutput a)) r q).trans
      (Quotient.sound (original_joint_realization_preserves_reply a r q)))

/-- Concrete source normalization ACTION, including its inverse reader, rather
than an unused arrow tag. No scalar structure is imposed outside this branch. -/
def normalizedJointReply (c : ChargeCoordinate m.chargeSite) [Monoid c.Carrier]
    (u : Units c.Carrier) (a : Application s k) (r : LedgerRole) (q : m.chargeSite.Query r) :
    Quotient (m.chargeSite.answerEq r q) := coordinateReply (rescaleCoordinate c u) a r q

theorem normalized_joint_reply_is_actual_inverse_action (c : ChargeCoordinate m.chargeSite)
    [Monoid c.Carrier] (u : Units c.Carrier) (a : Application s k)
    (r : LedgerRole) (q : m.chargeSite.Query r) :
    normalizedJointReply c u a r q = c.read (u.inv * (u.val * c.Q (jointClass a))) r q := rfl

theorem joint_normalization_preserves_actual_native_reply (c : ChargeCoordinate m.chargeSite)
    [Monoid c.Carrier] (u : Units c.Carrier) (a : Application s k)
    (r : LedgerRole) (q : m.chargeSite.Query r) :
    normalizedJointReply c u a r q = Quotient.mk (m.chargeSite.answerEq r q) (nativeReply a r q) :=
  coordinate_joint_reply_matches_computed_native (rescaleCoordinate c u) a r q

theorem joint_normalization_invariance (c : ChargeCoordinate m.chargeSite)
    [Monoid c.Carrier] (u : Units c.Carrier) (a : Application s k)
    (r : LedgerRole) (q : m.chargeSite.Query r) :
    normalizedJointReply c u a r q = coordinateReply c a r q :=
  (joint_normalization_preserves_actual_native_reply c u a r q).trans
    (coordinate_joint_reply_matches_computed_native c a r q).symm

theorem joint_coupling_and_charge_action_is_original (c : ChargeCoordinate m.chargeSite)
    [Monoid c.Carrier] (u : Units c.Carrier) (coupling : c.Carrier) (a : Application s k) :
    rescaleCoupling u coupling * (show c.Carrier from (rescaleCoordinate c u).Q (jointClass a)) =
      coupling * c.Q (jointClass a) :=
  original_coupling_charge_response_is_preserved u coupling (c.Q (jointClass a))

/-- Actual original RatWit presentation: one admitted relative probe, two actual
applications, its original relative-change receipt, and independent detected
response change. Existence remains conditional; no ratios are manufactured. -/
structure RatioPresentation (s : OriginalRelativeSource p) where
  probe : s.Probe
  actual : Application s probe
  varied : Application s probe
  relativeVariation : relativeChange actual varied
  role : LedgerRole
  query : m.chargeSite.Query role
  detected : ¬ (m.chargeSite.answerEq role query).r
    (nativeReply actual role query) (nativeReply varied role query)

/-- A dependent image, with the actual source applications retained. -/
def Ratio (s : OriginalRelativeSource p)
    (x z : AASC.SMChargeAttachment.ChargeClass m.chargeSite) : Type :=
  {w : RatioPresentation s // responseChargeClass p w.actual.left.response = x ∧
    responseChargeClass p w.actual.right.response = z}

def presentRatio (w : RatioPresentation s) :
    Ratio s (responseChargeClass p w.actual.left.response) (responseChargeClass p w.actual.right.response) :=
  ⟨w,rfl,rfl⟩

def ratioNativeReply {x z : AASC.SMChargeAttachment.ChargeClass m.chargeSite} (w : Ratio s x z) :
    m.chargeSite.Answer w.val.role w.val.query := nativeReply w.val.actual w.val.role w.val.query

def ratioCoordinateReply {x z : AASC.SMChargeAttachment.ChargeClass m.chargeSite}
    (c : ChargeCoordinate m.chargeSite) (w : Ratio s x z) :
    Quotient (m.chargeSite.answerEq w.val.role w.val.query) :=
  coordinateReply c w.val.actual w.val.role w.val.query

theorem ratio_reader_is_bound_to_computed_source
    {x z : AASC.SMChargeAttachment.ChargeClass m.chargeSite}
    (c : ChargeCoordinate m.chargeSite) (w : Ratio s x z) :
    ratioCoordinateReply c w = Quotient.mk (m.chargeSite.answerEq w.val.role w.val.query) (ratioNativeReply w) :=
  coordinate_joint_reply_matches_computed_native c w.val.actual w.val.role w.val.query

theorem original_relative_change_remains_detected (c : ChargeCoordinate m.chargeSite)
    (w : RatioPresentation s) :
    coordinateReply c w.actual w.role w.query ≠ coordinateReply c w.varied w.role w.query := by
  intro same
  have eqv : Quotient.mk (m.chargeSite.answerEq w.role w.query) (nativeReply w.actual w.role w.query) =
      Quotient.mk (m.chargeSite.answerEq w.role w.query) (nativeReply w.varied w.role w.query) :=
    (coordinate_joint_reply_matches_computed_native c w.actual w.role w.query).symm.trans
      (same.trans (coordinate_joint_reply_matches_computed_native c w.varied w.role w.query))
  exact w.detected (Quotient.exact eqv)

theorem ratio_normalization_keeps_actual_detection (c : ChargeCoordinate m.chargeSite)
    [Monoid c.Carrier] (u : Units c.Carrier) (w : RatioPresentation s) :
    normalizedJointReply c u w.actual w.role w.query ≠
      normalizedJointReply c u w.varied w.role w.query :=
  original_relative_change_remains_detected (rescaleCoordinate c u) w

/-- Construct the richer consumed original C BEFORE receiving qualifications
on it. Existing qualifications of old C are not asserted for this new object. -/
def richRefinement (s : OriginalRelativeSource p) : AbelianRefinement m.chargeSite :=
  {p.parent.val.C.val with Ratio := Ratio s}

theorem rich_refinement_ratio_is_actual_native_family (s : OriginalRelativeSource p) :
    (richRefinement s).Ratio = Ratio s := rfl

theorem every_rich_ratio_keeps_both_source_operands
    {x z : AASC.SMChargeAttachment.ChargeClass m.chargeSite} (w : (richRefinement s).Ratio x z) :
    responseChargeClass p w.val.actual.left.response = x ∧
      responseChargeClass p w.val.actual.right.response = z := w.property

theorem actual_original_ratio_presentation_has_native_image (w : RatioPresentation s) :
    Nonempty ((richRefinement s).Ratio (responseChargeClass p w.actual.left.response)
      (responseChargeClass p w.actual.right.response)) := ⟨presentRatio w⟩

/-- All original admitted joint applications and queries, including any native
failure/status answers, enter the reader before a ratio-detection test. -/
structure JointRequest (s : OriginalRelativeSource p) where
  probe : s.Probe
  application : Application s probe
  role : LedgerRole
  query : m.chargeSite.Query role

def jointReader (s : OriginalRelativeSource p) (q : JointRequest s) :
    Quotient (m.chargeSite.answerEq q.role q.query) :=
  coordinateReply p.parent.val.C.val.Q q.application q.role q.query

theorem every_original_joint_application_query_is_bound (s : OriginalRelativeSource p)
    (k : s.Probe) (a : Application s k) (r : LedgerRole) (q : m.chargeSite.Query r) :
    jointReader s ⟨k,a,r,q⟩ = Quotient.mk (m.chargeSite.answerEq r q) (nativeReply a r q) :=
  coordinate_joint_reply_matches_computed_native p.parent.val.C.val.Q a r q

def jointReadout (s : OriginalRelativeSource p) (q : JointRequest s) :=
  (q,nativeReply q.application q.role q.query,jointReader s q)

theorem joint_readout_retains_complete_request (s : OriginalRelativeSource p) (q : JointRequest s) :
    (jointReadout s q).1 = q := rfl

theorem joint_readout_retains_unquotiented_reply (s : OriginalRelativeSource p) (q : JointRequest s) :
    (jointReadout s q).2.1 = nativeReply q.application q.role q.query := rfl

end AASC.SMRelativePresentation
