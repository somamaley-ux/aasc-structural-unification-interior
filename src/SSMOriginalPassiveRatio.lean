import SSMOriginalAuthoritativeRatio

/-! PSM3 Def4.2, Th5.2/Prop5.3; restricted SR4 Def8.1/14.1 passive
charge-program redescription on the SAME authoritative565 point. We construct
pulled-back partial domains, conjugated operations and inverse extraction.
Every Type-valued domain witness and source application receipt is retained.
No algebra automorphism, new old-alpha receipt, updated qualification, full SR4
skin or residual/preparation connection is asserted. Original module admission
and actual per-application PSM3 receipts remain the original explicit inputs. -/
namespace AASC.SMPassiveRatio
open AASC.SMA5 AASC.SMChargeAttachment AASC.SMAbelianAction AASC.SMAuthoritativeRatio
set_option autoImplicit false
variable {I : Type} {D : I} {y : OriginalYD I D} {m : SourceModules y}
  {c : ResponseCore m} {s : SourceRatioProgramme c}

def CarrierCodes (c : ResponseCore m) :=
  (i : m.responseSource.ParticleLocalIndex) → m.V c.A.val i ≃ m.V c.A.val i

variable (T : CarrierCodes c)

/-- Exact inverse pullback, including the original TYPE-valued domain witness. -/
def ViewDomain (s : SourceRatioProgramme c) (k : s.Probe)
    (i j : m.responseSource.ParticleLocalIndex) (v : m.V c.A.val i) (w : m.V c.A.val j) :=
  s.NativeDomain k i j ((T i).symm v) ((T j).symm w)

def viewOperation (s : SourceRatioProgramme c) (k : s.Probe)
    (i j : m.responseSource.ParticleLocalIndex) (v : m.V c.A.val i) (w : m.V c.A.val j)
    (nd : ViewDomain T s k i j v w) : m.V c.A.val (s.outputIndex k) :=
  T (s.outputIndex k) (s.nativeOperation k i j ((T i).symm v) ((T j).symm w) nd)

def viewAlpha (i : m.responseSource.ParticleLocalIndex) (e : m.responseSource.E i)
    (v : m.V c.A.val i) := m.alpha c.A.val i e ((T i).symm v)

/-- This is a view of the SAME original source data, not a new qualified C.
Its original receipts use decoded inputs. No arbitrary native value is selected. -/
structure ViewApplication (s : SourceRatioProgramme c) (k : s.Probe) where
  i : m.responseSource.ParticleLocalIndex
  j : m.responseSource.ParticleLocalIndex
  v : m.V c.A.val i
  w : m.V c.A.val j
  receipts : Σ nd : ViewDomain T s k i j v w,
    SourceApplicationAt s k i j ((T i).symm v) ((T j).symm w) nd

variable {T} {k : s.Probe}

def ViewApplication.nativeDomain (a : ViewApplication T s k) : ViewDomain T s k a.i a.j a.v a.w :=
  a.receipts.1

def ViewApplication.original (a : ViewApplication T s k) :
    SourceApplicationAt s k a.i a.j ((T a.i).symm a.v) ((T a.j).symm a.w) a.nativeDomain :=
  a.receipts.2

def decodeApplication (a : ViewApplication T s k) : SourceApplication s k :=
  ⟨a.i,a.j,(T a.i).symm a.v,(T a.j).symm a.w,a.nativeDomain,a.original⟩

/-- Full dependent fiber: neither the domain witness nor its receipt is erased. -/
def SourceFiber (s : SourceRatioProgramme c) (k : s.Probe)
    (i j : m.responseSource.ParticleLocalIndex) (v : m.V c.A.val i) (w : m.V c.A.val j) :=
  Σ nd : s.NativeDomain k i j v w, SourceApplicationAt s k i j v w nd

def SourceFields (s : SourceRatioProgramme c) (k : s.Probe) :=
  Σ i : m.responseSource.ParticleLocalIndex, Σ j : m.responseSource.ParticleLocalIndex,
  Σ v : m.V c.A.val i, Σ w : m.V c.A.val j, SourceFiber s k i j v w

def ViewFields (T : CarrierCodes c) (s : SourceRatioProgramme c) (k : s.Probe) :=
  Σ i : m.responseSource.ParticleLocalIndex, Σ j : m.responseSource.ParticleLocalIndex,
  Σ v : m.V c.A.val i, Σ w : m.V c.A.val j,
    SourceFiber s k i j ((T i).symm v) ((T j).symm w)

def sourceFieldsEquiv : SourceApplication s k ≃ SourceFields s k where
  toFun a := ⟨a.i,a.j,a.v,a.w,a.nativeDomain,a.original⟩
  invFun a := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2⟩
  left_inv a := by cases a; rfl
  right_inv a := by rcases a with ⟨i,j,v,w,nd,original⟩; rfl

def viewFieldsEquiv : ViewApplication T s k ≃ ViewFields T s k where
  toFun a := ⟨a.i,a.j,a.v,a.w,a.receipts⟩
  invFun a := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩
  left_inv a := by cases a; rfl
  right_inv a := by rcases a with ⟨i,j,v,w,receipts⟩; rfl

/-- The forward direction simply decodes BOTH inputs and keeps the entire
fiber. The inverse transports that SAME fiber using proved Equiv inverse laws. -/
def decodeFields : ViewFields T s k ≃ SourceFields s k :=
  Equiv.sigmaCongrRight fun i => Equiv.sigmaCongrRight fun j =>
    (Equiv.sigmaCongrRight fun v =>
      Equiv.sigmaCongrLeft (β := fun w => SourceFiber s k i j ((T i).symm v) w) (T j).symm).trans
      (Equiv.sigmaCongrLeft (β := fun v => Σ w : m.V c.A.val j, SourceFiber s k i j v w) (T i).symm)

def decodeApplicationEquiv : ViewApplication T s k ≃ SourceApplication s k :=
  viewFieldsEquiv.trans (decodeFields.trans sourceFieldsEquiv.symm)

def encodeApplication (a : SourceApplication s k) : ViewApplication T s k :=
  decodeApplicationEquiv.symm a

theorem decode_encode_application (a : SourceApplication s k) :
    decodeApplication (encodeApplication (T := T) a) = a := by
  change (decodeApplicationEquiv (T := T)) ((decodeApplicationEquiv (T := T)).symm a) = a
  exact (decodeApplicationEquiv (T := T)).apply_symm_apply a

theorem encode_decode_application (a : ViewApplication T s k) :
    encodeApplication (decodeApplication a) = a := by
  change (decodeApplicationEquiv (T := T)).symm ((decodeApplicationEquiv (T := T)) a) = a
  exact (decodeApplicationEquiv (T := T)).symm_apply_apply a

/-- Coverage is for ALL raw admitted applications, before a ratio success test. -/
def applicationEquiv : SourceApplication s k ≃ ViewApplication T s k where
  toFun := encodeApplication
  invFun := decodeApplication
  left_inv := decode_encode_application
  right_inv := encode_decode_application

def viewOutput (a : ViewApplication T s k) : m.V c.A.val (s.outputIndex k) :=
  viewOperation T s k a.i a.j a.v a.w a.nativeDomain

def viewReply (a : ViewApplication T s k) (r : LedgerRole) (q : m.chargeSite.Query r) :
    m.chargeSite.Answer r q :=
  m.algebraRead c.A.val (s.outputIndex k) ((T (s.outputIndex k)).symm (viewOutput a)) r q

theorem view_output_is_encoded_original_operation (a : ViewApplication T s k) :
    viewOutput a = T (s.outputIndex k)
      (s.nativeOperation k a.i a.j ((T a.i).symm a.v) ((T a.j).symm a.w) a.nativeDomain) := rfl

theorem decoded_output_is_original_operation (a : ViewApplication T s k) :
    (T (s.outputIndex k)).symm (viewOutput a) =
      s.nativeOperation k a.i a.j ((T a.i).symm a.v) ((T a.j).symm a.w) a.nativeDomain :=
  (T (s.outputIndex k)).symm_apply_apply _

def original_output_receipt_is_view_receipt (a : ViewApplication T s k) :
    viewAlpha T (s.outputIndex k) (sourceOutput (decodeApplication a)) (viewOutput a) := by
  simpa only [viewAlpha, decoded_output_is_original_operation] using a.original.outputRealization

variable {g : OriginalQualifications m} {rest : OriginalChargeRest m.chargeSite}

theorem view_reply_is_decoded_original_native (a : OriginalSourceQualification g rest s)
    (w : ViewApplication T s k) (r : LedgerRole) (q : m.chargeSite.Query r) :
    viewReply w r q = AASC.SMRelativePresentation.nativeReply
      (receiveApplication a (decodeApplication w)) r q := by
  simp only [viewReply, decoded_output_is_original_operation]
  rfl

theorem transported_application_reply_is_original (a : OriginalSourceQualification g rest s)
    (w : SourceApplication s k) (r : LedgerRole) (q : m.chargeSite.Query r) :
    viewReply (encodeApplication (T := T) w) r q =
      AASC.SMRelativePresentation.nativeReply (receiveApplication a w) r q := by
  rw [view_reply_is_decoded_original_native a, decode_encode_application]

theorem view_retains_independent_source_reply (a : OriginalSourceQualification g rest s)
    (w : ViewApplication T s k) (r : LedgerRole) (q : m.chargeSite.Query r) :
    (m.chargeSite.answerEq r q).r (sourceReply (decodeApplication w) r q) (viewReply w r q) := by
  rw [view_reply_is_decoded_original_native a]
  exact AASC.SMRelativePresentation.original_joint_realization_preserves_reply
    (receiveApplication a (decodeApplication w)) r q

/-- Original relative-change fibre is retained on the decoded actual applications. -/
def viewVariation (u v : ViewApplication T s k) : Type :=
  sourceVariation (decodeApplication u) (decodeApplication v)

def encodeVariation (u v : SourceApplication s k) (h : sourceVariation u v) :
    viewVariation (encodeApplication (T := T) u) (encodeApplication (T := T) v) := by
  simpa only [viewVariation, decode_encode_application] using h

/-- This consumer ACTUALLY runs the transformed operation then inverse extraction
on the old authoritative token's original actual application. -/
def authoritativeViewReply (a : OriginalSourceQualification g rest s)
    (u : RatioUse (receivePoint a)) (r : LedgerRole) (q : m.chargeSite.Query r) :=
  viewReply (encodeApplication (T := T) u.witnessed.val.actual) r q

def authoritativeVariedViewReply (a : OriginalSourceQualification g rest s)
    (u : RatioUse (receivePoint a)) (r : LedgerRole) (q : m.chargeSite.Query r) :=
  viewReply (encodeApplication (T := T) u.witnessed.val.varied) r q

def authoritativeViewCoordinateReply (a : OriginalSourceQualification g rest s)
    (u : RatioUse (receivePoint a)) :=
  Quotient.mk (m.chargeSite.answerEq u.witnessed.val.role u.witnessed.val.query)
    (authoritativeViewReply (T := T) a u u.witnessed.val.role u.witnessed.val.query)

theorem authoritative_view_all_query_readback (a : OriginalSourceQualification g rest s)
    (u : RatioUse (receivePoint a)) (r : LedgerRole) (q : m.chargeSite.Query r) :
    authoritativeViewReply (T := T) a u r q = AASC.SMRelativePresentation.nativeReply
      (receiveApplication a u.witnessed.val.actual) r q :=
  transported_application_reply_is_original a _ r q

theorem authoritative_varied_view_all_query_readback (a : OriginalSourceQualification g rest s)
    (u : RatioUse (receivePoint a)) (r : LedgerRole) (q : m.chargeSite.Query r) :
    authoritativeVariedViewReply (T := T) a u r q = AASC.SMRelativePresentation.nativeReply
      (receiveApplication a u.witnessed.val.varied) r q :=
  transported_application_reply_is_original a _ r q

theorem authoritative_view_is_original_native_reader (a : OriginalSourceQualification g rest s)
    (u : RatioUse (receivePoint a)) :
    authoritativeViewReply (T := T) a u u.witnessed.val.role u.witnessed.val.query =
      authoritativeNativeReply a u := authoritative_view_all_query_readback a u _ _

theorem authoritative_view_is_original_coordinate_reader (a : OriginalSourceQualification g rest s)
    (u : RatioUse (receivePoint a)) :
    authoritativeViewCoordinateReply (T := T) a u = authoritativeCoordinateReply a u := by
  rw [authoritative_ratio_reader_is_computed_native, authoritativeViewCoordinateReply,
    authoritative_view_is_original_native_reader]

/-- No agreement/survival premise: both paths and replies are computed. -/
theorem authoritative_view_detection_iff (a : OriginalSourceQualification g rest s)
    (u : RatioUse (receivePoint a)) (r : LedgerRole) (q : m.chargeSite.Query r) :
    (¬ (m.chargeSite.answerEq r q).r
      (authoritativeViewReply (T := T) a u r q) (authoritativeVariedViewReply (T := T) a u r q)) ↔
    (¬ (m.chargeSite.answerEq r q).r
      (AASC.SMRelativePresentation.nativeReply (receiveApplication a u.witnessed.val.actual) r q)
      (AASC.SMRelativePresentation.nativeReply (receiveApplication a u.witnessed.val.varied) r q)) := by
  rw [authoritative_view_all_query_readback, authoritative_varied_view_all_query_readback]

theorem authoritative_source_detection_survives_passive_program
    (a : OriginalSourceQualification g rest s) (u : RatioUse (receivePoint a)) :
    ¬ (m.chargeSite.answerEq u.witnessed.val.role u.witnessed.val.query).r
      (authoritativeViewReply (T := T) a u u.witnessed.val.role u.witnessed.val.query)
      (authoritativeVariedViewReply (T := T) a u u.witnessed.val.role u.witnessed.val.query) :=
  (authoritative_view_detection_iff a u _ _).mpr (authoritative_ratio_native_detection_is_derived a u)

/-- Particular actual/varied receipts, original relative variation and token are
retained; there is no substitution by a unary equivalent representative. -/
def authoritativeViewReadout (a : OriginalSourceQualification g rest s)
    (u : RatioUse (receivePoint a)) :=
  (u,encodeApplication (T := T) u.witnessed.val.actual,
    encodeApplication (T := T) u.witnessed.val.varied,
    encodeVariation (T := T) _ _ u.witnessed.val.variation,
    authoritativeViewCoordinateReply (T := T) a u)

theorem passive_readout_retains_same_qualified_point_and_token
    (a : OriginalSourceQualification g rest s) (u : RatioUse (receivePoint a)) :
    (receivePoint a).parent.val.C = ⟨authoritativeCharge rest s,a.psm4⟩ ∧
      (authoritativeViewReadout (T := T) a u).1 = u := ⟨rfl,rfl⟩

end AASC.SMPassiveRatio
