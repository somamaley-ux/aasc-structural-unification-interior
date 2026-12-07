import SSMOriginalQualifiedCoordinateView

/-! Original PSM4 Def4.4/8.1/Th8.2 source RatWit -> authoritative
RatioUse -> accepted560 native reader. Unlike560.richRefinement, SOURCE Ratio
is defined BEFORE receiving the original upstream qualification. The receiver
constructs the old RepresentationPoint without changing this qualified C.
All its ratio tokens therefore expose SOURCE contents by computation, not by
a supplied old-token-to-native map. Actual E/V/domain/output-alpha receipts
are per-occurrence original PSM3 inputs; no total alpha preimage is inferred.
Native relative-change incidence is constructed from original source variation.
Coverage is for this source-defined output family, not arbitrary opaque old C.
The original PSM4 qualification and SR2/SR3 clauses remain original modular
inputs; this construction does not prove them or whole SR4/root admission. -/
namespace AASC.SMAuthoritativeRatio
open AASC.SMA5 AASC.SMChargeAttachment AASC.SMAbelianAction
set_option autoImplicit false
variable {I : Type} {D : I} {y : OriginalYD I D} {m : SourceModules y}
  {c : ResponseCore m}

/-- Actual source input at a specified native value, before C is constructed. -/
structure SourceInputAt (c : ResponseCore m) (i : m.responseSource.ParticleLocalIndex)
    (v : m.V c.A.val i) where
  original : m.responseSource.E i
  realization : m.alpha c.A.val i original v
  retained : m.retainedResponse c.A.val ⟨i,original,v,realization⟩
  productRole : m.ProductRole c.sectors c.product c.coupled
  productWitness : m.productIncidence c.sectors c.product c.coupled c.A.val
    ⟨i,original,v,realization⟩ productRole

def sourceInputUse {i : m.responseSource.ParticleLocalIndex} {v : m.V c.A.val i}
    (u : SourceInputAt c i v) : CoreUse c :=
  ⟨⟨i,u.original,v,u.realization⟩,u.retained,u.productRole,u.productWitness⟩

/-- The original admitted relative programme, including its source E operation
and licensed native V operation. No native ratio/detection/variation map occurs.
The programme family must be the actual original source family; field names
alone do not supply that interpretation or unconditional physical existence. -/
structure SourceRatioProgramme (c : ResponseCore m) where
  Probe : Type
  originalAdmission : Probe → Type
  outputIndex : Probe → m.responseSource.ParticleLocalIndex
  SourceDomain : (k : Probe) → (i j : m.responseSource.ParticleLocalIndex) →
    m.responseSource.E i → m.responseSource.E j → Type
  sourceOperation : (k : Probe) → (i j : m.responseSource.ParticleLocalIndex) →
    (e : m.responseSource.E i) → (f : m.responseSource.E j) →
    SourceDomain k i j e f → m.responseSource.E (outputIndex k)
  NativeDomain : (k : Probe) → (i j : m.responseSource.ParticleLocalIndex) →
    m.V c.A.val i → m.V c.A.val j → Type
  nativeOperation : (k : Probe) → (i j : m.responseSource.ParticleLocalIndex) →
    (v : m.V c.A.val i) → (w : m.V c.A.val j) →
    NativeDomain k i j v w → m.V c.A.val (outputIndex k)
  SourceRelativeChange : (k : Probe) → (i j i' j' : m.responseSource.ParticleLocalIndex) →
    (e : m.responseSource.E i) → (f : m.responseSource.E j) →
    (e' : m.responseSource.E i') → (f' : m.responseSource.E j') →
    SourceDomain k i j e f → SourceDomain k i' j' e' f' → Type

variable {s : SourceRatioProgramme c}

/-- Actual original application realization, not a law selecting all outputs.
The E output is COMPUTED; alpha is retained for this particular output only. -/
structure SourceApplicationAt (s : SourceRatioProgramme c) (k : s.Probe)
    (i j : m.responseSource.ParticleLocalIndex) (v : m.V c.A.val i) (w : m.V c.A.val j)
    (nd : s.NativeDomain k i j v w) where
  left : SourceInputAt c i v
  right : SourceInputAt c j w
  admission : s.originalAdmission k
  sourceDomain : s.SourceDomain k i j left.original right.original
  outputRealization : m.alpha c.A.val (s.outputIndex k)
    (s.sourceOperation k i j left.original right.original sourceDomain)
    (s.nativeOperation k i j v w nd)

structure SourceApplication (s : SourceRatioProgramme c) (k : s.Probe) where
  i : m.responseSource.ParticleLocalIndex
  j : m.responseSource.ParticleLocalIndex
  v : m.V c.A.val i
  w : m.V c.A.val j
  nativeDomain : s.NativeDomain k i j v w
  original : SourceApplicationAt s k i j v w nativeDomain

def sourceOutput {k : s.Probe} (a : SourceApplication s k) : m.responseSource.E (s.outputIndex k) :=
  s.sourceOperation k a.i a.j a.original.left.original a.original.right.original a.original.sourceDomain

def sourceReply {k : s.Probe} (a : SourceApplication s k) (role : LedgerRole) (q : m.chargeSite.Query role) :=
  m.responseSource.W_R (s.outputIndex k) (sourceOutput a) role q

def sourceVariation {k : s.Probe} (a b : SourceApplication s k) : Type :=
  s.SourceRelativeChange k a.i a.j b.i b.j a.original.left.original a.original.right.original
    b.original.left.original b.original.right.original a.original.sourceDomain b.original.sourceDomain

/-- ORIGINAL source witness, including SOURCE detection, before any native
ratio is formed. Inner operands are actual witness operands, not chosen from
charge classes or substituted using unary charge equivalence. -/
structure OriginalRatioWitness (s : SourceRatioProgramme c) where
  probe : s.Probe
  actual : SourceApplication s probe
  varied : SourceApplication s probe
  variation : sourceVariation actual varied
  role : LedgerRole
  query : m.chargeSite.Query role
  detected : ¬ (m.chargeSite.answerEq role query).r
    (sourceReply actual role query) (sourceReply varied role query)

def sourceRatio (s : SourceRatioProgramme c)
    (x z : AASC.SMChargeAttachment.ChargeClass m.chargeSite) : Type :=
  {w : OriginalRatioWitness s //
    inputCharge (sourceInputUse w.actual.original.left) = x ∧
    inputCharge (sourceInputUse w.actual.original.right) = z}

/-- The ORIGINAL other charge-output data, not an already qualified C that is
subsequently changed. Its original validity remains an upstream input below. -/
structure OriginalChargeRest (site : ChargeWitnessSite y) where
  Q : ChargeCoordinate site
  AbResp : AASC.SMChargeAttachment.ChargeClass site → Type
  NormalizationDescription : Type
  normalizationSkin : NormalizationDescription → NormalizationDescription → Type
  Neutral : AASC.SMChargeAttachment.ChargeClass site → Type
  ConjCh : AASC.SMChargeAttachment.ChargeClass site → AASC.SMChargeAttachment.ChargeClass site → Type
  Lambda : LatticeData site
  U1Like : AASC.SMChargeAttachment.ChargeClass site → Type
  anomalyGuardFail : Prop
  vacuumGuardFail : Prop

def authoritativeCharge (rest : OriginalChargeRest m.chargeSite) (s : SourceRatioProgramme c) :
    AbelianRefinement m.chargeSite where
  Q := rest.Q
  AbResp := rest.AbResp
  NormalizationDescription := rest.NormalizationDescription
  normalizationSkin := rest.normalizationSkin
  Ratio := sourceRatio s
  Neutral := rest.Neutral
  ConjCh := rest.ConjCh
  Lambda := rest.Lambda
  U1Like := rest.U1Like
  anomalyGuardFail := rest.anomalyGuardFail
  vacuumGuardFail := rest.vacuumGuardFail

def authoritativeProduct (rest : OriginalChargeRest m.chargeSite) (s : SourceRatioProgramme c)
    (qualified : m.chargeQualified (authoritativeCharge rest s)) : ProductData m :=
  ⟨c.sectors,c.product,c.coupled,c.A,⟨authoritativeCharge rest s,qualified⟩,c.Z,c.residual,c.baseline⟩

variable {g : OriginalQualifications m} {rest : OriginalChargeRest m.chargeSite}

/-- Exactly the ORIGINAL upstream PSM4/SR2/SR3 output conditions, on this SAME
source-defined object. Not a theorem deriving qualification from unqualified
rest data, and not transport of qualification from a different old C. -/
structure OriginalSourceQualification (g : OriginalQualifications m)
    (rest : OriginalChargeRest m.chargeSite) (s : SourceRatioProgramme c) where
  psm4 : m.chargeQualified (authoritativeCharge rest s)
  sr2 : ∀ k, g.SR2 k (authoritativeProduct rest s psm4)
  sr3 : ∀ k, g.SR3 k (projectRepresentation m (authoritativeProduct rest s psm4))

def receivePoint (a : OriginalSourceQualification g rest s) : RepresentationPoint m g where
  parent := ⟨authoritativeProduct rest s a.psm4,a.sr2⟩
  originalOtherClauses := a.sr3
  originalProductCoverage := c.productCoverage

theorem receiver_retains_the_same_qualified_charge (a : OriginalSourceQualification g rest s) :
    (receivePoint a).parent.val.C = ⟨authoritativeCharge rest s,a.psm4⟩ := rfl

theorem authoritative_ratio_is_source_defined_before_qualification (a : OriginalSourceQualification g rest s) :
    (receivePoint a).parent.val.C.val.Ratio = sourceRatio s := rfl

def receiveInput (a : OriginalSourceQualification g rest s)
    {i : m.responseSource.ParticleLocalIndex} {v : m.V c.A.val i}
    (u : SourceInputAt c i v) : RepresentationUse (receivePoint a) :=
  ⟨⟨i,u.original,v,u.realization⟩,u.retained,u.productRole,u.productWitness⟩

/-- Native variation is CONSTRUCTED as an image of original source variation.
It retains both entire original application receipts; it is no supplied square. -/
def sourceVariationGraph (s : SourceRatioProgramme c) (k : s.Probe)
    (i j i' j' : m.responseSource.ParticleLocalIndex)
    (v : m.V c.A.val i) (w : m.V c.A.val j) (v' : m.V c.A.val i') (w' : m.V c.A.val j')
    (nd : s.NativeDomain k i j v w) (nd' : s.NativeDomain k i' j' v' w') : Type :=
  Σ a : SourceApplicationAt s k i j v w nd,
  Σ b : SourceApplicationAt s k i' j' v' w' nd',
    s.SourceRelativeChange k i j i' j' a.left.original a.right.original b.left.original b.right.original
      a.sourceDomain b.sourceDomain

def nativeSource (a : OriginalSourceQualification g rest s) :
    AASC.SMRelativePresentation.OriginalRelativeSource (receivePoint a) where
  Probe := s.Probe
  originalRelativeAdmission := s.originalAdmission
  outputIndex := s.outputIndex
  Domain := s.NativeDomain
  operation := s.nativeOperation
  RelativeChange := sourceVariationGraph s

def receiveApplication (a : OriginalSourceQualification g rest s) {k : s.Probe}
    (w : SourceApplication s k) : AASC.SMRelativePresentation.Application (nativeSource a) k where
  sourceAdmission := w.original.admission
  left := receiveInput a w.original.left
  right := receiveInput a w.original.right
  domain := w.nativeDomain
  originalOutput := sourceOutput w
  realization := w.original.outputRealization

theorem received_source_output_is_computed (a : OriginalSourceQualification g rest s) {k : s.Probe}
    (w : SourceApplication s k) :
    (receiveApplication a w).originalOutput = s.sourceOperation k w.i w.j
      w.original.left.original w.original.right.original w.original.sourceDomain := rfl

theorem received_native_output_is_computed (a : OriginalSourceQualification g rest s) {k : s.Probe}
    (w : SourceApplication s k) :
    AASC.SMRelativePresentation.computedV (receiveApplication a w) =
      s.nativeOperation k w.i w.j w.v w.w w.nativeDomain := rfl

/-- Raw admitted applications/queries are bound BEFORE a positive ratio test;
all original answer/status data supplied by the source reader remain present. -/
theorem every_original_application_query_has_native_readback
    (a : OriginalSourceQualification g rest s) {k : s.Probe} (w : SourceApplication s k)
    (role : LedgerRole) (q : m.chargeSite.Query role) :
    Quotient.mk (m.chargeSite.answerEq role q) (sourceReply w role q) =
      Quotient.mk (m.chargeSite.answerEq role q)
        (AASC.SMRelativePresentation.nativeReply (receiveApplication a w) role q) :=
  Quotient.sound (AASC.SMRelativePresentation.original_joint_realization_preserves_reply
    (receiveApplication a w) role q)

def receiveVariation (a : OriginalSourceQualification g rest s) {k : s.Probe}
    (u v : SourceApplication s k) (h : sourceVariation u v) :
    AASC.SMRelativePresentation.relativeChange (receiveApplication a u) (receiveApplication a v) :=
  ⟨u.original,v.original,h⟩

theorem original_source_detection_derives_native_detection (a : OriginalSourceQualification g rest s)
    (w : OriginalRatioWitness s) :
    ¬ (m.chargeSite.answerEq w.role w.query).r
      (AASC.SMRelativePresentation.nativeReply (receiveApplication a w.actual) w.role w.query)
      (AASC.SMRelativePresentation.nativeReply (receiveApplication a w.varied) w.role w.query) := by
  intro same
  have ha := AASC.SMRelativePresentation.original_joint_realization_preserves_reply
    (receiveApplication a w.actual) w.role w.query
  have hb := AASC.SMRelativePresentation.original_joint_realization_preserves_reply
    (receiveApplication a w.varied) w.role w.query
  exact w.detected ((m.chargeSite.answerEq w.role w.query).trans ha
    ((m.chargeSite.answerEq w.role w.query).trans same ((m.chargeSite.answerEq w.role w.query).symm hb)))

def receivePresentation (a : OriginalSourceQualification g rest s) (w : OriginalRatioWitness s) :
    AASC.SMRelativePresentation.RatioPresentation (nativeSource a) :=
  ⟨w.probe,receiveApplication a w.actual,receiveApplication a w.varied,
    receiveVariation a w.actual w.varied w.variation,w.role,w.query,
    original_source_detection_derives_native_detection a w⟩

/-- Direct map on the AUTHORITATIVE token, whose source contents are its value.
No change of C, new ratio field, free fold/unfold or native map is an input. -/
def receiveRatio (a : OriginalSourceQualification g rest s)
    {x z : AASC.SMChargeAttachment.ChargeClass m.chargeSite}
    (w : (receivePoint a).parent.val.C.val.Ratio x z) :
    AASC.SMRelativePresentation.Ratio (nativeSource a) x z :=
  ⟨receivePresentation a w.val,w.property⟩

theorem every_authoritative_ratio_token_has_native_image (a : OriginalSourceQualification g rest s)
    {x z : AASC.SMChargeAttachment.ChargeClass m.chargeSite}
    (w : (receivePoint a).parent.val.C.val.Ratio x z) :
    Nonempty (AASC.SMRelativePresentation.Ratio (nativeSource a) x z) := ⟨receiveRatio a w⟩

/-- Source witness introduction feeds the ORIGINAL RatioUse consumer. -/
def originalRatioUse (a : OriginalSourceQualification g rest s) (w : OriginalRatioWitness s) :
    RatioUse (receivePoint a) :=
  ⟨receiveInput a w.actual.original.left,receiveInput a w.actual.original.right,⟨w,rfl,rfl⟩⟩

theorem original_source_constructor_exposes_same_witness (a : OriginalSourceQualification g rest s)
    (w : OriginalRatioWitness s) : (originalRatioUse a w).witnessed.val = w := rfl

def authoritativeNativeRatio (a : OriginalSourceQualification g rest s) (u : RatioUse (receivePoint a)) :=
  receiveRatio a u.witnessed

def authoritativeNativeReply (a : OriginalSourceQualification g rest s) (u : RatioUse (receivePoint a)) :=
  AASC.SMRelativePresentation.ratioNativeReply (authoritativeNativeRatio a u)

def authoritativeCoordinateReply (a : OriginalSourceQualification g rest s) (u : RatioUse (receivePoint a)) :=
  AASC.SMRelativePresentation.ratioCoordinateReply (receivePoint a).parent.val.C.val.Q
    (authoritativeNativeRatio a u)

theorem authoritative_ratio_reader_is_computed_native (a : OriginalSourceQualification g rest s)
    (u : RatioUse (receivePoint a)) : authoritativeCoordinateReply a u =
    Quotient.mk (m.chargeSite.answerEq u.witnessed.val.role u.witnessed.val.query)
      (authoritativeNativeReply a u) :=
  AASC.SMRelativePresentation.ratio_reader_is_bound_to_computed_source
    (receivePoint a).parent.val.C.val.Q (authoritativeNativeRatio a u)

theorem authoritative_ratio_native_detection_is_derived (a : OriginalSourceQualification g rest s)
    (u : RatioUse (receivePoint a)) :
    ¬ (m.chargeSite.answerEq u.witnessed.val.role u.witnessed.val.query).r
      (AASC.SMRelativePresentation.nativeReply
        (receiveApplication a u.witnessed.val.actual) u.witnessed.val.role u.witnessed.val.query)
      (AASC.SMRelativePresentation.nativeReply
        (receiveApplication a u.witnessed.val.varied) u.witnessed.val.role u.witnessed.val.query) :=
  original_source_detection_derives_native_detection a u.witnessed.val

theorem every_authoritative_ratio_use_is_received (a : OriginalSourceQualification g rest s)
    (u : RatioUse (receivePoint a)) :
    Nonempty (AASC.SMRelativePresentation.Ratio (nativeSource a)
      (responseChargeClass (receivePoint a) u.left.response)
      (responseChargeClass (receivePoint a) u.right.response)) := ⟨authoritativeNativeRatio a u⟩

/-- Outer operands are retained exactly. The native computation uses the
token's INNER actual source operands, linked to outer operands by CLASS
incidence only. No equality/substitution of joint representatives is inferred. -/
theorem inner_witness_operands_have_original_outer_charge_classes
    (a : OriginalSourceQualification g rest s) (u : RatioUse (receivePoint a)) :
    inputCharge (sourceInputUse u.witnessed.val.actual.original.left) =
      responseChargeClass (receivePoint a) u.left.response ∧
    inputCharge (sourceInputUse u.witnessed.val.actual.original.right) =
      responseChargeClass (receivePoint a) u.right.response := u.witnessed.property

def ratioReadout (a : OriginalSourceQualification g rest s) (u : RatioUse (receivePoint a)) :=
  (u,authoritativeNativeReply a u,authoritativeCoordinateReply a u)

theorem readout_preserves_the_exact_authoritative_use (a : OriginalSourceQualification g rest s)
    (u : RatioUse (receivePoint a)) : (ratioReadout a u).1 = u := rfl

theorem readout_preserves_source_qualification_and_C (a : OriginalSourceQualification g rest s)
    (u : RatioUse (receivePoint a)) :
    (receivePoint a).parent.val.C = ⟨authoritativeCharge rest s,a.psm4⟩ ∧
    (ratioReadout a u).1.witnessed = u.witnessed := ⟨rfl,rfl⟩

theorem authoritative_ratio_detection_survives_all_lawful_decoded_presentations
    (a : OriginalSourceQualification g rest s) (u : RatioUse (receivePoint a))
    (Q : ChargeCoordinate m.chargeSite) :
    AASC.SMRelativePresentation.coordinateReply Q
      (receiveApplication a u.witnessed.val.actual) u.witnessed.val.role u.witnessed.val.query ≠
    AASC.SMRelativePresentation.coordinateReply Q
      (receiveApplication a u.witnessed.val.varied) u.witnessed.val.role u.witnessed.val.query :=
  AASC.SMRelativePresentation.original_relative_change_remains_detected Q
    (receivePresentation a u.witnessed.val)

end AASC.SMAuthoritativeRatio
