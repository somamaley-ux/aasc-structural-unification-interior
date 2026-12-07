import SSMOriginalCharacterSharedGuards

/-! Original SR4Def14.1/Th21.3 ratio-facing SAME DefBase receiving.
Original source law and actual partial PSM3 receipts stay conditional. No fullKrat is claimed. -/
namespace AASC.SMRatioContinuation
open AASC.SMA5 AASC.SMA6 AASC.SMAnomaly AASC.SMChargeAttachment
  AASC.SMPreparedSource AASC.SMA4Origin AASC.SMA4Retention AASC.SMAbelianAction
  AASC.SMChargeNeutral AASC.SMAuthoritativeRatio AASC.SMSourceChargeInput
  AASC.SMResidualRatio AASC.SMLatticeSource AASC.SMLatticeResidual
  AASC.SMLatticeComparison AASC.SMLatticeContinuation AASC.SMOriginalKlat
  AASC.SMSameSourceRatioResidual AASC.SMPeriodicCharacter
  AASC.SMCompleteCharacterSource AASC.SMCharacterAnomaly AASC.SMCharacterResidual
set_option autoImplicit false
set_option maxHeartbeats 1500000
open AASC.SMCharacterPeriod AASC.SMCharacterContinuation
variable {I : Type} {D : I} {y : OriginalYD I D}

open AASC.SMCharacterFullProfile

section InputReceipts
variable {m : SourceModules y}
/-- Fixed ORIGINAL E input and its actual partial PSM3 realization/product
receipts. These are primitive per-application data, not final guard equations. -/
structure InputLift (c : ResponseCore m) (i : m.responseSource.ParticleLocalIndex)
    (e : m.responseSource.E i) where
  native : m.V c.A.val i
  realization : m.alpha c.A.val i e native
  retained : m.retainedResponse c.A.val ⟨i,e,native,realization⟩
  productRole : m.ProductRole c.sectors c.product c.coupled
  productWitness : m.productIncidence c.sectors c.product c.coupled c.A.val
    ⟨i,e,native,realization⟩ productRole

def inputReceipt {c : ResponseCore m} {i : m.responseSource.ParticleLocalIndex}
    {e : m.responseSource.E i} (u : InputLift c i e) : SourceInputAt c i u.native :=
  ⟨e,u.realization,u.retained,u.productRole,u.productWitness⟩

variable {d : OriginalPreparation y} {R : OriginalProgramme d} {Z : Type}
  {signature : OriginalRedChSignature d R} {other : OtherResidualCarriers d Z}
  {V : OriginalFullV d Z (sourceCarriers signature other)}
  {a : OriginalModuleInputs (source d)} {c : OriginalCoreInputs (modules V a)}
  (n : OriginalNativeProgramme V a c) {k : R.Probe}

structure ApplicationLift (u : OriginalApplication R k) where
  left : InputLift (core V a c) u.i u.left
  right : InputLift (core V a c) u.j u.right
  nativeDomain : n.Domain k u.i u.j left.native right.native
  outputRealization : (modules V a).alpha (core V a c).A.val (R.outputIndex k)
    (originalOutput u) (n.operation k u.i u.j left.native right.native nativeDomain)

/-- Execute the SAME original source operation and actual licensed native half.
The raw input/domain/admission are copied from u, not supplied as a matching law. -/
def receiveApplication {u : OriginalApplication R k} (l : ApplicationLift n u) :
    SourceApplication (AASC.SMResidualRatio.programme n) k where
  i := u.i
  j := u.j
  v := l.left.native
  w := l.right.native
  nativeDomain := l.nativeDomain
  original :=
    { left := inputReceipt l.left
      right := inputReceipt l.right
      admission := u.admission
      sourceDomain := u.domain
      outputRealization := l.outputRealization }

theorem native_application_keeps_exact_original_input_domain_and_operation
    {u : OriginalApplication R k} (l : ApplicationLift n u) :
    AASC.SMResidualRatio.forgetApplication (receiveApplication n l) = u ∧
    AASC.SMAuthoritativeRatio.sourceOutput (receiveApplication n l) = originalOutput u := by
  cases u
  exact ⟨rfl,rfl⟩
end InputReceipts

section Source
variable {d0 : OriginalPreparation y} {R0 : ResponseGraphs d0.particles}
  {p : Programme R0 d0.formation} {s : OriginalStateFormation (d0 := d0) R0}
  {encoding : OriginalEncoding p s} {J : OriginalSourceRelations p}
  (R : OriginalProgramme (prepared p s encoding))

/-- Original ACTUAL classified result context, absent from the E-only programme.
It is retained from its source operation, not inferred equal to formation origin.
The response itself is always computed by the original joint operation. -/
structure ResultContext {k : R.Probe} (_u : OriginalApplication R k) where
  context : ClassifiedContext d0.particles (localDomain (R.outputIndex k)) (localParticle (R.outputIndex k))

def resultFrame {k : R.Probe} {u : OriginalApplication R k} (c : ResultContext R u) : SourceFrame R0 :=
  ⟨localDomain (R.outputIndex k),localParticle (R.outputIndex k),c.context,originalOutput u⟩

def sourceObservation {k : R.Probe} (u : OriginalApplication R k) (role : LedgerRole) (probe : p.AD role) :=
  AASC.SMA4Origin.originalRead p (constructedOutput p s encoding) (R.outputIndex k) (originalOutput u) role probe

/-- Before/after WHOLE original variations, including both joint inputs,
admissions, domains and Type-valued Change. No detected-result field occurs. -/
structure RatioPacket where
  before : OriginalVariation R
  after : OriginalVariation R
  beforeActualContext : ResultContext R before.actual
  beforeVariedContext : ResultContext R before.varied
  afterActualContext : ResultContext R after.actual
  afterVariedContext : ResultContext R after.varied
  actualPath : SourcePath R0 p J (resultFrame R beforeActualContext) (resultFrame R afterActualContext)
  variedPath : SourcePath R0 p J (resultFrame R beforeVariedContext) (resultFrame R afterVariedContext)
  beforeProbe : ProbeComparison p
  afterProbe : ProbeComparison p

def beforeSource (w : RatioPacket (p := p) (s := s) (encoding := encoding) (J := J) R) : Prop :=
  w.beforeProbe.relation (sourceObservation R w.before.actual w.beforeProbe.leftRole w.beforeProbe.leftQuery)
    (sourceObservation R w.before.varied w.beforeProbe.rightRole w.beforeProbe.rightQuery)

def afterSource (w : RatioPacket (p := p) (s := s) (encoding := encoding) (J := J) R) : Prop :=
  w.afterProbe.relation (sourceObservation R w.after.actual w.afterProbe.leftRole w.afterProbe.leftQuery)
    (sourceObservation R w.after.varied w.afterProbe.rightRole w.afterProbe.rightQuery)

variable {P : AASC.SMLatticeResidual.RawProgramme (prepared p s encoding)} {B : Type}
  (schema : BaselineSchema p s encoding P J B)

/-- Complete ORIGINAL pre-answer ratio incidence of the SAME DefBase authority.
No packet is required at unrelated lattice/character requests. These types do
not certify arbitrary data as the original source; genuine interpretation and
complete original domains are retained conditional inputs. -/
structure RatioRestriction where
  Applicable : (b : B) → (request : schema.Request b) → (domain : schema.Domain b request) →
    schema.ProbeCorrespondence b request domain → Type
  packet : (b : B) → (request : schema.Request b) → (domain : schema.Domain b request) →
    (probes : schema.ProbeCorrespondence b request domain) → Applicable b request domain probes →
    RatioPacket (p := p) (s := s) (encoding := encoding) (J := J) R

variable {R schema}
abbrev RatioAuthority (restriction : RatioRestriction R schema)
    (b : B) (request : schema.Request b) (domain : schema.Domain b request) :=
  restriction.Applicable b request domain (schema.probes b request domain)

def packetFor (restriction : RatioRestriction R schema)
    (b : B) (request : schema.Request b) (domain : schema.Domain b request)
    (authority : RatioAuthority restriction b request domain) :=
  restriction.packet b request domain (schema.probes b request domain) authority

/-- Only original SOURCE comparison preservation. No native, Q, NF or guard
result occurs, and no future detected ratio witness is received. -/
def RatioSourcePreserving (restriction : RatioRestriction R schema) (b : B) : Prop :=
  ∀ (request : schema.Request b) (domain : schema.Domain b request)
    (authority : RatioAuthority restriction b request domain),
    beforeSource R (packetFor restriction b request domain authority) ↔
      afterSource R (packetFor restriction b request domain authority)
end Source

section Current
variable {d0 : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d0.particles}
  {p : Programme (AASC.SMCharacterOperation.graphs o) d0.formation}
  {s : OriginalStateFormation (d0 := d0) (AASC.SMCharacterOperation.graphs o)}
  {encoding : OriginalEncoding p s} {P : AASC.SMLatticeResidual.RawProgramme (prepared p s encoding)}
  {J : OriginalSourceRelations p}
  {a : OriginalModuleInputs (source (prepared p s encoding))}
  {sectors : a.SectorLedger} {product : a.ProductStatus sectors} {coupled : a.CoupledLedger sectors}
  {A : {A : a.Algebra // a.algebraQualified A}}
  {raw : OriginalRawSource p (constructedOutput p s encoding)}
  {base : AbelianRefinement (source (prepared p s encoding)).chargeSite}
  {recipe : OriginalCharacterAnomalyRecipe (p := p) (s := s) (encoding := encoding)
    (P := P) (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled)
    (A := A) raw base}
  {originalQualification : AnAlgRefOutput (sourceSchema recipe) → Prop}
  {classSchema : ClassSchema (p := p) (s := s) (encoding := encoding) (P := P)}
  {originalClassQualification : ClassSourceOutput classSchema → Prop}
  {ratioP : OriginalProgramme (prepared p s encoding)}
  {S : OriginalRedChSignature (prepared p s encoding) ratioP}
  {C : CoreFamily (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base)}
  {L : SchemaFamily P}
  {other : OtherResidualCarriers (prepared p s encoding) (QualifiedSourceZ originalQualification)}
  {V : OriginalFullV (prepared p s encoding) (QualifiedSourceZ originalQualification)
    (sourceCarriers (extendedSignature (characterSignature S (schemaFamily (completeFamily C))) P L) other)}
  {baseline : a.DefBase} {dSchema : BaselineSchema p s encoding P J a.DefBase}
  {restriction : CharacterRestriction (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base) dSchema}
  {g : OriginalQualifications (modules V (canonicalInputs p s encoding J a sectors product coupled))}
  {nLat : NativeProgramme (V := V) (a := canonicalInputs p s encoding J a sectors product coupled)
    (c := canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)) P}
  {laws : RawClosure P}
  {rest : OriginalChargeRest (modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite}
  {nRatio : OriginalNativeProgramme (P := ratioP) V
    (canonicalInputs p s encoding J a sectors product coupled)
    (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline))}
  (initial : ∀ w, MemberLift (V := V) (a := canonicalInputs p s encoding J a sectors product coupled)
    (c := canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline))
    (raw.programme w).inputIndex (raw.programme w).inputState)
  (realization : ∀ w, AASC.SMCharacterOperation.NativeRealization p (constructedOutput p s encoding)
    V (canonicalInputs p s encoding J a sectors product coupled)
    (core V (canonicalInputs p s encoding J a sectors product coupled)
      (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)))
    (raw.programme w).family)



variable {ratioRestriction : RatioRestriction ratioP dSchema}
  (q : OriginalSourceQualification
    (expandedQualifications p s encoding P J V a sectors product coupled dSchema
      (withCharacterSourceClause (withCharacterSourceClause g (CharacterSourcePreserving restriction))
        (RatioSourcePreserving ratioRestriction)))
    (currentRest (raw := raw) (base := base) (nLat := nLat) (laws := laws)
      (rest := sharedSourceRest (base := base) rest) initial realization) (ownedProgramme nRatio))

/-- Forget only the exposed original ratio source law; preserve the entire599
character-qualified candidate. No homogeneous differently-qualified q identity. -/
def characterQualification : OriginalSourceQualification
    (expandedQualifications p s encoding P J V a sectors product coupled dSchema
      (withCharacterSourceClause g (CharacterSourcePreserving restriction)))
    (currentRest (raw := raw) (base := base) (nLat := nLat) (laws := laws)
      (rest := sharedSourceRest (base := base) rest) initial realization) (ownedProgramme nRatio) where
  psm4 := q.psm4
  sr2 := q.sr2
  sr3 := by
    intro clause
    have h := q.sr3 clause
    cases clause <;> first | exact h | exact ⟨h.1.1,h.2⟩

theorem forget_ratio_law_keeps_entire_character_qualified_source :
    (receivePoint (characterQualification (initial := initial) (realization := realization) q)).parent.val =
      (receivePoint q).parent.val := rfl

include q in
theorem original_qualification_supplies_ratio_source_law : RatioSourcePreserving ratioRestriction baseline :=
  (q.sr3 .deformation).1.2

def currentPacket (request : dSchema.Request baseline) (domain : dSchema.Domain baseline request)
    (authority : RatioAuthority ratioRestriction baseline request domain) :=
  packetFor ratioRestriction baseline request domain authority

/-- Actual ORIGINAL partial PSM3 authority for these four joint applications.
There is no all-raw-request lift existence, total selector or detected-output
restriction. Every given original receipt tuple has exactly one receiving entry. -/
structure NativePerformance (request : dSchema.Request baseline) (domain : dSchema.Domain baseline request)
    (authority : RatioAuthority ratioRestriction baseline request domain) where
  beforeActual : ApplicationLift nRatio (currentPacket request domain authority).before.actual
  beforeVaried : ApplicationLift nRatio (currentPacket request domain authority).before.varied
  afterActual : ApplicationLift nRatio (currentPacket request domain authority).after.actual
  afterVaried : ApplicationLift nRatio (currentPacket request domain authority).after.varied

/-- Covers EVERY supplied original partial receipt tuple, before observing any
comparison result. No inhabitant of a missing raw/native domain is inferred. -/
def receivePerformance (request : dSchema.Request baseline) (domain : dSchema.Domain baseline request)
    (authority : RatioAuthority ratioRestriction baseline request domain)
    (bl : ApplicationLift nRatio (currentPacket request domain authority).before.actual)
    (br : ApplicationLift nRatio (currentPacket request domain authority).before.varied)
    (al : ApplicationLift nRatio (currentPacket request domain authority).after.actual)
    (ar : ApplicationLift nRatio (currentPacket request domain authority).after.varied) :
    NativePerformance (nRatio := nRatio) request domain authority := ⟨bl,br,al,ar⟩

theorem every_given_original_ratio_receipt_tuple_is_consumed
    (request : dSchema.Request baseline) (domain : dSchema.Domain baseline request)
    (authority : RatioAuthority ratioRestriction baseline request domain)
    (bl : ApplicationLift nRatio (currentPacket request domain authority).before.actual)
    (br : ApplicationLift nRatio (currentPacket request domain authority).before.varied)
    (al : ApplicationLift nRatio (currentPacket request domain authority).after.actual)
    (ar : ApplicationLift nRatio (currentPacket request domain authority).after.varied) :
    ∃ u : NativePerformance (nRatio := nRatio) request domain authority,
      u.beforeActual = bl ∧ u.beforeVaried = br ∧ u.afterActual = al ∧ u.afterVaried = ar :=
  ⟨receivePerformance request domain authority bl br al ar,rfl,rfl,rfl,rfl⟩

def nativeObservation {k : ratioP.Probe} {u : OriginalApplication ratioP k}
    (l : ApplicationLift nRatio u) (role : LedgerRole) (probe : p.AD role) :=
  AASC.SMRelativePresentation.nativeReply
    (AASC.SMAuthoritativeRatio.receiveApplication q (receiveApplication nRatio l)) role probe

theorem actual_joint_native_readout_matches_original_source
    {k : ratioP.Probe} {u : OriginalApplication ratioP k}
    (l : ApplicationLift nRatio u) (role : LedgerRole) (probe : p.AD role) :
    (p.answerEq role probe).r (sourceObservation ratioP u role probe)
      (nativeObservation (initial := initial) (realization := realization) q l role probe) :=
  AASC.SMRelativePresentation.original_joint_realization_preserves_reply
    (AASC.SMAuthoritativeRatio.receiveApplication q (receiveApplication nRatio l)) role probe

def coordinateObservation {k : ratioP.Probe} {u : OriginalApplication ratioP k}
    (l : ApplicationLift nRatio u) (role : LedgerRole) (probe : p.AD role) :=
  AASC.SMRelativePresentation.coordinateReply (receivePoint q).parent.val.C.val.Q
    (AASC.SMAuthoritativeRatio.receiveApplication q (receiveApplication nRatio l)) role probe

theorem actual_joint_coordinate_is_native_quotient
    {k : ratioP.Probe} {u : OriginalApplication ratioP k}
    (l : ApplicationLift nRatio u) (role : LedgerRole) (probe : p.AD role) :
    coordinateObservation (initial := initial) (realization := realization) q l role probe =
      Quotient.mk (p.answerEq role probe)
        (nativeObservation (initial := initial) (realization := realization) q l role probe) :=
  AASC.SMRelativePresentation.coordinate_joint_reply_matches_computed_native
    (receivePoint q).parent.val.C.val.Q
    (AASC.SMAuthoritativeRatio.receiveApplication q (receiveApplication nRatio l)) role probe

variable {request : dSchema.Request baseline} {domain : dSchema.Domain baseline request}
  {authority : RatioAuthority ratioRestriction baseline request domain}
  (u : NativePerformance (nRatio := nRatio) request domain authority)

def beforeNative : Prop :=
  let w := currentPacket request domain authority
  w.beforeProbe.relation
    (nativeObservation (initial := initial) (realization := realization) q u.beforeActual w.beforeProbe.leftRole w.beforeProbe.leftQuery)
    (nativeObservation (initial := initial) (realization := realization) q u.beforeVaried w.beforeProbe.rightRole w.beforeProbe.rightQuery)

def afterNative : Prop :=
  let w := currentPacket request domain authority
  w.afterProbe.relation
    (nativeObservation (initial := initial) (realization := realization) q u.afterActual w.afterProbe.leftRole w.afterProbe.leftQuery)
    (nativeObservation (initial := initial) (realization := realization) q u.afterVaried w.afterProbe.rightRole w.afterProbe.rightQuery)

theorem before_native_is_original_ratio_comparison :
    beforeNative (initial := initial) (realization := realization) q u ↔
      beforeSource ratioP (currentPacket request domain authority) := by
  exact ((currentPacket request domain authority).beforeProbe.respects _ _ _ _
    (actual_joint_native_readout_matches_original_source (initial := initial) (realization := realization) q u.beforeActual _ _)
    (actual_joint_native_readout_matches_original_source (initial := initial) (realization := realization) q u.beforeVaried _ _)).symm

theorem after_native_is_original_ratio_comparison :
    afterNative (initial := initial) (realization := realization) q u ↔
      afterSource ratioP (currentPacket request domain authority) := by
  exact ((currentPacket request domain authority).afterProbe.respects _ _ _ _
    (actual_joint_native_readout_matches_original_source (initial := initial) (realization := realization) q u.afterActual _ _)
    (actual_joint_native_readout_matches_original_source (initial := initial) (realization := realization) q u.afterVaried _ _)).symm

theorem original_source_law_derives_actual_ratio_continuation :
    beforeNative (initial := initial) (realization := realization) q u ↔
      afterNative (initial := initial) (realization := realization) q u :=
  (before_native_is_original_ratio_comparison (initial := initial) (realization := realization) q u).trans
    ((original_qualification_supplies_ratio_source_law (initial := initial) (realization := realization) q request domain authority).trans
      (after_native_is_original_ratio_comparison (initial := initial) (realization := realization) q u).symm)

theorem original_ratio_continuation_preserves_distinction :
    (¬ beforeNative (initial := initial) (realization := realization) q u) ↔
      ¬ afterNative (initial := initial) (realization := realization) q u :=
  not_congr (original_source_law_derives_actual_ratio_continuation (initial := initial) (realization := realization) q u)

def beforeCoordinate : Prop :=
  let w := currentPacket request domain authority
  quotientRelation p w.beforeProbe
    (coordinateObservation (initial := initial) (realization := realization) q u.beforeActual w.beforeProbe.leftRole w.beforeProbe.leftQuery)
    (coordinateObservation (initial := initial) (realization := realization) q u.beforeVaried w.beforeProbe.rightRole w.beforeProbe.rightQuery)

def afterCoordinate : Prop :=
  let w := currentPacket request domain authority
  quotientRelation p w.afterProbe
    (coordinateObservation (initial := initial) (realization := realization) q u.afterActual w.afterProbe.leftRole w.afterProbe.leftQuery)
    (coordinateObservation (initial := initial) (realization := realization) q u.afterVaried w.afterProbe.rightRole w.afterProbe.rightQuery)

theorem before_coordinate_is_actual_native_comparison :
    beforeCoordinate (initial := initial) (realization := realization) q u ↔
      beforeNative (initial := initial) (realization := realization) q u := by
  unfold beforeCoordinate
  dsimp only []
  rw [actual_joint_coordinate_is_native_quotient,actual_joint_coordinate_is_native_quotient]
  exact quotient_relation_exact p _ _ _

theorem after_coordinate_is_actual_native_comparison :
    afterCoordinate (initial := initial) (realization := realization) q u ↔
      afterNative (initial := initial) (realization := realization) q u := by
  unfold afterCoordinate
  dsimp only []
  rw [actual_joint_coordinate_is_native_quotient,actual_joint_coordinate_is_native_quotient]
  exact quotient_relation_exact p _ _ _

theorem original_ratio_quotient_continuation_guard :
    beforeCoordinate (initial := initial) (realization := realization) q u ↔
      afterCoordinate (initial := initial) (realization := realization) q u :=
  (before_coordinate_is_actual_native_comparison (initial := initial) (realization := realization) q u).trans
    ((original_source_law_derives_actual_ratio_continuation (initial := initial) (realization := realization) q u).trans
      (after_coordinate_is_actual_native_comparison (initial := initial) (realization := realization) q u).symm)

def readout :=
  (request,domain,authority,dSchema.probes baseline request domain,(receivePoint q).parent.val.DefBase,
    currentPacket request domain authority,u,(receivePoint q).parent.val.V,(receivePoint q).parent.val.Z,
    receiveApplication nRatio u.beforeActual,receiveApplication nRatio u.beforeVaried,
    receiveApplication nRatio u.afterActual,receiveApplication nRatio u.afterVaried)

theorem ratio_readout_retains_original_request_authority_packet_and_source :
    (readout (initial := initial) (realization := realization) q u).1 = request ∧
    (readout (initial := initial) (realization := realization) q u).2.1 = domain ∧
    (readout (initial := initial) (realization := realization) q u).2.2.1 = authority ∧
    (readout (initial := initial) (realization := realization) q u).2.2.2.2.1 = baseline ∧
    (readout (initial := initial) (realization := realization) q u).2.2.2.2.2.1 = currentPacket request domain authority :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

omit u in
def RatioContinuationGuard : Prop :=
  ∀ (request : dSchema.Request baseline) (domain : dSchema.Domain baseline request)
    (authority : RatioAuthority ratioRestriction baseline request domain)
    (u : NativePerformance (nRatio := nRatio) request domain authority),
    (beforeNative (initial := initial) (realization := realization) q u ↔ afterNative (initial := initial) (realization := realization) q u) ∧
    ((¬ beforeNative (initial := initial) (realization := realization) q u) ↔ ¬ afterNative (initial := initial) (realization := realization) q u) ∧
    (beforeCoordinate (initial := initial) (realization := realization) q u ↔ afterCoordinate (initial := initial) (realization := realization) q u) ∧
    ((¬ beforeCoordinate (initial := initial) (realization := realization) q u) ↔ ¬ afterCoordinate (initial := initial) (realization := realization) q u)

omit u in
theorem original_qualified_ratio_continuation_receiver :
    RatioContinuationGuard (initial := initial) (realization := realization) q := by
  intro request domain authority u
  exact ⟨original_source_law_derives_actual_ratio_continuation (initial := initial) (realization := realization) q u,
    original_ratio_continuation_preserves_distinction (initial := initial) (realization := realization) q u,
    original_ratio_quotient_continuation_guard (initial := initial) (realization := realization) q u,
    not_congr (original_ratio_quotient_continuation_guard (initial := initial) (realization := realization) q u)⟩

omit u in
theorem same_source_ratio_continuation_and_closed_character_guards
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble) :
    RatioContinuationGuard (initial := initial) (realization := realization) q ∧
    AASC.SMCharacterSharedGuards.CharacterSharedGuards (initial := initial) (realization := realization)
      (characterQualification (initial := initial) (realization := realization) q) :=
  ⟨original_qualified_ratio_continuation_receiver (initial := initial) (realization := realization) q,
    AASC.SMCharacterSharedGuards.original_character_shared_guards_on_canonical_receiver
      (initial := initial) (realization := realization)
        (characterQualification (initial := initial) (realization := realization) q) physicalAdmission⟩
end Current
end AASC.SMRatioContinuation
