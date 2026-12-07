import SSMOriginalCharacterInvocation

/-! Original SR3 deformation / SR4 Def15.1,Th21.3 character slice.
The SAME whole DefBase Request/Domain/probe correspondence is retained. Its
genuine character applicability is prior original authority, not defined by
answers or by preservation. The source-only preservation clause is exposed
BEFORE qualification alongside the WHOLE old SR3 qualification and585 lattice
slice. Native/quotient guards are derived through four actual phase actions.
No all-request character availability, retained phase-output CharacterUse,
new reduction, physical occupancy, actual retirement or fullKchar is claimed.
Source paths retain ACTUAL classified-result endpoints. Query frames and
classified result contexts are not identified. Source producer interpretation,
partial path/probe/quotient authority and the complete original slice remain
original conditional inputs; these types do not certify arbitrary source data. -/
namespace AASC.SMCharacterContinuation
open AASC.SMA5 AASC.SMA6 AASC.SMAnomaly AASC.SMChargeAttachment
  AASC.SMPreparedSource AASC.SMA4Origin AASC.SMA4Retention AASC.SMAbelianAction
  AASC.SMChargeNeutral AASC.SMAuthoritativeRatio AASC.SMSourceChargeInput
  AASC.SMResidualRatio AASC.SMLatticeSource AASC.SMLatticeResidual
  AASC.SMLatticeComparison AASC.SMLatticeContinuation AASC.SMOriginalKlat
  AASC.SMSameSourceRatioResidual AASC.SMPeriodicCharacter
  AASC.SMCompleteCharacterSource AASC.SMCharacterAnomaly
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}

open AASC.SMCharacterResidual

open AASC.SMLatticeContinuation

section Source
variable {d0 : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d0.particles}
  {p : Programme (AASC.SMCharacterOperation.graphs o) d0.formation}
  {s : OriginalStateFormation (d0 := d0) (AASC.SMCharacterOperation.graphs o)}
  {encoding : OriginalEncoding p s} {J : OriginalSourceRelations p}
  {a : OriginalModuleInputs (source (prepared p s encoding))}
  {sectors : a.SectorLedger} {product : a.ProductStatus sectors} {coupled : a.CoupledLedger sectors}
  (raw : OriginalRawSource p (constructedOutput p s encoding))
  (base : AbelianRefinement (source (prepared p s encoding)).chargeSite)



/-- The actual classified result of the original phase Call, not the input
classification reused by the query-coordinate presentation. -/
def phaseResultFrame (z : SourcePhase (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base) :
    SourceFrame (AASC.SMCharacterOperation.graphs o) :=
  let P := raw.programme z.character.origin
  let result := AASC.SMCharacterOperation.phaseResult o P.family z.phase.parameter
    P.inputIndex P.inputState z.phase.domain
  ⟨localDomain P.inputIndex,localParticle P.inputIndex,result.context,result.response⟩

def phaseObservation (z : SourcePhase (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base) (role : LedgerRole) (probe : p.AD role) :=
  originalRead p (constructedOutput p s encoding) (raw.programme z.character.origin).inputIndex
    (rawPhaseOutput _ z.phase) role probe

/-- Actual original source character projection: all phase calls retain their
whole source origin/domain/history. Paths have their source-declared ACTUAL
classified endpoints. The heterogeneous recipes are the original source ones. -/
structure CharacterPacket where
  beforeLeft : SourcePhase (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base
  beforeRight : SourcePhase (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base
  afterLeft : SourcePhase (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base
  afterRight : SourcePhase (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base
  leftPath : SourcePath (AASC.SMCharacterOperation.graphs o) p J
    (phaseResultFrame raw base beforeLeft) (phaseResultFrame raw base afterLeft)
  rightPath : SourcePath (AASC.SMCharacterOperation.graphs o) p J
    (phaseResultFrame raw base beforeRight) (phaseResultFrame raw base afterRight)
  before : ProbeComparison p
  after : ProbeComparison p

variable {raw base} {P : RawProgramme (prepared p s encoding)} {B : Type}
  (schema : BaselineSchema p s encoding P J B)

/-- The genuine ORIGINAL character-facing restriction of the SAME source
DefBase authority. Applicable is the complete original pre-answer consumer
incidence, not a selected successful subfamily or a preservation predicate.
No character packet is required at every lattice/non-character request.
The actual original correspondence is retained, not replaced by this slice. -/
structure CharacterRestriction where
  Applicable : (b : B) → (request : schema.Request b) → (domain : schema.Domain b request) →
    schema.ProbeCorrespondence b request domain → Type
  packet : (b : B) → (request : schema.Request b) → (domain : schema.Domain b request) →
    (correspondence : schema.ProbeCorrespondence b request domain) →
    Applicable b request domain correspondence →
    CharacterPacket (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base

variable {schema}

abbrev CharacterAuthority (restriction : CharacterRestriction (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base) schema)
    (b : B) (request : schema.Request b) (domain : schema.Domain b request) :=
  restriction.Applicable b request domain (schema.probes b request domain)

def packetFor (restriction : CharacterRestriction (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base) schema)
    (b : B) (request : schema.Request b) (domain : schema.Domain b request)
    (authority : CharacterAuthority restriction b request domain) :=
  restriction.packet b request domain (schema.probes b request domain) authority

def beforeSource (w : CharacterPacket (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base) : Prop :=
  w.before.relation (phaseObservation raw base w.beforeLeft w.before.leftRole w.before.leftQuery)
    (phaseObservation raw base w.beforeRight w.before.rightRole w.before.rightQuery)

def afterSource (w : CharacterPacket (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base) : Prop :=
  w.after.relation (phaseObservation raw base w.afterLeft w.after.leftRole w.after.leftQuery)
    (phaseObservation raw base w.afterRight w.after.rightRole w.after.rightQuery)

/-- Original source-level SR3/SR4 bounded-comparison preservation on exactly
the declared character slice, before any native result or qualification. -/
def CharacterSourcePreserving (restriction : CharacterRestriction (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base) schema)
    (b : B) : Prop :=
  ∀ (request : schema.Request b) (domain : schema.Domain b request)
    (authority : CharacterAuthority restriction b request domain),
    beforeSource (packetFor restriction b request domain authority) ↔
      afterSource (packetFor restriction b request domain authority)

end Source

/-- Source-first exposure, never an eliminator for an arbitrary old flag.
Retain WHOLE old source qualification. The actual instantiated slice below
is only original source comparison preservation; no native guard is an input. -/
def withCharacterSourceClause {m : SourceModules y} (g : OriginalQualifications m)
    (slice : m.DefBase → Prop) : OriginalQualifications m where
  SR2 := g.SR2
  SR3 := fun clause r => match clause with
    | .deformation => g.SR3 .deformation r ∧ slice r.DefBase
    | other => g.SR3 other r

theorem source_clause_retains_whole_original_qualification {m : SourceModules y}
    (g : OriginalQualifications m) (slice : m.DefBase → Prop) (clause : OtherSR3Clause)
    (r : RepresentationData m) (h : (withCharacterSourceClause g slice).SR3 clause r) :
    g.SR3 clause r := by
  cases clause <;> first | exact h | exact h.1

section Current
open AASC.SMAnomaly AASC.SMLatticeSource AASC.SMLatticeContinuation
  AASC.SMOriginalKlat AASC.SMSameSourceRatioResidual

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
  {H : SourceFamily (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base)}
  {L : SchemaFamily P}
  {other : OtherResidualCarriers (prepared p s encoding) (QualifiedSourceZ originalQualification)}
  {V : OriginalFullV (prepared p s encoding) (QualifiedSourceZ originalQualification)
    (sourceCarriers (extendedSignature (characterSignature S H) P L) other)}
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


variable (q : OriginalSourceQualification
  (expandedQualifications p s encoding P J V a sectors product coupled dSchema (withCharacterSourceClause g (CharacterSourcePreserving restriction)))
  (currentRest (raw := raw) (base := base) (nLat := nLat) (laws := laws)
    (rest := sharedSourceRest (base := base) rest) initial realization) (ownedProgramme nRatio))




/-- Forget only the exposed character slice, retaining the WHOLE old SR3
and lattice qualifications on exactly the same original data. No old point
is upgraded to the stronger source qualification by this map. -/
def forgetCharacterSourceQualification : OriginalSourceQualification
    (expandedQualifications p s encoding P J V a sectors product coupled dSchema g)
    (currentRest (raw := raw) (base := base) (nLat := nLat) (laws := laws)
      (rest := sharedSourceRest (base := base) rest) initial realization) (ownedProgramme nRatio) where
  psm4 := q.psm4
  sr2 := q.sr2
  sr3 := by
    intro clause
    have h := q.sr3 clause
    cases clause <;> first
      | exact h
      | exact ⟨h.1.1,h.2⟩

theorem forget_character_clause_preserves_whole_original_candidate :
    (receivePoint (forgetCharacterSourceQualification (initial := initial) (realization := realization) q)).parent.val =
      (receivePoint q).parent.val := rfl

include q in
theorem original_qualification_supplies_character_source_law :
    CharacterSourcePreserving restriction baseline := (q.sr3 .deformation).1.2

theorem current_character_baseline_is_same_whole_source_baseline :
    (receivePoint q).parent.val.DefBase = baseline := rfl

def currentPacket (request : dSchema.Request baseline) (domain : dSchema.Domain baseline request)
    (authority : CharacterAuthority restriction baseline request domain) :=
  packetFor restriction baseline request domain authority

structure NativePerformance (request : dSchema.Request baseline) (domain : dSchema.Domain baseline request)
    (authority : CharacterAuthority restriction baseline request domain) where
  beforeLeft : PhaseLift (initial := initial) (realization := realization) q (currentPacket request domain authority).beforeLeft
  beforeRight : PhaseLift (initial := initial) (realization := realization) q (currentPacket request domain authority).beforeRight
  afterLeft : PhaseLift (initial := initial) (realization := realization) q (currentPacket request domain authority).afterLeft
  afterRight : PhaseLift (initial := initial) (realization := realization) q (currentPacket request domain authority).afterRight

theorem every_original_admitted_character_request_has_native_performance
    (request : dSchema.Request baseline) (domain : dSchema.Domain baseline request)
    (authority : CharacterAuthority restriction baseline request domain) :
    Nonempty (NativePerformance (initial := initial) (realization := realization) q request domain authority) := by
  obtain ⟨bl⟩ := every_original_single_request_has_native_lift
    (phaseRequest (phaseApplication (initial := initial) (realization := realization) q (currentPacket request domain authority).beforeLeft))
  obtain ⟨br⟩ := every_original_single_request_has_native_lift
    (phaseRequest (phaseApplication (initial := initial) (realization := realization) q (currentPacket request domain authority).beforeRight))
  obtain ⟨al⟩ := every_original_single_request_has_native_lift
    (phaseRequest (phaseApplication (initial := initial) (realization := realization) q (currentPacket request domain authority).afterLeft))
  obtain ⟨ar⟩ := every_original_single_request_has_native_lift
    (phaseRequest (phaseApplication (initial := initial) (realization := realization) q (currentPacket request domain authority).afterRight))
  exact ⟨⟨bl,br,al,ar⟩⟩

def nativeObservation (z : SourcePhase (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base)
    (lift : PhaseLift (initial := initial) (realization := realization) q z) (role : LedgerRole) (probe : p.AD role) :=
  (AASC.SMSameSourceCharacterAdmission.reply q
    (phaseQuestion (initial := initial) (realization := realization) q z lift role probe)).1

theorem phase_native_observation_matches_original_source
    (z : SourcePhase (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base)
    (lift : PhaseLift (initial := initial) (realization := realization) q z) (role : LedgerRole) (probe : p.AD role) :
    (p.answerEq role probe).r (phaseObservation raw base z role probe)
      (nativeObservation (initial := initial) (realization := realization) q z lift role probe) :=
  single_action_witness_square lift role probe

/-- The ACTUAL existing character quotient reader, not a new displayed
coordinate or a claim that an arbitrary phase result is retained as a use. -/
def coordinateObservation (z : SourcePhase (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base)
    (lift : PhaseLift (initial := initial) (realization := realization) q z) (role : LedgerRole) (probe : p.AD role) :=
  (AASC.SMSameSourceCharacterAdmission.reply q
    (phaseQuestion (initial := initial) (realization := realization) q z lift role probe)).2

theorem coordinate_observation_is_actual_native_quotient
    (z : SourcePhase (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base)
    (lift : PhaseLift (initial := initial) (realization := realization) q z) (role : LedgerRole) (probe : p.AD role) :
    coordinateObservation (initial := initial) (realization := realization) q z lift role probe =
      Quotient.mk (p.answerEq role probe) (nativeObservation (initial := initial) (realization := realization) q z lift role probe) := rfl

variable {request : dSchema.Request baseline} {domain : dSchema.Domain baseline request}
  {authority : CharacterAuthority restriction baseline request domain}
  (u : NativePerformance (initial := initial) (realization := realization) q request domain authority)

def beforeNative : Prop :=
  let w := currentPacket request domain authority
  w.before.relation
    (nativeObservation (initial := initial) (realization := realization) q w.beforeLeft u.beforeLeft w.before.leftRole w.before.leftQuery)
    (nativeObservation (initial := initial) (realization := realization) q w.beforeRight u.beforeRight w.before.rightRole w.before.rightQuery)

def afterNative : Prop :=
  let w := currentPacket request domain authority
  w.after.relation
    (nativeObservation (initial := initial) (realization := realization) q w.afterLeft u.afterLeft w.after.leftRole w.after.leftQuery)
    (nativeObservation (initial := initial) (realization := realization) q w.afterRight u.afterRight w.after.rightRole w.after.rightQuery)

theorem before_native_is_original_character_source_comparison :
    beforeSource (currentPacket request domain authority) ↔ beforeNative (initial := initial) (realization := realization) q u :=
  (currentPacket request domain authority).before.respects _ _ _ _
    (phase_native_observation_matches_original_source (initial := initial) (realization := realization) q _ u.beforeLeft _ _)
    (phase_native_observation_matches_original_source (initial := initial) (realization := realization) q _ u.beforeRight _ _)

theorem after_native_is_original_character_source_comparison :
    afterSource (currentPacket request domain authority) ↔ afterNative (initial := initial) (realization := realization) q u :=
  (currentPacket request domain authority).after.respects _ _ _ _
    (phase_native_observation_matches_original_source (initial := initial) (realization := realization) q _ u.afterLeft _ _)
    (phase_native_observation_matches_original_source (initial := initial) (realization := realization) q _ u.afterRight _ _)

theorem original_source_qualification_derives_character_continuation_guard :
    beforeNative (initial := initial) (realization := realization) q u ↔
      afterNative (initial := initial) (realization := realization) q u :=
  (before_native_is_original_character_source_comparison (initial := initial) (realization := realization) q u).symm.trans
    ((original_qualification_supplies_character_source_law (initial := initial) (realization := realization) q request domain authority).trans
      (after_native_is_original_character_source_comparison (initial := initial) (realization := realization) q u))

theorem character_continuation_preserves_original_distinction :
    (¬ beforeNative (initial := initial) (realization := realization) q u) ↔
      ¬ afterNative (initial := initial) (realization := realization) q u := by
  have h := original_source_qualification_derives_character_continuation_guard (initial := initial) (realization := realization) q u
  exact ⟨fun hbefore hafter => hbefore (h.mpr hafter),fun hafter hbefore => hafter (h.mp hbefore)⟩

def beforeCoordinate : Prop :=
  let w := currentPacket request domain authority
  quotientRelation p w.before
    (coordinateObservation (initial := initial) (realization := realization) q w.beforeLeft u.beforeLeft w.before.leftRole w.before.leftQuery)
    (coordinateObservation (initial := initial) (realization := realization) q w.beforeRight u.beforeRight w.before.rightRole w.before.rightQuery)

def afterCoordinate : Prop :=
  let w := currentPacket request domain authority
  quotientRelation p w.after
    (coordinateObservation (initial := initial) (realization := realization) q w.afterLeft u.afterLeft w.after.leftRole w.after.leftQuery)
    (coordinateObservation (initial := initial) (realization := realization) q w.afterRight u.afterRight w.after.rightRole w.after.rightQuery)

theorem before_coordinate_is_actual_native_comparison :
    beforeCoordinate (initial := initial) (realization := realization) q u ↔
      beforeNative (initial := initial) (realization := realization) q u :=
  quotient_relation_exact p (currentPacket request domain authority).before _ _

theorem after_coordinate_is_actual_native_comparison :
    afterCoordinate (initial := initial) (realization := realization) q u ↔
      afterNative (initial := initial) (realization := realization) q u :=
  quotient_relation_exact p (currentPacket request domain authority).after _ _

theorem original_character_quotient_continuation_guard :
    beforeCoordinate (initial := initial) (realization := realization) q u ↔
      afterCoordinate (initial := initial) (realization := realization) q u :=
  (before_coordinate_is_actual_native_comparison (initial := initial) (realization := realization) q u).trans
    ((original_source_qualification_derives_character_continuation_guard (initial := initial) (realization := realization) q u).trans
      (after_coordinate_is_actual_native_comparison (initial := initial) (realization := realization) q u).symm)

/-- The complete original authority and source paths remain in the value;
all four native observations are computed actual phase replies. -/
def continuationReadout :=
  let w := currentPacket request domain authority
  (request,domain,dSchema.probes baseline request domain,authority,baseline,w,
    (receivePoint q).parent.val.V,(receivePoint q).parent.val.Z,u,
    nativeObservation (initial := initial) (realization := realization) q w.beforeLeft u.beforeLeft w.before.leftRole w.before.leftQuery,
    nativeObservation (initial := initial) (realization := realization) q w.beforeRight u.beforeRight w.before.rightRole w.before.rightQuery,
    nativeObservation (initial := initial) (realization := realization) q w.afterLeft u.afterLeft w.after.leftRole w.after.leftQuery,
    nativeObservation (initial := initial) (realization := realization) q w.afterRight u.afterRight w.after.rightRole w.after.rightQuery)

theorem continuation_readout_retains_original_authority_baseline_and_packet :
    (continuationReadout (initial := initial) (realization := realization) q u).1 = request ∧
    (continuationReadout (initial := initial) (realization := realization) q u).2.1 = domain ∧
    (continuationReadout (initial := initial) (realization := realization) q u).2.2.1 = dSchema.probes baseline request domain ∧
    (continuationReadout (initial := initial) (realization := realization) q u).2.2.2.1 = authority ∧
    (continuationReadout (initial := initial) (realization := realization) q u).2.2.2.2.1 = baseline ∧
    (continuationReadout (initial := initial) (realization := realization) q u).2.2.2.2.2.1 = currentPacket request domain authority ∧
    (continuationReadout (initial := initial) (realization := realization) q u).2.2.2.2.2.2.1 = V := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def CharacterContinuationGuard : Prop :=
  ∀ (request : dSchema.Request baseline) (domain : dSchema.Domain baseline request)
    (authority : CharacterAuthority restriction baseline request domain),
    Nonempty (NativePerformance (initial := initial) (realization := realization) q request domain authority) ∧
    ∀ u : NativePerformance (initial := initial) (realization := realization) q request domain authority,
      (beforeNative (initial := initial) (realization := realization) q u ↔ afterNative (initial := initial) (realization := realization) q u) ∧
      (beforeCoordinate (initial := initial) (realization := realization) q u ↔ afterCoordinate (initial := initial) (realization := realization) q u)

theorem original_qualified_character_continuation_receiver :
    CharacterContinuationGuard (initial := initial) (realization := realization) q := by
  intro request domain authority
  exact ⟨every_original_admitted_character_request_has_native_performance (initial := initial) (realization := realization) q request domain authority,
    fun u => ⟨original_source_qualification_derives_character_continuation_guard (initial := initial) (realization := realization) q u,
      original_character_quotient_continuation_guard (initial := initial) (realization := realization) q u⟩⟩

end Current
end AASC.SMCharacterContinuation
