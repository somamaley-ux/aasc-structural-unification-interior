import SSMOriginalCharacterResidual

/-! Original A6 Def5.6 / PSM6 11.3 / SR4 Def15.1 conditional source-to-current
periodic receiving. The genuine original partial A6 charge projection and
PSM6 residual COMMON-PROBE operation are upstream source inputs. Their quotient
facing types are not newly derived from arbitrary554/592 data. Actual source
period class equality is used to derive supported-source, reduced-key, plan and
current/NF readout equality. No finished decoding equality is received.
Whole histories remain in original context/authority; no result is selected.
Positive residual standing and actual retirement witnesses remain separate. -/
namespace AASC.SMCharacterPeriod
open AASC.SMA5 AASC.SMA6 AASC.SMAnomaly AASC.SMChargeAttachment
  AASC.SMPreparedSource AASC.SMA4Origin AASC.SMA4Retention AASC.SMAbelianAction
  AASC.SMChargeNeutral AASC.SMAuthoritativeRatio AASC.SMSourceChargeInput
  AASC.SMResidualRatio AASC.SMLatticeSource AASC.SMLatticeResidual
  AASC.SMLatticeComparison AASC.SMLatticeContinuation AASC.SMOriginalKlat
  AASC.SMSameSourceRatioResidual AASC.SMPeriodicCharacter
  AASC.SMCompleteCharacterSource AASC.SMCharacterAnomaly AASC.SMCharacterResidual
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
section Source
variable {d0 : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d0.particles}
  {p : Programme (AASC.SMCharacterOperation.graphs o) d0.formation}
  {s : OriginalStateFormation (d0 := d0) (AASC.SMCharacterOperation.graphs o)}
  {encoding : OriginalEncoding p s} {J : OriginalSourceRelations p}
  {a : OriginalModuleInputs (source (prepared p s encoding))}
  {sectors : a.SectorLedger} {product : a.ProductStatus sectors} {coupled : a.CoupledLedger sectors}
  (raw : OriginalRawSource p (constructedOutput p s encoding))
  (base : AbelianRefinement (source (prepared p s encoding)).chargeSite)

abbrev SourceClass := AASC.SMChargeAttachment.ChargeClass (source (prepared p s encoding)).chargeSite

def phaseClass (z : SourcePhase (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base) : SourceClass (p := p) (s := s) (encoding := encoding) :=
  AASC.SMChargeAttachment.chargeClass (source (prepared p s encoding)).chargeSite
    ⟨(raw.programme z.character.origin).inputIndex,rawPhaseOutput _ z.phase⟩

/-- ORIGINAL full application-period relation, on the exact same whole original
source witness. Equalities identify header fields, not outputs or native histories.
All source applicationEq comparisons are covered, not merely a chosen period. -/
structure OriginalPeriodCase (ab : PhasePair (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base) where
  witness : SourceCharacter (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base
  left : RawPhaseApplication (raw.programme witness.origin)
  right : RawPhaseApplication (raw.programme witness.origin)
  leftHeader : ab.1 = ⟨witness,left⟩
  rightHeader : ab.2 = ⟨witness,right⟩
  related : (raw.period witness.origin).applicationEq.r left right

theorem original_period_case_has_equal_full_source_classes
    {ab : PhasePair (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base}
    (period : OriginalPeriodCase raw base ab) : phaseClass raw base ab.1 = phaseClass raw base ab.2 := by
  rcases period with ⟨w,l,r,hl,hr,related⟩
  rw [hl,hr]
  apply (source_charge_class_exact (source (prepared p s encoding)).chargeSite _ _).mpr
  exact (raw.laws w.origin).periodic l r related

/-- Genuine ORIGINAL source projections at one fixed complete joint reduction
context and one original common-probe context. This is the actual original
partial A6 reduction and PSM6 query operation, not a total charge-only map and
not a certificate of current/NF equality. If the original family lacks this
lawful projection, no instance or survival claim is inferred.
SourceDomain/TargetDomain are ORIGINAL admissible class domains. Their proofs
are projections of exact Type-valued invocation authority. They are not defined
as Nonempty history, and no history/result is selected from them. -/
structure OriginalCore
    (r : OriginalRefinementData (prepared p s encoding).reduction (prepared p s encoding).schema)
    (x : ResidualImage (prepared p s encoding).reduction) (hx : r.Retained x) where
  Record : Type
  Domain : Record → Type
  header : (w : Record) → Domain w → PhasePair (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base
  OriginalComparison : PhasePair (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base → Type
  Operation : Type
  Request : (ab : PhasePair (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base) → OriginalComparison ab → Type
  RequestDomain : Operation → (ab : PhasePair (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base) → (c : OriginalComparison ab) → Request ab c → Type
  Answer : (w : Record) → Domain w → Type
  answerEq : (w : Record) → (d : Domain w) → Setoid (Answer w d)
  ReductionContext : Type
  Context : (w : Record) → Domain w → Type
  reductionContext : (w : Record) → (d : Domain w) → Context w d → ReductionContext
  context : (op : Operation) → (ab : PhasePair (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base) →
    (w : Record) → (d : Domain w) → (c : OriginalComparison ab) → (req : Request ab c) → RequestDomain op ab c req → Context w d
  SourceDomain : Operation → ReductionContext → SourceClass (p := p) (s := s) (encoding := encoding) → Prop
  reduce : (op : Operation) → (rc : ReductionContext) →
    {key : SourceClass (p := p) (s := s) (encoding := encoding) // SourceDomain op rc key} →
    AASC.SMA6.ChargeClass (prepared p s encoding).reduction
  TargetDomain : Operation → (w : Record) → (d : Domain w) → Context w d →
    AASC.SMA6.ChargeClass (prepared p s encoding).reduction → Prop
  kernel : (op : Operation) → (w : Record) → (d : Domain w) → (ctx : Context w d) →
    {key : AASC.SMA6.ChargeClass (prepared p s encoding).reduction // TargetDomain op w d ctx key} →
    RawPort (p := p) (s := s) (encoding := encoding) (Answer w d) (answerEq w d)
  sourceLeftSupport : ∀ op ab w d c req (auth : RequestDomain op ab c req),
    SourceDomain op (reductionContext w d (context op ab w d c req auth)) (phaseClass raw base ab.1)
  sourceRightSupport : ∀ op ab w d c req (auth : RequestDomain op ab c req),
    SourceDomain op (reductionContext w d (context op ab w d c req auth)) (phaseClass raw base ab.2)
  targetLeftSupport : ∀ op ab w d c req (auth : RequestDomain op ab c req),
    TargetDomain op w d (context op ab w d c req auth)
      (reduce op (reductionContext w d (context op ab w d c req auth))
        ⟨phaseClass raw base ab.1,sourceLeftSupport op ab w d c req auth⟩)
  targetRightSupport : ∀ op ab w d c req (auth : RequestDomain op ab c req),
    TargetDomain op w d (context op ab w d c req auth)
      (reduce op (reductionContext w d (context op ab w d c req auth))
        ⟨phaseClass raw base ab.2,sourceRightSupport op ab w d c req auth⟩)
  Status : Type
  Restriction : (w : Record) → Domain w → Type
  Remaining : Type

variable {raw base}
  {r : OriginalRefinementData (prepared p s encoding).reduction (prepared p s encoding).schema}
  {x : ResidualImage (prepared p s encoding).reduction} {hx : r.Retained x}
  (C : OriginalCore (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base r x hx)
  (op : C.Operation)
  (ab : PhasePair (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base)
  (w : C.Record) (d : C.Domain w) (c : C.OriginalComparison ab) (req : C.Request ab c)
  (auth : C.RequestDomain op ab c req)

def fullContext := C.context op ab w d c req auth

def leftSourceKey := (⟨phaseClass raw base ab.1,C.sourceLeftSupport op ab w d c req auth⟩ :
  {key : SourceClass (p := p) (s := s) (encoding := encoding) //
    C.SourceDomain op (C.reductionContext w d (fullContext C op ab w d c req auth)) key})

def rightSourceKey := (⟨phaseClass raw base ab.2,C.sourceRightSupport op ab w d c req auth⟩ :
  {key : SourceClass (p := p) (s := s) (encoding := encoding) //
    C.SourceDomain op (C.reductionContext w d (fullContext C op ab w d c req auth)) key})

def leftReducedKey := C.reduce op (C.reductionContext w d (fullContext C op ab w d c req auth))
  (leftSourceKey C op ab w d c req auth)

def rightReducedKey := C.reduce op (C.reductionContext w d (fullContext C op ab w d c req auth))
  (rightSourceKey C op ab w d c req auth)

def leftPlan := C.kernel op w d (fullContext C op ab w d c req auth)
  ⟨leftReducedKey C op ab w d c req auth,C.targetLeftSupport op ab w d c req auth⟩

def rightPlan := C.kernel op w d (fullContext C op ab w d c req auth)
  ⟨rightReducedKey C op ab w d c req auth,C.targetRightSupport op ab w d c req auth⟩

theorem original_period_gives_actual_reduced_key_equality (period : OriginalPeriodCase raw base ab) :
    leftReducedKey C op ab w d c req auth = rightReducedKey C op ab w d c req auth := by
  apply congrArg (C.reduce op (C.reductionContext w d (fullContext C op ab w d c req auth)))
  apply Subtype.ext
  exact original_period_case_has_equal_full_source_classes raw base period

theorem actual_reduced_key_equality_gives_same_common_probe_plan
    (same : leftReducedKey C op ab w d c req auth = rightReducedKey C op ab w d c req auth) :
    leftPlan C op ab w d c req auth = rightPlan C op ab w d c req auth := by
  apply congrArg (C.kernel op w d (fullContext C op ab w d c req auth))
  exact Subtype.ext same

theorem original_period_gives_same_common_probe_plan (period : OriginalPeriodCase raw base ab) :
    leftPlan C op ab w d c req auth = rightPlan C op ab w d c req auth :=
  actual_reduced_key_equality_gives_same_common_probe_plan C op ab w d c req auth
    (original_period_gives_actual_reduced_key_equality C op ab w d c req auth period)

/-- The previously free592 execution is CONSTRUCTED from the two actual
original primitive operations. Both original source keys are independently
computed. The same single common-probe kernel is called twice, not a pair's
different projections and not a duplicated arbitrary left result. -/
def toSchema : SourceSchema (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base r x hx where
  Record := C.Record
  Domain := C.Domain
  header := C.header
  OriginalComparison := C.OriginalComparison
  Operation := C.Operation
  Request := C.Request
  RequestDomain := C.RequestDomain
  Answer := C.Answer
  answerEq := C.answerEq
  execute := fun op ab w d c req auth => (leftPlan C op ab w d c req auth,rightPlan C op ab w d c req auth)
  Status := C.Status
  Restriction := C.Restriction
  Remaining := C.Remaining

abbrev CoreFamily :=
  (r : OriginalRefinementData (prepared p s encoding).reduction (prepared p s encoding).schema) →
  (x : ResidualImage (prepared p s encoding).reduction) → (hx : r.Retained x) →
    OriginalCore (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base r x hx

def schemaFamily (family : CoreFamily (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) (raw := raw) (base := base)) :
    SourceFamily (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base) :=
  fun r x hx => toSchema (family r x hx)

end Source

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
  {C : CoreFamily (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base)}
  {L : SchemaFamily P}
  {other : OtherResidualCarriers (prepared p s encoding) (QualifiedSourceZ originalQualification)}
  {V : OriginalFullV (prepared p s encoding) (QualifiedSourceZ originalQualification)
    (sourceCarriers (extendedSignature (characterSignature S (schemaFamily C)) P L) other)}
  {baseline : a.DefBase} {dSchema : BaselineSchema p s encoding P J a.DefBase}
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
  (expandedQualifications p s encoding P J V a sectors product coupled dSchema g)
  (currentRest (raw := raw) (base := base) (nLat := nLat) (laws := laws)
    (rest := sharedSourceRest (base := base) rest) initial realization) (ownedProgramme nRatio))


def actualCore := C (prepared p s encoding).refinement
  (candidate (prepared p s encoding)).val (candidate (prepared p s encoding)).property

abbrev CurrentQuery := AASC.SMCharacterResidual.Query (H := schemaFamily C)
  (initial := initial) (realization := realization) q

def actualOperation := (AASC.SMCharacterResidual.ownedOutput (H := schemaFamily C)
  (initial := initial) (realization := realization) q).operation

def actualPair (w : CurrentQuery (initial := initial) (realization := realization) q) :=
  AASC.SMCharacterResidual.ownedPair (H := schemaFamily C) (initial := initial) (realization := realization) q w

def currentLeftReducedKey (w : CurrentQuery (initial := initial) (realization := realization) q) :=
  leftReducedKey (actualCore (C := C)) (actualOperation (initial := initial) (realization := realization) q)
    (actualPair (initial := initial) (realization := realization) q w) w.record w.domain w.comparison w.request w.authority

def currentRightReducedKey (w : CurrentQuery (initial := initial) (realization := realization) q) :=
  rightReducedKey (actualCore (C := C)) (actualOperation (initial := initial) (realization := realization) q)
    (actualPair (initial := initial) (realization := realization) q w) w.record w.domain w.comparison w.request w.authority

/-- Actual common-plan equality at this SAME installed source operation.
No entire-candidate charge/per-phase-key identification is asserted or needed. -/
theorem actual_reduced_coalescence_gives_owned_port_equality
    (w : CurrentQuery (initial := initial) (realization := realization) q)
    (same : currentLeftReducedKey (initial := initial) (realization := realization) q w =
      currentRightReducedKey (initial := initial) (realization := realization) q w) :
    (ownedPort (H := schemaFamily C) (initial := initial) (realization := realization) q w).1 =
      (ownedPort (H := schemaFamily C) (initial := initial) (realization := realization) q w).2 :=
  actual_reduced_key_equality_gives_same_common_probe_plan (actualCore (C := C))
    (actualOperation (initial := initial) (realization := realization) q)
    (actualPair (initial := initial) (realization := realization) q w) w.record w.domain w.comparison w.request w.authority same

theorem original_period_gives_owned_port_equality
    (w : CurrentQuery (initial := initial) (realization := realization) q)
    (period : OriginalPeriodCase raw base (actualPair (initial := initial) (realization := realization) q w)) :
    (ownedPort (H := schemaFamily C) (initial := initial) (realization := realization) q w).1 =
      (ownedPort (H := schemaFamily C) (initial := initial) (realization := realization) q w).2 :=
  original_period_gives_same_common_probe_plan (actualCore (C := C))
    (actualOperation (initial := initial) (realization := realization) q)
    (actualPair (initial := initial) (realization := realization) q w) w.record w.domain w.comparison w.request w.authority period

theorem equal_owned_plans_give_equal_actual_NF_readouts
    (w : CurrentQuery (initial := initial) (realization := realization) q)
    (same : (ownedPort (H := schemaFamily C) (initial := initial) (realization := realization) q w).1 =
      (ownedPort (H := schemaFamily C) (initial := initial) (realization := realization) q w).2) :
    leftNormalized (H := schemaFamily C) (initial := initial) (realization := realization) q w =
      rightNormalized (H := schemaFamily C) (initial := initial) (realization := realization) q w := by
  rw [left_normalized_decoder_is_actual_raw_reduced_reply,right_normalized_decoder_is_actual_raw_reduced_reply]
  exact congrArg (fun port => decode (OwnedSchema (H := schemaFamily C)) w.record w.domain port
    (chargeReadClass (prepared p s encoding).reduction port.query (candidate (prepared p s encoding)).val.1.charge)) same

theorem original_period_has_equal_actual_current_NF_readouts
    (w : CurrentQuery (initial := initial) (realization := realization) q)
    (period : OriginalPeriodCase raw base (actualPair (initial := initial) (realization := realization) q w)) :
    leftNormalized (H := schemaFamily C) (initial := initial) (realization := realization) q w =
      rightNormalized (H := schemaFamily C) (initial := initial) (realization := realization) q w :=
  equal_owned_plans_give_equal_actual_NF_readouts (initial := initial) (realization := realization) q w
    (original_period_gives_owned_port_equality (initial := initial) (realization := realization) q w period)

/-- This condition ranges over the COMPLETE ORIGINAL affected variation family,
including non-period-equivalent source inputs. No proof of it is inferred from
agreement only on periodic pairs; no total retirement classifier is supplied. -/
def FullOriginalReducedCoalescence : Prop :=
  ∀ w : CurrentQuery (initial := initial) (realization := realization) q,
    currentLeftReducedKey (initial := initial) (realization := realization) q w =
      currentRightReducedKey (initial := initial) (realization := realization) q w

theorem complete_original_reduced_coalescence_gives_full_native_collapse
    (coalesces : FullOriginalReducedCoalescence (initial := initial) (realization := realization) q) :
    NativeCollapse (H := schemaFamily C) (initial := initial) (realization := realization) q := by
  intro w
  exact equal_owned_plans_give_equal_actual_NF_readouts (initial := initial) (realization := realization) q w
    (actual_reduced_coalescence_gives_owned_port_equality (initial := initial) (realization := realization) q w (coalesces w))

/-- Original source-qualified quotient operation, actual592 receiver and591
anomaly guard on ONE qualified packet. This does not prove original primitive
existence, nontrivial residual character standing, or an actual retirement. -/
theorem same_packet_periodic_receiving_and_existing_guards
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble) :
    (FullCharacterResidualReceiver (H := schemaFamily C) (initial := initial) (realization := realization) q ∧
      ∀ (r : recipe.Query) (d : recipe.Domain r), (recipe.answerEq r d).r
        (AASC.SMCharacterAnomaly.currentEvaluation (initial := initial) (realization := realization) q r d) (recipe.zero r d)) ∧
    ∀ (w : CurrentQuery (initial := initial) (realization := realization) q)
      (_period : OriginalPeriodCase raw base (actualPair (initial := initial) (realization := realization) q w)),
      leftNormalized (H := schemaFamily C) (initial := initial) (realization := realization) q w =
        rightNormalized (H := schemaFamily C) (initial := initial) (realization := realization) q w :=
  ⟨same_point_PSM5_guard_and_full_character_residual_receiving (H := schemaFamily C)
      (initial := initial) (realization := realization) q physicalAdmission,
    original_period_has_equal_actual_current_NF_readouts (initial := initial) (realization := realization) q⟩

end Current
end AASC.SMCharacterPeriod
