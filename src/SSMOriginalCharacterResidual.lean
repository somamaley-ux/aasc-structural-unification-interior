import SSMOriginalCharacterAnomaly

/-! Original SR4 Def15.1/Th20.1 SAME-object character residual receiving.
Actual source-only phase histories and original PSM6 partial query-operation
inputs precede V/q. The installed whole RedCh owns the primitive operation value;
its queries/extractors are COMPUTED by executing that value on its actual source
header/request/authority. Quotient decoders and NF readback are DERIVED.
Original producer/envelope/qualification hypotheses remain explicit. No phase
answer/reduced answer identity, periodic survival, classifier or full Kchar. -/
namespace AASC.SMCharacterResidual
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

section Source
variable {d0 : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d0.particles}
  {p : Programme (AASC.SMCharacterOperation.graphs o) d0.formation}
  {s : OriginalStateFormation (d0 := d0) (AASC.SMCharacterOperation.graphs o)}
  {encoding : OriginalEncoding p s} {J : OriginalSourceRelations p}
  {a : OriginalModuleInputs (source (prepared p s encoding))}
  {sectors : a.SectorLedger} {product : a.ProductStatus sectors} {coupled : a.CoupledLedger sectors}
  (raw : OriginalRawSource p (constructedOutput p s encoding))
  (base : AbelianRefinement (source (prepared p s encoding)).chargeSite)

/-- Exact SOURCE whole original witness and actual partial phase application,
including its original call/domain/history/authority. No current V or q occurs. -/
structure SourcePhase where
  character : SourceCharacter (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base
  phase : RawPhaseApplication (raw.programme character.origin)

abbrev PhasePair := SourcePhase (J := J) (a := a) (sectors := sectors)
  (product := product) (coupled := coupled) raw base ×
  SourcePhase (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base

/-- ORIGINAL raw residual-query/extraction result of one source operation.
Respects is source charge-quotient stability, NOT an NF/native readback square. -/
structure RawPort (Answer : Type) (answerEq : Setoid Answer) where
  query : (prepared p s encoding).reduction.ChargeQuery
  extract : (prepared p s encoding).reduction.ChargeAnswer query → Answer
  respects : ∀ u v, ((prepared p s encoding).reduction.chargeEq query).r u v →
    answerEq.r (extract u) (extract v)

/-- Fixed genuine original PSM6 complete affected source envelope at this SAME
A6 reduction/refinement. Record includes inactive/failed history; Domain is prior
to output evaluation. RequestDomain is the exact partial invocation authority of
its ORIGINAL operation value, not a success/NF equality predicate. All original
comparison/restriction/repair domains are retained in these source objects.
This signature does not certify arbitrary types/functions as a physical producer.
Original interpretation/completeness and ResRef hypotheses remain source inputs. -/
structure SourceSchema
    (r : OriginalRefinementData (prepared p s encoding).reduction (prepared p s encoding).schema)
    (x : ResidualImage (prepared p s encoding).reduction) (hx : r.Retained x) where
  Record : Type
  Domain : Record → Type
  header : (w : Record) → Domain w → PhasePair (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base
  OriginalComparison : PhasePair (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base → Type
  Operation : Type
  Request : (ab : PhasePair (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base) → OriginalComparison ab → Type
  RequestDomain : Operation → (ab : PhasePair (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base) → (c : OriginalComparison ab) → Request ab c → Type
  Answer : (w : Record) → Domain w → Type
  answerEq : (w : Record) → (d : Domain w) → Setoid (Answer w d)
  execute : (operation : Operation) →
    (ab : PhasePair (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base) →
    (w : Record) → (d : Domain w) → (c : OriginalComparison ab) →
    (request : Request ab c) → RequestDomain operation ab c request →
    RawPort (p := p) (s := s) (encoding := encoding) (Answer w d) (answerEq w d) ×
    RawPort (p := p) (s := s) (encoding := encoding) (Answer w d) (answerEq w d)
  Status : Type
  Restriction : (w : Record) → Domain w → Type
  Remaining : Type

variable {raw base}
  {r : OriginalRefinementData (prepared p s encoding).reduction (prepared p s encoding).schema}
  {x : ResidualImage (prepared p s encoding).reduction} {hx : r.Retained x}
  (H : SourceSchema (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base r x hx)

/-- Whole original source producer value. Operation is its ACTUAL primitive
restriction/query operation, retained in the SAME RedCh; not a callback on NF. -/
structure SourceOutput where
  operation : H.Operation
  status : H.Record → H.Status
  restriction : (w : H.Record) → (d : H.Domain w) → H.Restriction w d
  remaining : H.Remaining

/-- Exact full admitted execution fiber; no total invocation availability is
postulated at merely declared domains, and no status filters the source records. -/
structure Active (z : SourceOutput H) where
  record : H.Record
  domain : H.Domain record
  comparison : H.OriginalComparison (H.header record domain)
  request : H.Request (H.header record domain) comparison
  authority : H.RequestDomain z.operation (H.header record domain) comparison request

def originalPair (z : SourceOutput H) (w : Active H z) := H.header w.record w.domain

def sourcePort (z : SourceOutput H) (w : Active H z) :=
  H.execute z.operation (originalPair H z w) w.record w.domain w.comparison w.request w.authority

def decode (w : H.Record) (d : H.Domain w)
    (port : RawPort (p := p) (s := s) (encoding := encoding) (H.Answer w d) (H.answerEq w d)) :
    Quotient ((prepared p s encoding).reduction.chargeEq port.query) → Quotient (H.answerEq w d) :=
  Quotient.lift (fun v => Quotient.mk _ (port.extract v))
    (fun u v h => Quotient.sound (port.respects u v h))

abbrev SourceFamily :=
  (r : OriginalRefinementData (prepared p s encoding).reduction (prepared p s encoding).schema) →
  (x : ResidualImage (prepared p s encoding).reduction) → (hx : r.Retained x) →
    SourceSchema (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base r x hx

variable {ratio : OriginalProgramme (prepared p s encoding)}
  (R : OriginalRedChSignature (prepared p s encoding) ratio)
  (family : SourceFamily (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base))

def characterSignature : OriginalRedChSignature (prepared p s encoding) ratio where
  Probe := R.Probe
  Answer := R.Answer
  answerEq := R.answerEq
  Remaining := fun r x hx => R.Remaining r x hx × SourceOutput (family r x hx)

variable {P : AASC.SMLatticeResidual.RawProgramme (prepared p s encoding)} {L : SchemaFamily P}
  {Z : Type} {other : OtherResidualCarriers (prepared p s encoding) Z}

def installFullV (V0 : OriginalFullV (prepared p s encoding) Z (sourceCarriers (extendedSignature R P L) other))
    (characters : SourceOutput (family (prepared p s encoding).refinement
      (candidate (prepared p s encoding)).val (candidate (prepared p s encoding)).property)) :
    OriginalFullV (prepared p s encoding) Z (sourceCarriers (extendedSignature (characterSignature R family) P L) other) where
  sourceZ := V0.sourceZ
  unbr := V0.unbr
  redRep := V0.redRep
  redCh :=
    { remaining := ((V0.redCh.remaining.1,characters),V0.redCh.remaining.2)
      actualQuery := V0.redCh.actualQuery
      variedQuery := V0.redCh.variedQuery
      actualExtract := V0.redCh.actualExtract
      variedExtract := V0.redCh.variedExtract
      actualRespects := V0.redCh.actualRespects
      variedRespects := V0.redCh.variedRespects }
  resAnom := V0.resAnom

def forgetFullV (V : OriginalFullV (prepared p s encoding) Z
    (sourceCarriers (extendedSignature (characterSignature R family) P L) other)) :
    OriginalFullV (prepared p s encoding) Z (sourceCarriers (extendedSignature R P L) other) where
  sourceZ := V.sourceZ
  unbr := V.unbr
  redRep := V.redRep
  redCh :=
    { remaining := (V.redCh.remaining.1.1,V.redCh.remaining.2)
      actualQuery := V.redCh.actualQuery
      variedQuery := V.redCh.variedQuery
      actualExtract := V.redCh.actualExtract
      variedExtract := V.redCh.variedExtract
      actualRespects := V.redCh.actualRespects
      variedRespects := V.redCh.variedRespects }
  resAnom := V.resAnom

theorem entire_old_ratio_lattice_and_source_payload_is_retained
    (V0 : OriginalFullV (prepared p s encoding) Z (sourceCarriers (extendedSignature R P L) other))
    (characters : SourceOutput (family (prepared p s encoding).refinement
      (candidate (prepared p s encoding)).val (candidate (prepared p s encoding)).property)) :
    forgetFullV R family (installFullV R family V0 characters) = V0 := by
  cases V0 with
  | mk z u rr rc ra => cases rc; rfl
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
  {H : SourceFamily (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base)}
  {L : SchemaFamily P}
  {other : OtherResidualCarriers (prepared p s encoding) (QualifiedSourceZ originalQualification)}
  {V : OriginalFullV (prepared p s encoding) (QualifiedSourceZ originalQualification)
    (sourceCarriers (extendedSignature (characterSignature S H) P L) other)}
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


def ownedOutput := (receivePoint q).parent.val.V.redCh.remaining.1.2

abbrev OwnedSchema := H (prepared p s encoding).refinement
  (candidate (prepared p s encoding)).val (candidate (prepared p s encoding)).property

abbrev Query := Active (OwnedSchema (H := H)) (ownedOutput (initial := initial) (realization := realization) q)

def ownedPair (w : Query (initial := initial) (realization := realization) q) :=
  originalPair (OwnedSchema (H := H)) (ownedOutput (initial := initial) (realization := realization) q) w

def ownedPort (w : Query (initial := initial) (realization := realization) q) :=
  sourcePort (OwnedSchema (H := H)) (ownedOutput (initial := initial) (realization := realization) q) w

def leftRaw (w : Query (initial := initial) (realization := realization) q) :=
  decode (OwnedSchema (H := H)) w.record w.domain (ownedPort (initial := initial) (realization := realization) q w).1
    (chargeReadClass (prepared p s encoding).reduction (ownedPort (initial := initial) (realization := realization) q w).1.query
      (candidate (prepared p s encoding)).val.1.charge)

def rightRaw (w : Query (initial := initial) (realization := realization) q) :=
  decode (OwnedSchema (H := H)) w.record w.domain (ownedPort (initial := initial) (realization := realization) q w).2
    (chargeReadClass (prepared p s encoding).reduction (ownedPort (initial := initial) (realization := realization) q w).2.query
      (candidate (prepared p s encoding)).val.1.charge)

def leftNormalized (w : Query (initial := initial) (realization := realization) q) :=
  decode (OwnedSchema (H := H)) w.record w.domain (ownedPort (initial := initial) (realization := realization) q w).1
    (normalChargeReply (prepared p s encoding) (ownedPort (initial := initial) (realization := realization) q w).1.query
      (nfProjection (receivePoint q).parent.val.V))

def rightNormalized (w : Query (initial := initial) (realization := realization) q) :=
  decode (OwnedSchema (H := H)) w.record w.domain (ownedPort (initial := initial) (realization := realization) q w).2
    (normalChargeReply (prepared p s encoding) (ownedPort (initial := initial) (realization := realization) q w).2.query
      (nfProjection (receivePoint q).parent.val.V))

theorem left_normalized_decoder_is_actual_raw_reduced_reply
    (w : Query (initial := initial) (realization := realization) q) :
    leftNormalized (initial := initial) (realization := realization) q w =
      leftRaw (initial := initial) (realization := realization) q w :=
  congrArg (decode (OwnedSchema (H := H)) w.record w.domain (ownedPort (initial := initial) (realization := realization) q w).1)
    ((prepared p s encoding).refinement.chargeReadback (candidate (prepared p s encoding)).val
      (candidate (prepared p s encoding)).property (ownedPort (initial := initial) (realization := realization) q w).1.query)

theorem right_normalized_decoder_is_actual_raw_reduced_reply
    (w : Query (initial := initial) (realization := realization) q) :
    rightNormalized (initial := initial) (realization := realization) q w =
      rightRaw (initial := initial) (realization := realization) q w :=
  congrArg (decode (OwnedSchema (H := H)) w.record w.domain (ownedPort (initial := initial) (realization := realization) q w).2)
    ((prepared p s encoding).refinement.chargeReadback (candidate (prepared p s encoding)).val
      (candidate (prepared p s encoding)).property (ownedPort (initial := initial) (realization := realization) q w).2.query)

/-- Current Q-input/phase source use of the EXACT whole original header.
This does not identify a hidden source-owned V/alpha history with another one. -/
def phaseUse (z : SourcePhase (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base) : CharacterUse (receivePoint q) :=
  let input := memberUse (initial z.character.origin)
  ⟨⟨input.response,input.retained,input.productRole,input.productWitness⟩,⟨z.character,rfl⟩⟩

def phaseApplication (z : SourcePhase (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base) :
    PhaseApplication (actualDatum (AASC.SMSameSourceCharacterAdmission.characterView q)
      (phaseUse (initial := initial) (realization := realization) q z)).data.programme :=
  receivePhase p (constructedOutput p s encoding) V
    (canonicalInputs p s encoding J a sectors product coupled)
    (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline))
    (raw.programme z.character.origin) (initial z.character.origin) (realization z.character.origin) z.phase

abbrev PhaseLift (z : SourcePhase (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base) :=
  SingleLift (phaseRequest (phaseApplication (initial := initial) (realization := realization) q z))

def NativePerformance (w : Query (initial := initial) (realization := realization) q) :=
  PhaseLift (initial := initial) (realization := realization) q (ownedPair (initial := initial) (realization := realization) q w).1 ×
  PhaseLift (initial := initial) (realization := realization) q (ownedPair (initial := initial) (realization := realization) q w).2

theorem every_actual_original_invocation_has_native_phase_performances
    (w : Query (initial := initial) (realization := realization) q) :
    Nonempty (NativePerformance (initial := initial) (realization := realization) q w) := by
  obtain ⟨l⟩ := every_original_single_request_has_native_lift
    (phaseRequest (phaseApplication (initial := initial) (realization := realization) q (ownedPair (initial := initial) (realization := realization) q w).1))
  obtain ⟨r⟩ := every_original_single_request_has_native_lift
    (phaseRequest (phaseApplication (initial := initial) (realization := realization) q (ownedPair (initial := initial) (realization := realization) q w).2))
  exact ⟨(l,r)⟩

def phaseQuestion (z : SourcePhase (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base)
    (lift : PhaseLift (initial := initial) (realization := realization) q z)
    (role : LedgerRole) (probe : p.AD role) :
    AASC.SMSameSourceCharacterAdmission.Question q :=
  ⟨phaseUse (initial := initial) (realization := realization) q z,
    ⟨phaseApplication (initial := initial) (realization := realization) q z,lift⟩,role,probe⟩

theorem every_phase_question_retains_original_full_source_frame
    (z : SourcePhase (J := J) (a := a) (sectors := sectors)
      (product := product) (coupled := coupled) raw base)
    (lift : PhaseLift (initial := initial) (realization := realization) q z)
    (role : LedgerRole) (probe : p.AD role) :
    (AASC.SMSameSourceCharacterAdmission.reply q
      (phaseQuestion (initial := initial) (realization := realization) q z lift role probe)).2 =
    Quotient.mk (p.answerEq role probe)
      (currentObservedSource (raw := raw) (base := base) (nLat := nLat) (laws := laws)
        (rest := sharedSourceRest (base := base) rest) initial realization q
        (phaseQuestion (initial := initial) (realization := realization) q z lift role probe)) :=
  current_native_reply_is_actual_original_frame (raw := raw) (base := base) (nLat := nLat) (laws := laws)
    (rest := sharedSourceRest (base := base) rest) initial realization q
      (phaseQuestion (initial := initial) (realization := realization) q z lift role probe)

def NativeCollapse : Prop := ∀ w : Query (initial := initial) (realization := realization) q,
  leftNormalized (initial := initial) (realization := realization) q w = rightNormalized (initial := initial) (realization := realization) q w

def RawCollapse : Prop := ∀ w : Query (initial := initial) (realization := realization) q,
  leftRaw (initial := initial) (realization := realization) q w = rightRaw (initial := initial) (realization := realization) q w

theorem complete_original_family_collapse_iff_after_normalization :
    NativeCollapse (initial := initial) (realization := realization) q ↔
      RawCollapse (initial := initial) (realization := realization) q := by
  unfold NativeCollapse RawCollapse
  simp only [left_normalized_decoder_is_actual_raw_reduced_reply,right_normalized_decoder_is_actual_raw_reduced_reply]

theorem every_original_distinguishing_invocation_is_preserved
    (w : Query (initial := initial) (realization := realization) q) :
    leftNormalized (initial := initial) (realization := realization) q w ≠ rightNormalized (initial := initial) (realization := realization) q w ↔
      leftRaw (initial := initial) (realization := realization) q w ≠ rightRaw (initial := initial) (realization := realization) q w := by
  rw [left_normalized_decoder_is_actual_raw_reduced_reply,right_normalized_decoder_is_actual_raw_reduced_reply]

def residualReadout (w : Query (initial := initial) (realization := realization) q) :=
  (w,(receivePoint q).parent.val.V,(receivePoint q).parent.val.Z,
    ownedOutput (initial := initial) (realization := realization) q,
    ownedPair (initial := initial) (realization := realization) q w,
    ownedPort (initial := initial) (realization := realization) q w,
    (ownedOutput (initial := initial) (realization := realization) q).status w.record,
    (ownedOutput (initial := initial) (realization := realization) q).restriction w.record w.domain,
    leftNormalized (initial := initial) (realization := realization) q w,
    rightNormalized (initial := initial) (realization := realization) q w)

theorem active_readout_retains_same_whole_V_Z_source_and_original_header
    (w : Query (initial := initial) (realization := realization) q) :
    (residualReadout (initial := initial) (realization := realization) q w).1 = w ∧
    (residualReadout (initial := initial) (realization := realization) q w).2.1 = V ∧
    (residualReadout (initial := initial) (realization := realization) q w).2.2.1 = V.sourceZ ∧
    (residualReadout (initial := initial) (realization := realization) q w).2.2.2.1 = V.redCh.remaining.1.2 ∧
    (residualReadout (initial := initial) (realization := realization) q w).2.2.2.2.1 =
      (OwnedSchema (H := H)).header w.record w.domain := ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- ALL original records remain in the same source output, including records
with no Domain/request/authority. No classifier or standing repair is inferred. -/
def recordStatus (w : (OwnedSchema (H := H)).Record) :=
  (ownedOutput (initial := initial) (realization := realization) q).status w

theorem inactive_and_failed_records_are_not_removed
    (w : (OwnedSchema (H := H)).Record) :
    recordStatus (initial := initial) (realization := realization) q w = V.redCh.remaining.1.2.status w := rfl

/-- Bounded original same-object receiving conjunction, assembled from the
constructed operations and proved readbacks, never a received certificate. -/
def FullCharacterResidualReceiver : Prop :=
  (∀ w : Query (initial := initial) (realization := realization) q,
    leftNormalized (initial := initial) (realization := realization) q w = leftRaw (initial := initial) (realization := realization) q w ∧
    rightNormalized (initial := initial) (realization := realization) q w = rightRaw (initial := initial) (realization := realization) q w ∧
    Nonempty (NativePerformance (initial := initial) (realization := realization) q w)) ∧
  (NativeCollapse (initial := initial) (realization := realization) q ↔ RawCollapse (initial := initial) (realization := realization) q) ∧
  ∀ w : (OwnedSchema (H := H)).Record,
    recordStatus (initial := initial) (realization := realization) q w = V.redCh.remaining.1.2.status w

theorem same_object_full_original_character_residual_receiver :
    FullCharacterResidualReceiver (initial := initial) (realization := realization) q :=
  ⟨fun w => ⟨left_normalized_decoder_is_actual_raw_reduced_reply (initial := initial) (realization := realization) q w,
    right_normalized_decoder_is_actual_raw_reduced_reply (initial := initial) (realization := realization) q w,
    every_actual_original_invocation_has_native_phase_performances (initial := initial) (realization := realization) q w⟩,
    complete_original_family_collapse_iff_after_normalization (initial := initial) (realization := realization) q,
    inactive_and_failed_records_are_not_removed (initial := initial) (realization := realization) q⟩

/-- Accepted591 and this source receiver hold on the SAME newly qualified
packet. Original source and current qualification remain separate inputs. -/
theorem same_point_PSM5_guard_and_full_character_residual_receiving
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble) :
    FullCharacterResidualReceiver (initial := initial) (realization := realization) q ∧
    ∀ (r : recipe.Query) (d : recipe.Domain r), (recipe.answerEq r d).r
      (AASC.SMCharacterAnomaly.currentEvaluation (initial := initial) (realization := realization) q r d) (recipe.zero r d) :=
  ⟨same_object_full_original_character_residual_receiver (initial := initial) (realization := realization) q,
    AASC.SMCharacterAnomaly.original_A5_PSM5_derives_current_character_guard
      (initial := initial) (realization := realization) q physicalAdmission⟩

end Current
end AASC.SMCharacterResidual
