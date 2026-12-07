import SSMOriginalCharacterPeriod
import SSMOriginalCharacterContinuation

/-! Source-faithful whole-RedCh successor. The actual original partial C.reduce,
its complete original source family and same-Res/br interpretation remain original
conditional inputs. Compute BOTH reduced charge profiles over ALL original
charge probes; store this computed source table BEFORE new V/q qualification.
The old arbitrary kernel is retained as a bounded view, never made conservative.
The profile quotient below identifies charge responses only, not whole histories,
failed standing, or the other source/role ledgers. No old q is upgraded. -/
namespace AASC.SMCharacterFullProfile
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

inductive ProfileSide where
  | left | right

def ReducedPair (d : OriginalPreparation y) :=
  AASC.SMA6.ChargeClass d.reduction × AASC.SMA6.ChargeClass d.reduction

def pairKey (d : OriginalPreparation y) (a : ReducedPair d) : ProfileSide → AASC.SMA6.ChargeClass d.reduction
  | .left => a.1
  | .right => a.2

def pairRead (d : OriginalPreparation y) (a : ReducedPair d) (side : ProfileSide) (probe : d.reduction.ChargeQuery) :=
  chargeReadClass d.reduction probe (pairKey d a side)

def pairProfileSetoid (d : OriginalPreparation y) : Setoid (ReducedPair d) where
  r a b := ∀ side probe, pairRead d a side probe = pairRead d b side probe
  iseqv := ⟨fun _ _ _ => rfl,fun h side probe => (h side probe).symm,
    fun h k side probe => (h side probe).trans (k side probe)⟩

theorem pair_profile_is_exact (d : OriginalPreparation y) (a b : ReducedPair d) :
    (pairProfileSetoid d).r a b ↔ a = b := by
  constructor
  · intro h
    exact Prod.ext
      (charge_class_separated_by_original_replies d.reduction a.1 b.1 (h .left))
      (charge_class_separated_by_original_replies d.reduction a.2 b.2 (h .right))
  · intro h
    subst b
    exact (pairProfileSetoid d).refl a

abbrev PairNormalForm (d : OriginalPreparation y) := Quotient (pairProfileSetoid d)

def normalizePair (d : OriginalPreparation y) (a : ReducedPair d) : PairNormalForm d := Quotient.mk _ a

theorem pair_normal_form_exact (d : OriginalPreparation y) (a b : ReducedPair d) :
    normalizePair d a = normalizePair d b ↔ a = b := by
  constructor
  · intro h
    exact (pair_profile_is_exact d a b).mp (Quotient.exact h)
  · intro h
    exact congrArg (normalizePair d) h

def normalRead (d : OriginalPreparation y) (a : PairNormalForm d) (side : ProfileSide) (probe : d.reduction.ChargeQuery) :=
  Quotient.lift (s := pairProfileSetoid d) (fun b => pairRead d b side probe) (fun _ _ h => h side probe) a

theorem normal_reader_has_original_full_profile (d : OriginalPreparation y) (a : ReducedPair d)
    (side : ProfileSide) (probe : d.reduction.ChargeQuery) :
    normalRead d (normalizePair d a) side probe = pairRead d a side probe := rfl

section Source
variable {d0 : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d0.particles}
  {p : Programme (AASC.SMCharacterOperation.graphs o) d0.formation}
  {s : OriginalStateFormation (d0 := d0) (AASC.SMCharacterOperation.graphs o)}
  {encoding : OriginalEncoding p s} {J : OriginalSourceRelations p}
  {a : OriginalModuleInputs (source (prepared p s encoding))}
  {sectors : a.SectorLedger} {product : a.ProductStatus sectors} {coupled : a.CoupledLedger sectors}
  (raw : OriginalRawSource p (constructedOutput p s encoding))
  (base : AbelianRefinement (source (prepared p s encoding)).chargeSite)


variable {raw base}
  {r : OriginalRefinementData (prepared p s encoding).reduction (prepared p s encoding).schema}
  {x : ResidualImage (prepared p s encoding).reduction} {hx : r.Retained x}
  (C : OriginalCore (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) raw base r x hx)

/-- Every original call/domain/comparison/request/authority remains an index.
No period-only family, successful-only subset, or chosen probe is substituted. -/
def CanonicalTable := (op : C.Operation) → (w : C.Record) → (d : C.Domain w) →
  (c : C.OriginalComparison (C.header w d)) → (req : C.Request (C.header w d) c) →
  C.RequestDomain op (C.header w d) c req → PairNormalForm (prepared p s encoding)

def sourcePair (op : C.Operation) (w : C.Record) (d : C.Domain w)
    (c : C.OriginalComparison (C.header w d)) (req : C.Request (C.header w d) c)
    (auth : C.RequestDomain op (C.header w d) c req) : ReducedPair (prepared p s encoding) :=
  (leftReducedKey C op (C.header w d) w d c req auth,
    rightReducedKey C op (C.header w d) w d c req auth)

def canonicalTable : CanonicalTable C := fun op w d c req auth =>
  normalizePair (prepared p s encoding) (sourcePair C op w d c req auth)

/-- Extend only source Remaining with the COMPUTED graph of the full profile.
No source/native answer-iff, decoder equality or finished standing guard is a field. -/
def completeCore : OriginalCore (J := J) (a := a) (sectors := sectors) (product := product)
    (coupled := coupled) raw base r x hx :=
  {C with Remaining := C.Remaining × {table : CanonicalTable C // table = canonicalTable C}}

def completeOutput (z : SourceOutput (toSchema C)) : SourceOutput (toSchema (completeCore C)) where
  operation := z.operation
  status := z.status
  restriction := z.restriction
  remaining := (z.remaining,⟨canonicalTable C,rfl⟩)

def forgetOutput (z : SourceOutput (toSchema (completeCore C))) : SourceOutput (toSchema C) where
  operation := z.operation
  status := z.status
  restriction := z.restriction
  remaining := z.remaining.1

theorem completed_source_preserves_entire_old_output (z : SourceOutput (toSchema C)) :
    forgetOutput C (completeOutput C z) = z := by cases z; rfl

theorem completed_source_keeps_original_ports (op : C.Operation) (w : C.Record) (d : C.Domain w)
    (c : C.OriginalComparison (C.header w d)) (req : C.Request (C.header w d) c)
    (auth : C.RequestDomain op (C.header w d) c req) :
    (toSchema (completeCore C)).execute op (C.header w d) w d c req auth =
      (toSchema C).execute op (C.header w d) w d c req auth := rfl

def completeFamily (family : CoreFamily (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) (raw := raw) (base := base)) :
    CoreFamily (J := J) (a := a) (sectors := sectors) (product := product)
      (coupled := coupled) (raw := raw) (base := base) :=
  fun r x hx => completeCore (family r x hx)

variable {ratio : OriginalProgramme (prepared p s encoding)}
  (S : OriginalRedChSignature (prepared p s encoding) ratio)
  (family : CoreFamily (J := J) (a := a) (sectors := sectors) (product := product)
    (coupled := coupled) (raw := raw) (base := base))
  {P : AASC.SMLatticeResidual.RawProgramme (prepared p s encoding)} {L : SchemaFamily P}
  {Z : Type} {other : OtherResidualCarriers (prepared p s encoding) Z}

def completeFullV (V0 : OriginalFullV (prepared p s encoding) Z
    (sourceCarriers (extendedSignature (characterSignature S (schemaFamily family)) P L) other)) :
    OriginalFullV (prepared p s encoding) Z
      (sourceCarriers (extendedSignature (characterSignature S (schemaFamily (completeFamily family))) P L) other) where
  sourceZ := V0.sourceZ
  unbr := V0.unbr
  redRep := V0.redRep
  redCh :=
    { remaining := ((V0.redCh.remaining.1.1,completeOutput (family _ _ _) V0.redCh.remaining.1.2),V0.redCh.remaining.2)
      actualQuery := V0.redCh.actualQuery
      variedQuery := V0.redCh.variedQuery
      actualExtract := V0.redCh.actualExtract
      variedExtract := V0.redCh.variedExtract
      actualRespects := V0.redCh.actualRespects
      variedRespects := V0.redCh.variedRespects }
  resAnom := V0.resAnom

def forgetFullV (V : OriginalFullV (prepared p s encoding) Z
    (sourceCarriers (extendedSignature (characterSignature S (schemaFamily (completeFamily family))) P L) other)) :
    OriginalFullV (prepared p s encoding) Z
      (sourceCarriers (extendedSignature (characterSignature S (schemaFamily family)) P L) other) where
  sourceZ := V.sourceZ
  unbr := V.unbr
  redRep := V.redRep
  redCh :=
    { remaining := ((V.redCh.remaining.1.1,forgetOutput (family _ _ _) V.redCh.remaining.1.2),V.redCh.remaining.2)
      actualQuery := V.redCh.actualQuery
      variedQuery := V.redCh.variedQuery
      actualExtract := V.redCh.actualExtract
      variedExtract := V.redCh.variedExtract
      actualRespects := V.redCh.actualRespects
      variedRespects := V.redCh.variedRespects }
  resAnom := V.resAnom

theorem complete_whole_source_preserves_entire_old_V
    (V0 : OriginalFullV (prepared p s encoding) Z
      (sourceCarriers (extendedSignature (characterSignature S (schemaFamily family)) P L) other)) :
    forgetFullV S family (completeFullV S family V0) = V0 := by
  cases V0 with
  | mk z u rr rc ra => cases rc; rfl

theorem forgetful_source_keeps_old_NF
    (V : OriginalFullV (prepared p s encoding) Z
      (sourceCarriers (extendedSignature (characterSignature S (schemaFamily (completeFamily family))) P L) other)) :
    nfProjection (forgetFullV S family V) = nfProjection V := rfl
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


variable (q : OriginalSourceQualification
  (expandedQualifications p s encoding P J V a sectors product coupled dSchema (withCharacterSourceClause g (CharacterSourcePreserving restriction)))
  (currentRest (raw := raw) (base := base) (nLat := nLat) (laws := laws)
    (rest := sharedSourceRest (base := base) rest) initial realization) (ownedProgramme nRatio))





/-- Forget only596's exposed source character continuation clause to use the
unchanged original593 call indexing. Whole current V/Z/candidate remains SAME. -/
def underlyingQualification :=
  AASC.SMCharacterContinuation.forgetCharacterSourceQualification
    (initial := initial) (realization := realization) q

abbrev Invocation := AASC.SMCharacterPeriod.CurrentQuery (C := completeFamily C)
  (initial := initial) (realization := realization)
    (underlyingQualification (initial := initial) (realization := realization) q)

def sourceCore := C (prepared p s encoding).refinement
  (candidate (prepared p s encoding)).val (candidate (prepared p s encoding)).property

def currentOperation := AASC.SMCharacterPeriod.actualOperation (C := completeFamily C)
  (initial := initial) (realization := realization)
    (underlyingQualification (initial := initial) (realization := realization) q)

def storedTable := (receivePoint q).parent.val.V.redCh.remaining.1.2.remaining.2.val

def storedRow (w : Invocation (initial := initial) (realization := realization) q) :=
  storedTable (initial := initial) (realization := realization) q
    (currentOperation (initial := initial) (realization := realization) q)
      w.record w.domain w.comparison w.request w.authority

def originalPair (w : Invocation (initial := initial) (realization := realization) q) :=
  sourcePair (sourceCore (C := C))
    (currentOperation (initial := initial) (realization := realization) q)
      w.record w.domain w.comparison w.request w.authority

theorem stored_row_is_actual_source_normalization
    (w : Invocation (initial := initial) (realization := realization) q) :
    storedRow (initial := initial) (realization := realization) q w =
      normalizePair (prepared p s encoding) (originalPair (initial := initial) (realization := realization) q w) := by
  unfold storedRow storedTable
  rw [(receivePoint q).parent.val.V.redCh.remaining.1.2.remaining.2.property]
  rfl

/-- Actual successor reader consumes the installed full source table. It is not
an assertion that the old arbitrary fixed-charge decoder was conservative. -/
def currentRead (w : Invocation (initial := initial) (realization := realization) q)
    (side : ProfileSide) (probe : (prepared p s encoding).reduction.ChargeQuery) :=
  normalRead (prepared p s encoding)
    (storedRow (initial := initial) (realization := realization) q w) side probe

def originalRead (w : Invocation (initial := initial) (realization := realization) q)
    (side : ProfileSide) (probe : (prepared p s encoding).reduction.ChargeQuery) :=
  pairRead (prepared p s encoding)
    (originalPair (initial := initial) (realization := realization) q w) side probe

theorem current_reader_matches_complete_original_profile
    (w : Invocation (initial := initial) (realization := realization) q)
    (side : ProfileSide) (probe : (prepared p s encoding).reduction.ChargeQuery) :
    currentRead (initial := initial) (realization := realization) q w side probe =
      originalRead (initial := initial) (realization := realization) q w side probe := by
  unfold currentRead
  rw [stored_row_is_actual_source_normalization]
  rfl

theorem actual_source_distinguishing_probe_is_preserved
    (w : Invocation (initial := initial) (realization := realization) q)
    (probe : (prepared p s encoding).reduction.ChargeQuery)
    (distinguished : originalRead (initial := initial) (realization := realization) q w .left probe ≠
      originalRead (initial := initial) (realization := realization) q w .right probe) :
    currentRead (initial := initial) (realization := realization) q w .left probe ≠
      currentRead (initial := initial) (realization := realization) q w .right probe := by
  simpa only [current_reader_matches_complete_original_profile] using distinguished

theorem complete_profile_agreement_iff_actual_reduced_key_equality
    (w : Invocation (initial := initial) (realization := realization) q) :
    (∀ probe, currentRead (initial := initial) (realization := realization) q w .left probe =
      currentRead (initial := initial) (realization := realization) q w .right probe) ↔
    (originalPair (initial := initial) (realization := realization) q w).1 =
      (originalPair (initial := initial) (realization := realization) q w).2 := by
  simp only [current_reader_matches_complete_original_profile]
  constructor
  · intro h
    exact charge_class_separated_by_original_replies (prepared p s encoding).reduction _ _ h
  · intro h probe
    exact congrArg (chargeReadClass (prepared p s encoding).reduction probe) h

theorem stored_quotient_is_exact_for_all_original_charge_profiles
    (u v : Invocation (initial := initial) (realization := realization) q) :
    storedRow (initial := initial) (realization := realization) q u =
      storedRow (initial := initial) (realization := realization) q v ↔
    ∀ side probe, currentRead (initial := initial) (realization := realization) q u side probe =
      currentRead (initial := initial) (realization := realization) q v side probe := by
  constructor
  · intro h side probe
    exact congrArg (fun row => normalRead (prepared p s encoding) row side probe) h
  · intro h
    rw [stored_row_is_actual_source_normalization,stored_row_is_actual_source_normalization]
    apply (pair_normal_form_exact (prepared p s encoding) _ _).mpr
    apply (pair_profile_is_exact (prepared p s encoding) _ _).mp
    intro side probe
    simpa only [current_reader_matches_complete_original_profile] using h side probe

/-- Full original invocation/domain/authority remains in every question. All
original charge probes are present, independently of their observed answers. -/
structure Question where
  invocation : Invocation (initial := initial) (realization := realization) q
  side : ProfileSide
  probe : (prepared p s encoding).reduction.ChargeQuery

def reply (t : Question (initial := initial) (realization := realization) q) :=
  currentRead (initial := initial) (realization := realization) q t.invocation t.side t.probe

theorem every_original_invocation_and_probe_has_actual_question
    (w : Invocation (initial := initial) (realization := realization) q)
    (side : ProfileSide) (probe : (prepared p s encoding).reduction.ChargeQuery) :
    reply (initial := initial) (realization := realization) q (⟨w,side,probe⟩ : Question (initial := initial) (realization := realization) q) =
      originalRead (initial := initial) (realization := realization) q w side probe :=
  current_reader_matches_complete_original_profile (initial := initial) (realization := realization) q w side probe

theorem original_period_preserves_complete_current_profile
    (w : Invocation (initial := initial) (realization := realization) q)
    (period : OriginalPeriodCase raw base ((sourceCore (C := C)).header w.record w.domain))
    (probe : (prepared p s encoding).reduction.ChargeQuery) :
    currentRead (initial := initial) (realization := realization) q w .left probe =
      currentRead (initial := initial) (realization := realization) q w .right probe := by
  have same := original_period_gives_actual_reduced_key_equality (sourceCore (C := C))
    (currentOperation (initial := initial) (realization := realization) q)
    ((sourceCore (C := C)).header w.record w.domain) w.record w.domain w.comparison w.request w.authority period
  rw [current_reader_matches_complete_original_profile,current_reader_matches_complete_original_profile]
  exact congrArg (chargeReadClass (prepared p s encoding).reduction probe) same

/-- Whole question, source V/Z, original operation/context and status remain
outside the charge-only quotient; no history/standing-class equality is inferred. -/
def readout (t : Question (initial := initial) (realization := realization) q) :=
  let w := t.invocation
  (t,(receivePoint q).parent.val.V,(receivePoint q).parent.val.Z,
    currentOperation (initial := initial) (realization := realization) q,
    fullContext (sourceCore (C := C))
      (currentOperation (initial := initial) (realization := realization) q)
      ((sourceCore (C := C)).header w.record w.domain) w.record w.domain w.comparison w.request w.authority,
    (receivePoint q).parent.val.V.redCh.remaining.1.2.status w.record,
    reply (initial := initial) (realization := realization) q t)

theorem actual_readout_retains_question_whole_source_operation_and_status
    (t : Question (initial := initial) (realization := realization) q) :
    (readout (initial := initial) (realization := realization) q t).1 = t ∧
    (readout (initial := initial) (realization := realization) q t).2.1 = V ∧
    (readout (initial := initial) (realization := realization) q t).2.2.1 = V.sourceZ ∧
    (readout (initial := initial) (realization := realization) q t).2.2.2.1 =
      currentOperation (initial := initial) (realization := realization) q ∧
    (readout (initial := initial) (realization := realization) q t).2.2.2.2.2.1 =
      V.redCh.remaining.1.2.status t.invocation.record := ⟨rfl,rfl,rfl,rfl,rfl⟩

def FullOriginalProfileReceiver : Prop :=
  (∀ w side probe, currentRead (initial := initial) (realization := realization) q w side probe =
    originalRead (initial := initial) (realization := realization) q w side probe) ∧
  ∀ w, (∀ probe, currentRead (initial := initial) (realization := realization) q w .left probe =
    currentRead (initial := initial) (realization := realization) q w .right probe) ↔
    (originalPair (initial := initial) (realization := realization) q w).1 =
      (originalPair (initial := initial) (realization := realization) q w).2

theorem original_whole_character_profile_receiver_is_constructed :
    FullOriginalProfileReceiver (initial := initial) (realization := realization) q :=
  ⟨current_reader_matches_complete_original_profile (initial := initial) (realization := realization) q,
    complete_profile_agreement_iff_actual_reduced_key_equality (initial := initial) (realization := realization) q⟩

theorem same_source_full_profile_and_original_continuation :
    FullOriginalProfileReceiver (initial := initial) (realization := realization) q ∧
    AASC.SMCharacterContinuation.CharacterContinuationGuard (initial := initial) (realization := realization) q :=
  ⟨original_whole_character_profile_receiver_is_constructed (initial := initial) (realization := realization) q,
    AASC.SMCharacterContinuation.original_qualified_character_continuation_receiver
      (initial := initial) (realization := realization) q⟩

end Current
end AASC.SMCharacterFullProfile
