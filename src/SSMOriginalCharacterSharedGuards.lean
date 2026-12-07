import SSMOriginalCharacterFullProfile

/-! Original SR4 Def15.1 shared character guards on the accepted canonical full-profile source.
All source interpretation and original qualifications remain conditional. No new physical branch is selected. -/
namespace AASC.SMCharacterSharedGuards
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






def originalQ := AASC.SMCharacterFullProfile.underlyingQualification
  (initial := initial) (realization := realization) q

theorem original_view_keeps_same_whole_point :
    (receivePoint (originalQ (initial := initial) (realization := realization) q)).parent.val =
      (receivePoint q).parent.val := rfl

/-- Both outer uses are actual complete character uses of THIS point. Exact
whole-use equalities retain all source, representation, product and realization
data; inner actual/varied ratio applications are not replaced by these uses. -/
structure CharacterRatioFiber where
  original : RatioUse (receivePoint (originalQ (initial := initial) (realization := realization) q))
  left : CharacterUse (receivePoint (originalQ (initial := initial) (realization := realization) q))
  right : CharacterUse (receivePoint (originalQ (initial := initial) (realization := realization) q))
  leftOuter : left.source = original.left
  rightOuter : right.source = original.right

def ratioReadout (t : CharacterRatioFiber (initial := initial) (realization := realization) q) :=
  (t,AASC.SMAuthoritativeRatio.ratioReadout
    (originalQ (initial := initial) (realization := realization) q) t.original,
    (receivePoint q).parent.val.V,(receivePoint q).parent.val.Z)

theorem every_original_character_ratio_incidence_is_consumed
    (u : RatioUse (receivePoint (originalQ (initial := initial) (realization := realization) q)))
    (left right : CharacterUse (receivePoint (originalQ (initial := initial) (realization := realization) q)))
    (hl : left.source = u.left) (hr : right.source = u.right) :
    ∃ t : CharacterRatioFiber (initial := initial) (realization := realization) q,
      t.original = u ∧ t.left = left ∧ t.right = right := ⟨⟨u,left,right,hl,hr⟩,rfl,rfl,rfl⟩

def RatioCompatible : Prop :=
  ∀ t : CharacterRatioFiber (initial := initial) (realization := realization) q,
    (ratioReadout (initial := initial) (realization := realization) q t).1 = t ∧
    authoritativeCoordinateReply (originalQ (initial := initial) (realization := realization) q) t.original =
      Quotient.mk (((modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite).answerEq
        t.original.witnessed.val.role t.original.witnessed.val.query)
        (authoritativeNativeReply (originalQ (initial := initial) (realization := realization) q) t.original) ∧
    ∀ Q : ChargeCoordinate ((modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite),
      AASC.SMRelativePresentation.coordinateReply Q
        (receiveApplication (originalQ (initial := initial) (realization := realization) q) t.original.witnessed.val.actual)
          t.original.witnessed.val.role t.original.witnessed.val.query ≠
      AASC.SMRelativePresentation.coordinateReply Q
        (receiveApplication (originalQ (initial := initial) (realization := realization) q) t.original.witnessed.val.varied)
          t.original.witnessed.val.role t.original.witnessed.val.query

theorem complete_character_ratio_incidence_preserves_detection :
    RatioCompatible (initial := initial) (realization := realization) q := by
  intro t
  exact ⟨rfl,authoritative_ratio_reader_is_computed_native
    (originalQ (initial := initial) (realization := realization) q) t.original,
    fun Q => authoritative_ratio_detection_survives_all_lawful_decoded_presentations
      (originalQ (initial := initial) (realization := realization) q) t.original Q⟩

abbrev SourcePair := PhasePair (J := J) (a := a) (sectors := sectors)
  (product := product) (coupled := coupled) raw base

/-- The authoritative current ratio is the original joint-operation source
image. It is not asserted equal to the separate original base.Ratio. -/
def ActualRat (left right : SourceClass (p := p) (s := s) (encoding := encoding)) :=
  sourceRatio (ownedProgramme nRatio) left right

theorem actual_ratio_is_the_current_authoritative_ratio :
    ActualRat (nRatio := nRatio) = (projectCharge (receivePoint q)).Rat := rfl

/-- Re-index the SAME original joint witness along both original full source
periods. Only its two charge-incidence proofs change; no application, history,
domain, variation, query, or detection witness is selected or recomputed. -/
def transportRatio (ab cd : SourcePair (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base))
    (leftPeriod : OriginalPeriodCase raw base ab) (rightPeriod : OriginalPeriodCase raw base cd)
    (w : ActualRat (nRatio := nRatio) (phaseClass raw base ab.1) (phaseClass raw base cd.1)) :
    ActualRat (nRatio := nRatio) (phaseClass raw base ab.2) (phaseClass raw base cd.2) :=
  ⟨w.val,w.property.1.trans (original_period_case_has_equal_full_source_classes raw base leftPeriod),
    w.property.2.trans (original_period_case_has_equal_full_source_classes raw base rightPeriod)⟩

def restoreRatio (ab cd : SourcePair (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base))
    (leftPeriod : OriginalPeriodCase raw base ab) (rightPeriod : OriginalPeriodCase raw base cd)
    (w : ActualRat (nRatio := nRatio) (phaseClass raw base ab.2) (phaseClass raw base cd.2)) :
    ActualRat (nRatio := nRatio) (phaseClass raw base ab.1) (phaseClass raw base cd.1) :=
  ⟨w.val,w.property.1.trans (original_period_case_has_equal_full_source_classes raw base leftPeriod).symm,
    w.property.2.trans (original_period_case_has_equal_full_source_classes raw base rightPeriod).symm⟩

theorem periodic_ratio_transport_preserves_the_entire_joint_witness
    (ab cd : SourcePair (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base))
    (leftPeriod : OriginalPeriodCase raw base ab) (rightPeriod : OriginalPeriodCase raw base cd)
    (w : ActualRat (nRatio := nRatio) (phaseClass raw base ab.1) (phaseClass raw base cd.1)) :
    (transportRatio ab cd leftPeriod rightPeriod w).val = w.val := rfl

theorem periodic_ratio_transport_round_trip
    (ab cd : SourcePair (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base))
    (leftPeriod : OriginalPeriodCase raw base ab) (rightPeriod : OriginalPeriodCase raw base cd)
    (w : ActualRat (nRatio := nRatio) (phaseClass raw base ab.1) (phaseClass raw base cd.1)) :
    restoreRatio ab cd leftPeriod rightPeriod (transportRatio ab cd leftPeriod rightPeriod w) = w :=
  Subtype.ext rfl

theorem periodic_ratio_restoration_round_trip
    (ab cd : SourcePair (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base))
    (leftPeriod : OriginalPeriodCase raw base ab) (rightPeriod : OriginalPeriodCase raw base cd)
    (w : ActualRat (nRatio := nRatio) (phaseClass raw base ab.2) (phaseClass raw base cd.2)) :
    transportRatio ab cd leftPeriod rightPeriod (restoreRatio ab cd leftPeriod rightPeriod w) = w :=
  Subtype.ext rfl

def periodRatioEquiv (ab cd : SourcePair (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base))
    (leftPeriod : OriginalPeriodCase raw base ab) (rightPeriod : OriginalPeriodCase raw base cd) :
    ActualRat (nRatio := nRatio) (phaseClass raw base ab.1) (phaseClass raw base cd.1) ≃
      ActualRat (nRatio := nRatio) (phaseClass raw base ab.2) (phaseClass raw base cd.2) where
  toFun := transportRatio ab cd leftPeriod rightPeriod
  invFun := restoreRatio ab cd leftPeriod rightPeriod
  left_inv := periodic_ratio_transport_round_trip ab cd leftPeriod rightPeriod
  right_inv := periodic_ratio_restoration_round_trip ab cd leftPeriod rightPeriod

def IntrinsicCharacter : Prop :=
  AASC.SMSameSourceCharacterAdmission.CurrentCharacterReceiver
    (originalQ (initial := initial) (realization := realization) q)

theorem same_source_intrinsic_character_receiver :
    IntrinsicCharacter (initial := initial) (realization := realization) q :=
  AASC.SMSameSourceCharacterAdmission.current_complete_character_receiver_is_constructed
    (originalQ (initial := initial) (realization := realization) q)

def RepresentationAttached : Prop :=
  AASC.SR4Ancestry.Krep
    (expandedQualifications p s encoding P J V a sectors product coupled dSchema
      (withCharacterSourceClause g (CharacterSourcePreserving restriction))) (projectCharge (receivePoint q)) ∧
  AASC.SR4Ancestry.Kprod
    (expandedQualifications p s encoding P J V a sectors product coupled dSchema
      (withCharacterSourceClause g (CharacterSourcePreserving restriction))) (projectCharge (receivePoint q)) ∧
  ∀ u : CharacterUse (receivePoint q),
    Nonempty (OriginalOccurrence p (constructedOutput p s encoding) J a sectors product coupled A.val u.source.response)

theorem actual_character_retains_original_representation_and_product :
    RepresentationAttached (initial := initial) (realization := realization) q :=
  ⟨AASC.SR4Ancestry.original_source_projection_satisfies_Krep (receivePoint q),
    AASC.SR4Ancestry.original_source_projection_satisfies_Kprod (receivePoint q),fun u => u.source.retained⟩

def AnomalyCompatible : Prop :=
  ∀ (r : recipe.Query) (d : recipe.Domain r), (recipe.answerEq r d).r
    (AASC.SMCharacterAnomaly.currentEvaluation (initial := initial) (realization := realization)
      (originalQ (initial := initial) (realization := realization) q) r d) (recipe.zero r d)

theorem original_anomaly_guard_on_same_canonical_source
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble) :
    AnomalyCompatible (initial := initial) (realization := realization) q :=
  AASC.SMCharacterAnomaly.original_A5_PSM5_derives_current_character_guard
    (initial := initial) (realization := realization)
      (originalQ (initial := initial) (realization := realization) q) physicalAdmission

def ResidualCompatible : Prop :=
  FullOriginalProfileReceiver (initial := initial) (realization := realization) q ∧
  ∀ (w : Invocation (initial := initial) (realization := realization) q)
    (_period : OriginalPeriodCase raw base ((sourceCore (C := C)).header w.record w.domain))
    (probe : (prepared p s encoding).reduction.ChargeQuery),
    currentRead (initial := initial) (realization := realization) q w .left probe =
      currentRead (initial := initial) (realization := realization) q w .right probe

theorem original_residual_profile_and_period_guard :
    ResidualCompatible (initial := initial) (realization := realization) q :=
  ⟨original_whole_character_profile_receiver_is_constructed (initial := initial) (realization := realization) q,
    original_period_preserves_complete_current_profile (initial := initial) (realization := realization) q⟩

/-- Exact original conditional character consumer: intrinsic witnessed periodic
presentation/quotient, representation attachment, actual ratio incidence and
period transport, all original character anomaly queries, lawful full residual
charge-profile receiving, and original DefBase persistence. No unconditional
occupancy, branch selection, old-kernel conservativity or old-q transfer. -/
def CharacterSharedGuards : Prop :=
  IntrinsicCharacter (initial := initial) (realization := realization) q ∧
  RepresentationAttached (initial := initial) (realization := realization) q ∧
  RatioCompatible (initial := initial) (realization := realization) q ∧
  (∀ (ab cd : SourcePair (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base))
    (_leftPeriod : OriginalPeriodCase raw base ab) (_rightPeriod : OriginalPeriodCase raw base cd),
    Nonempty (ActualRat (nRatio := nRatio) (phaseClass raw base ab.1) (phaseClass raw base cd.1) ≃
      ActualRat (nRatio := nRatio) (phaseClass raw base ab.2) (phaseClass raw base cd.2))) ∧
  AnomalyCompatible (initial := initial) (realization := realization) q ∧
  ResidualCompatible (initial := initial) (realization := realization) q ∧
  CharacterContinuationGuard (initial := initial) (realization := realization) q

theorem original_character_shared_guards_on_canonical_receiver
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble) :
    CharacterSharedGuards (initial := initial) (realization := realization) q :=
  ⟨same_source_intrinsic_character_receiver (initial := initial) (realization := realization) q,
    actual_character_retains_original_representation_and_product (initial := initial) (realization := realization) q,
    complete_character_ratio_incidence_preserves_detection (initial := initial) (realization := realization) q,
    fun ab cd hl hr => ⟨periodRatioEquiv ab cd hl hr⟩,
    original_anomaly_guard_on_same_canonical_source (initial := initial) (realization := realization) q physicalAdmission,
    original_residual_profile_and_period_guard (initial := initial) (realization := realization) q,
    original_qualified_character_continuation_receiver (initial := initial) (realization := realization) q⟩

end Current
end AASC.SMCharacterSharedGuards
