import SSMOriginalRatioContinuation

/-! Original SR4Def14.1/Th14.2 same-candidate conditional ratio consumer.
No universal ratio-to-anomaly contribution map or output-retention gate. -/
namespace AASC.SMRatioSharedGuards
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

open AASC.SMRatioContinuation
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


/-- Forget only already-exposed original source-law clauses; the entire source
payload is unchanged. Differently qualified point TYPES are not identified. -/
def sourceQualification := AASC.SMCharacterSharedGuards.originalQ
  (initial := initial) (realization := realization)
    (AASC.SMRatioContinuation.characterQualification (initial := initial) (realization := realization) q)

theorem source_view_retains_entire_current_payload :
    (receivePoint (sourceQualification (initial := initial) (realization := realization) q)).parent.val =
      (receivePoint q).parent.val := rfl

theorem current_authoritative_coordinate_is_original_source_coordinate :
    (receivePoint q).parent.val.C.val.Q = base.Q := rfl

theorem current_rat_is_original_joint_source_image :
    (receivePoint q).parent.val.C.val.Ratio = sourceRatio (ownedProgramme nRatio) := rfl

def currentZ := (receivePoint q).parent.val.Z

def originalContributors (r : recipe.Query) (d : recipe.Domain r) :=
  AASC.SMCharacterAnomaly.originalCharacters recipe
    (currentZ (initial := initial) (realization := realization) q).output r d

/-- Read actual current C.Q on the actual ORIGINAL contributing classes. The
same complete licensed source recipe retains all other contributions and data;
a ratio operation is not manufactured as an anomaly contribution. -/
def coordinateUse (r : recipe.Query) (d : recipe.Domain r) (slot : recipe.CharacterSlot r d) :=
  AASC.SMCharacterAnomaly.currentCoordinateUse (initial := initial) (realization := realization)
    (sourceQualification (initial := initial) (realization := realization) q) r d slot

def actualCoordinateVector (r : recipe.Query) (d : recipe.Domain r) :=
  fun slot : recipe.CharacterSlot r d => (receivePoint q).parent.val.C.val.Q.Q
    (responseChargeClass (receivePoint q)
      (coordinateUse (initial := initial) (realization := realization) q r d slot).source.response)

theorem actual_current_vector_is_original_complete_source_vector
    (r : recipe.Query) (d : recipe.Domain r) :
    actualCoordinateVector (initial := initial) (realization := realization) q r d =
      originalCoordinateVector recipe (currentZ (initial := initial) (realization := realization) q).output r d :=
  AASC.SMCharacterAnomaly.actual_current_coordinate_vector_is_original_source_vector
    (initial := initial) (realization := realization)
      (sourceQualification (initial := initial) (realization := realization) q) r d

/-- Execute the SAME source operation payload with the constructed CURRENT
coordinate vector. No native/evaluator/source-Z equality is supplied as a field. -/
def evaluation (r : recipe.Query) (d : recipe.Domain r) :=
  recipe.evaluate r d ((currentZ (initial := initial) (realization := realization) q).output.contributions r d)
    (originalContributors (initial := initial) (realization := realization) q r d)
    ((currentZ (initial := initial) (realization := realization) q).output.operation r d).2
    (actualCoordinateVector (initial := initial) (realization := realization) q r d)

theorem actual_evaluation_is_same_source_Z_read (r : recipe.Query) (d : recipe.Domain r) :
    evaluation (initial := initial) (realization := realization) q r d =
      sourceZRead (currentZ (initial := initial) (realization := realization) q).output r d := by
  exact congrArg (recipe.evaluate r d
    ((currentZ (initial := initial) (realization := realization) q).output.contributions r d)
    (originalContributors (initial := initial) (realization := realization) q r d)
    ((currentZ (initial := initial) (realization := realization) q).output.operation r d).2)
      (actual_current_vector_is_original_complete_source_vector (initial := initial) (realization := realization) q r d)

theorem original_A5_derives_entire_same_candidate_PSM5_guard
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble) (r : recipe.Query) (d : recipe.Domain r) :
    (recipe.answerEq r d).r (evaluation (initial := initial) (realization := realization) q r d) (recipe.zero r d) := by
  rw [actual_evaluation_is_same_source_Z_read]
  exact original_PSM5_output_guard_is_derived
    (currentZ (initial := initial) (realization := realization) q) physicalAdmission r d

def ratioAnomalyReadout (u : RatioUse (receivePoint q)) (r : recipe.Query) (d : recipe.Domain r) :=
  (u,(receivePoint q).parent.val.C,(receivePoint q).parent.val.C.val.Q,
    (receivePoint q).parent.val.Z,(receivePoint q).parent.val.V,r,d,recipe.priorProbe r d,
    (currentZ (initial := initial) (realization := realization) q).output.contributions r d,
    (currentZ (initial := initial) (realization := realization) q).output.operation r d,
    actualCoordinateVector (initial := initial) (realization := realization) q r d,
    evaluation (initial := initial) (realization := realization) q r d)

theorem ratio_anomaly_readout_keeps_whole_candidate_query_domain_and_authority
    (u : RatioUse (receivePoint q)) (r : recipe.Query) (d : recipe.Domain r) :
    (ratioAnomalyReadout (initial := initial) (realization := realization) q u r d).1 = u ∧
    (ratioAnomalyReadout (initial := initial) (realization := realization) q u r d).2.1 = (receivePoint q).parent.val.C ∧
    (ratioAnomalyReadout (initial := initial) (realization := realization) q u r d).2.2.1 = base.Q ∧
    (ratioAnomalyReadout (initial := initial) (realization := realization) q u r d).2.2.2.1 = V.sourceZ ∧
    (ratioAnomalyReadout (initial := initial) (realization := realization) q u r d).2.2.2.2.1 = V ∧
    (ratioAnomalyReadout (initial := initial) (realization := realization) q u r d).2.2.2.2.2.1 = r ∧
    (ratioAnomalyReadout (initial := initial) (realization := realization) q u r d).2.2.2.2.2.2.1 = d ∧
    (ratioAnomalyReadout (initial := initial) (realization := realization) q u r d).2.2.2.2.2.2.2.1 = recipe.priorProbe r d :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def PSM5Compatible : Prop :=
  (receivePoint q).parent.val.C.val.Q = base.Q ∧
  originalQualification (currentZ (initial := initial) (realization := realization) q).output ∧
  ∀ (r : recipe.Query) (d : recipe.Domain r),
    actualCoordinateVector (initial := initial) (realization := realization) q r d =
      originalCoordinateVector recipe (currentZ (initial := initial) (realization := realization) q).output r d ∧
    evaluation (initial := initial) (realization := realization) q r d =
      sourceZRead (currentZ (initial := initial) (realization := realization) q).output r d ∧
    (recipe.answerEq r d).r (evaluation (initial := initial) (realization := realization) q r d) (recipe.zero r d)

theorem original_same_candidate_PSM5_coordinate_and_evaluation_guard
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble) :
    PSM5Compatible (initial := initial) (realization := realization) q :=
  ⟨current_authoritative_coordinate_is_original_source_coordinate (initial := initial) (realization := realization) q,
    (currentZ (initial := initial) (realization := realization) q).original,
    fun r d => ⟨actual_current_vector_is_original_complete_source_vector (initial := initial) (realization := realization) q r d,
      actual_evaluation_is_same_source_Z_read (initial := initial) (realization := realization) q r d,
      original_A5_derives_entire_same_candidate_PSM5_guard (initial := initial) (realization := realization) q physicalAdmission r d⟩⟩

def WitnessStanding : Prop :=
  (modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeQualified (receivePoint q).parent.val.C.val ∧
  ∀ u : RatioUse (receivePoint q),
    Nonempty (AASC.SMRelativePresentation.Ratio (AASC.SMAuthoritativeRatio.nativeSource q)
      (responseChargeClass (receivePoint q) u.left.response) (responseChargeClass (receivePoint q) u.right.response)) ∧
    ¬ (p.answerEq u.witnessed.val.role u.witnessed.val.query).r
      (AASC.SMRelativePresentation.nativeReply (AASC.SMAuthoritativeRatio.receiveApplication q u.witnessed.val.actual) u.witnessed.val.role u.witnessed.val.query)
      (AASC.SMRelativePresentation.nativeReply (AASC.SMAuthoritativeRatio.receiveApplication q u.witnessed.val.varied) u.witnessed.val.role u.witnessed.val.query)

theorem original_qualified_ratio_witness_has_actual_native_standing :
    WitnessStanding (initial := initial) (realization := realization) q :=
  ⟨q.psm4,fun u => ⟨every_authoritative_ratio_use_is_received q u,
    authoritative_ratio_native_detection_is_derived q u⟩⟩

def RepresentationAttached : Prop :=
  AASC.SR4Ancestry.Krep
    (expandedQualifications p s encoding P J V a sectors product coupled dSchema
      (withCharacterSourceClause (withCharacterSourceClause g (CharacterSourcePreserving restriction))
        (RatioSourcePreserving ratioRestriction))) (projectCharge (receivePoint q)) ∧
  AASC.SR4Ancestry.Kprod
    (expandedQualifications p s encoding P J V a sectors product coupled dSchema
      (withCharacterSourceClause (withCharacterSourceClause g (CharacterSourcePreserving restriction))
        (RatioSourcePreserving ratioRestriction))) (projectCharge (receivePoint q)) ∧
  ∀ u : RatioUse (receivePoint q),
    Nonempty (OriginalOccurrence p (constructedOutput p s encoding) J a sectors product coupled A.val u.left.response) ∧
    Nonempty (OriginalOccurrence p (constructedOutput p s encoding) J a sectors product coupled A.val u.right.response) ∧
    Nonempty (OriginalOccurrence p (constructedOutput p s encoding) J a sectors product coupled A.val
      (sourceInputUse u.witnessed.val.actual.original.left).response) ∧
    Nonempty (OriginalOccurrence p (constructedOutput p s encoding) J a sectors product coupled A.val
      (sourceInputUse u.witnessed.val.actual.original.right).response) ∧
    Nonempty (OriginalOccurrence p (constructedOutput p s encoding) J a sectors product coupled A.val
      (sourceInputUse u.witnessed.val.varied.original.left).response) ∧
    Nonempty (OriginalOccurrence p (constructedOutput p s encoding) J a sectors product coupled A.val
      (sourceInputUse u.witnessed.val.varied.original.right).response)

theorem original_ratio_outer_and_inner_inputs_keep_actual_ancestry :
    RepresentationAttached (initial := initial) (realization := realization) q :=
  ⟨AASC.SR4Ancestry.original_source_projection_satisfies_Krep (receivePoint q),
    AASC.SR4Ancestry.original_source_projection_satisfies_Kprod (receivePoint q),
    fun u => ⟨u.left.retained,u.right.retained,u.witnessed.val.actual.original.left.retained,
      u.witnessed.val.actual.original.right.retained,u.witnessed.val.varied.original.left.retained,
      u.witnessed.val.varied.original.right.retained⟩⟩

def decodedComparison (Q : ChargeCoordinate (modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite)
    (u : RatioUse (receivePoint q)) :=
  (AASC.SMRelativePresentation.coordinateReply Q (AASC.SMAuthoritativeRatio.receiveApplication q u.witnessed.val.actual) u.witnessed.val.role u.witnessed.val.query,
    AASC.SMRelativePresentation.coordinateReply Q (AASC.SMAuthoritativeRatio.receiveApplication q u.witnessed.val.varied) u.witnessed.val.role u.witnessed.val.query)

theorem all_original_decoded_coordinate_views_preserve_complete_ratio_comparison
    (Q Q' : ChargeCoordinate (modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite)
    (u : RatioUse (receivePoint q)) :
    decodedComparison (initial := initial) (realization := realization) q Q u =
      decodedComparison (initial := initial) (realization := realization) q Q' u := by
  unfold decodedComparison
  simp only [AASC.SMRelativePresentation.coordinate_joint_reply_matches_computed_native]

abbrev Codes := AASC.SMPassiveRatio.CarrierCodes
  (core V (canonicalInputs p s encoding J a sectors product coupled)
    (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)))

def RedescriptionInvariant : Prop :=
  (∀ (Q Q' : ChargeCoordinate (modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite)
    (u : RatioUse (receivePoint q)),
    decodedComparison (initial := initial) (realization := realization) q Q u =
      decodedComparison (initial := initial) (realization := realization) q Q' u ∧
    AASC.SMRelativePresentation.coordinateReply Q (AASC.SMAuthoritativeRatio.receiveApplication q u.witnessed.val.actual) u.witnessed.val.role u.witnessed.val.query ≠
      AASC.SMRelativePresentation.coordinateReply Q (AASC.SMAuthoritativeRatio.receiveApplication q u.witnessed.val.varied) u.witnessed.val.role u.witnessed.val.query) ∧
  ∀ T : Codes (V := V) (A := A) (baseline := baseline),
    (∀ u : RatioUse (receivePoint q), AASC.SMRatioResidualGuard.decodeUse q
      (AASC.SMRatioResidualGuard.encodeUse (T := T) q u) = u) ∧
    (∀ u : AASC.SMRatioResidualGuard.ViewRatioUse T q,
      AASC.SMRatioResidualGuard.encodeUse q (AASC.SMRatioResidualGuard.decodeUse q u) = u ∧
      (AASC.SMRatioResidualGuard.decodeUse q u).left = u.left ∧
      (AASC.SMRatioResidualGuard.decodeUse q u).right = u.right ∧
      (AASC.SMRatioResidualGuard.decodeUse q u).witnessed.val = AASC.SMRatioResidualGuard.decodeWitness u.witnessed.val) ∧
    ∀ w : AASC.SMRatioResidualGuard.ViewWitness T (ownedProgramme nRatio),
      ¬ (p.answerEq w.role w.query).r
        (AASC.SMPassiveRatio.viewReply w.actual w.role w.query) (AASC.SMPassiveRatio.viewReply w.varied w.role w.query)

theorem original_whole_ratio_redescription_is_invariant :
    RedescriptionInvariant (initial := initial) (realization := realization) q := by
  refine ⟨?_,?_⟩
  · intro Q Q' u
    exact ⟨all_original_decoded_coordinate_views_preserve_complete_ratio_comparison (initial := initial) (realization := realization) q Q Q' u,
      authoritative_ratio_detection_survives_all_lawful_decoded_presentations q u Q⟩
  · intro T
    refine ⟨AASC.SMRatioResidualGuard.decode_encode_entire_ratio_use q,?_,?_⟩
    · intro u
      exact ⟨AASC.SMRatioResidualGuard.encode_decode_entire_ratio_use q u,
        (AASC.SMRatioResidualGuard.decoded_use_preserves_outer_uses q u).1,
        (AASC.SMRatioResidualGuard.decoded_use_preserves_outer_uses q u).2,
        AASC.SMRatioResidualGuard.decoded_use_consumes_actual_coded_witness q u⟩
    · exact AASC.SMRatioResidualGuard.coded_programme_retains_source_detection q

def ResidualCompatible : Prop :=
  AASC.SMSameSourceRatioResidual.FullRatioResidual q ∧
  ∀ (T : Codes (V := V) (A := A) (baseline := baseline)) (u : RatioUse (receivePoint q)),
    HEq (AASC.SMRatioResidualGuard.passiveProfile q (AASC.SMRatioResidualGuard.encodeUse (T := T) q u))
      (fun t : ResidualProbe (n := nRatio) q u => (nativeActual q u t,nativeVaried q u t))

theorem full_original_ratio_residual_family_and_status_are_preserved :
    ResidualCompatible (initial := initial) (realization := realization) q :=
  ⟨AASC.SMSameSourceRatioResidual.all_current_ratio_residual_queries_are_bound_to_owned_source q,
    fun _T u => AASC.SMRatioResidualGuard.passive_profile_is_entire_original_profile q u⟩

/-- Original conditional Def14.1 point-consumer, on ONE source-qualified
candidate. All original input, probe/domain, PSM4, PSM3 and source-law hypotheses
remain explicit. This is not general Mraw descent or full SR4 admission. -/
def Krat : Prop :=
  WitnessStanding (initial := initial) (realization := realization) q ∧
  RepresentationAttached (initial := initial) (realization := realization) q ∧
  RedescriptionInvariant (initial := initial) (realization := realization) q ∧
  PSM5Compatible (initial := initial) (realization := realization) q ∧
  ResidualCompatible (initial := initial) (realization := realization) q ∧
  AASC.SMRatioContinuation.RatioContinuationGuard (initial := initial) (realization := realization) q

theorem original_same_candidate_ratio_shared_guards
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble) :
    Krat (initial := initial) (realization := realization) q :=
  ⟨original_qualified_ratio_witness_has_actual_native_standing (initial := initial) (realization := realization) q,
    original_ratio_outer_and_inner_inputs_keep_actual_ancestry (initial := initial) (realization := realization) q,
    original_whole_ratio_redescription_is_invariant (initial := initial) (realization := realization) q,
    original_same_candidate_PSM5_coordinate_and_evaluation_guard (initial := initial) (realization := realization) q physicalAdmission,
    full_original_ratio_residual_family_and_status_are_preserved (initial := initial) (realization := realization) q,
    AASC.SMRatioContinuation.original_qualified_ratio_continuation_receiver (initial := initial) (realization := realization) q⟩

theorem original_ratio_and_retained_character_guards_on_same_source
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble) :
    Krat (initial := initial) (realization := realization) q ∧
    AASC.SMCharacterSharedGuards.CharacterSharedGuards (initial := initial) (realization := realization)
      (AASC.SMRatioContinuation.characterQualification (initial := initial) (realization := realization) q) :=
  ⟨original_same_candidate_ratio_shared_guards (initial := initial) (realization := realization) q physicalAdmission,
    (AASC.SMRatioContinuation.same_source_ratio_continuation_and_closed_character_guards
      (initial := initial) (realization := realization) q physicalAdmission).2⟩

end Current
end AASC.SMRatioSharedGuards
