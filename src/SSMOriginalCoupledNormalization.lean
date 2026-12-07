import SSMOriginalSourceParameter

/-! Original conditional coupled normalization/parameter POINT consumer.
The source-defined description family is installed BEFORE original qualification.
It consists of actual SAME-test A5 source-frame changes and invertible units.
The full original witness/use/request/domain payload is retained, and the whole
receiver is computed from source-quotient and unit inverses. No finished matching
equation, transferred old qualification, or physical-coupling/RG invariance is input.
This is not general Mraw descent, arbitrary old-point normalization, or full SR4. -/
namespace AASC.SMCoupledNormalization
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMChargeNormalization AASC.SMAuthoritativeRatio AASC.SMA4Origin
  AASC.SMA4Retention AASC.SMAbelianAction AASC.SMSourceChargeInput
  AASC.SMResidualRatio AASC.SMLatticeSource AASC.SMLatticeResidual
  AASC.SMLatticeComparison AASC.SMLatticeContinuation AASC.SMOriginalKlat
  AASC.SMPeriodicCharacter AASC.SMCompleteCharacterSource AASC.SMCharacterAnomaly
  AASC.SMCharacterResidual AASC.SMCharacterFullProfile AASC.SMRatioContinuation
open AASC.SMCharacterPeriod AASC.SMCharacterContinuation AASC.SMSameSourceRatioResidual
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe v
variable {I : Type} {D : I} {y : OriginalYD I D}
section Source
variable {d0 : OriginalPreparation y} {R : ResponseGraphs d0.particles}
  (p : Programme R d0.formation) (s : OriginalStateFormation (d0 := d0) R)
  (encoding : OriginalEncoding p s)
  (physicalAdmission : OriginalAssemblyStanding y d0.assemble)

/-- No finished skin, answer equality, qualification or new result is a field. -/
structure Description (Q : ChargeCoordinate (responseSource p (constructedOutput p s encoding)).chargeSite)
    [Monoid Q.Carrier] where
  frame : AASC.SMSourceParameter.Parameter p s encoding
  unit : Units Q.Carrier

/-- Actual603 source-class inverse and forward maps, not a chosen representative. -/
def sourceCoordinateOnOriginal
    (Q : ChargeCoordinate (responseSource p (constructedOutput p s encoding)).chargeSite)
    (theta : AASC.SMSourceParameter.Parameter p s encoding) :
    ChargeCoordinate (responseSource p (constructedOutput p s encoding)).chargeSite where
  Carrier := Q.Carrier
  Q := fun c => (AASC.SMSourceParameter.sourceCoordinate p s encoding physicalAdmission theta Q).Q
    (AASC.SMSourceParameter.toParameter p s encoding physicalAdmission theta c)
  read := Q.read
  readback := by
    intro c r a
    change Q.read (Q.Q (AASC.SMSourceParameter.fromParameter p s encoding physicalAdmission theta
      (AASC.SMSourceParameter.toParameter p s encoding physicalAdmission theta c))) r a = _
    rw [AASC.SMSourceParameter.original_charge_round_trip]
    exact Q.readback c r a

theorem source_inverse_restores_entire_coordinate
    (Q : ChargeCoordinate (responseSource p (constructedOutput p s encoding)).chargeSite)
    (theta : AASC.SMSourceParameter.Parameter p s encoding) :
    sourceCoordinateOnOriginal p s encoding physicalAdmission Q theta = Q := by
  cases Q with
  | mk K q read readback =>
    dsimp only [sourceCoordinateOnOriginal,AASC.SMSourceParameter.sourceCoordinate]
    congr 1
    funext c
    exact congrArg q (AASC.SMSourceParameter.original_charge_round_trip p s encoding physicalAdmission theta c)

def shownCoordinate
    (Q : ChargeCoordinate (responseSource p (constructedOutput p s encoding)).chargeSite)
    [Monoid Q.Carrier] (d : Description p s encoding Q) :=
  let current := sourceCoordinateOnOriginal p s encoding physicalAdmission Q d.frame
  letI : Monoid current.Carrier := inferInstanceAs (Monoid Q.Carrier)
  rescaleCoordinate current d.unit

def restoredCoordinate
    (Q : ChargeCoordinate (responseSource p (constructedOutput p s encoding)).chargeSite)
    [Monoid Q.Carrier] (d : Description p s encoding Q) :=
  let shown := shownCoordinate p s encoding physicalAdmission Q d
  letI : Monoid shown.Carrier := inferInstanceAs (Monoid Q.Carrier)
  rescaleCoordinate shown d.unit⁻¹

theorem source_and_unit_inverse_restore_entire_coordinate
    (Q : ChargeCoordinate (responseSource p (constructedOutput p s encoding)).chargeSite)
    [Monoid Q.Carrier] (d : Description p s encoding Q) :
    restoredCoordinate p s encoding physicalAdmission Q d = Q := by
  unfold restoredCoordinate shownCoordinate
  rw [AASC.SMWholeUnit.whole_coordinate_inverse_roundtrip,
    source_inverse_restores_entire_coordinate]

/-- Fixed original Carrier value law avoids rewriting a dependent whole record
under an arithmetic/evaluator motive. It uses the SAME actual unit/source inverses. -/
theorem restored_coordinate_value_is_original
    (Q : ChargeCoordinate (responseSource p (constructedOutput p s encoding)).chargeSite)
    [Monoid Q.Carrier] (d : Description p s encoding Q)
    (c : ChargeClass (responseSource p (constructedOutput p s encoding)).chargeSite) :
    (show Q.Carrier from (restoredCoordinate p s encoding physicalAdmission Q d).Q c) = Q.Q c := by
  change d.unit.inv * (d.unit.val * Q.Q
    (AASC.SMSourceParameter.fromParameter p s encoding physicalAdmission d.frame
      (AASC.SMSourceParameter.toParameter p s encoding physicalAdmission d.frame c))) = Q.Q c
  rw [unit_inverse_decode,AASC.SMSourceParameter.original_charge_round_trip]

def sourceSkin
    (Q : ChargeCoordinate (responseSource p (constructedOutput p s encoding)).chargeSite)
    [Monoid Q.Carrier] (coupling : Q.Carrier) (d e : Description p s encoding Q) : Type :=
  PLift ((∀ c r a,
    (shownCoordinate p s encoding physicalAdmission Q d).read
      ((shownCoordinate p s encoding physicalAdmission Q d).Q c) r a =
    (shownCoordinate p s encoding physicalAdmission Q e).read
      ((shownCoordinate p s encoding physicalAdmission Q e).Q c) r a) ∧
    ∀ c, rescaleCoupling d.unit coupling *
      (show Q.Carrier from (shownCoordinate p s encoding physicalAdmission Q d).Q c) =
      rescaleCoupling e.unit coupling *
      (show Q.Carrier from (shownCoordinate p s encoding physicalAdmission Q e).Q c))

def sourceArrow
    (Q : ChargeCoordinate (responseSource p (constructedOutput p s encoding)).chargeSite)
    [Monoid Q.Carrier] (coupling : Q.Carrier) (d e : Description p s encoding Q) :
    sourceSkin p s encoding physicalAdmission Q coupling d e := by
  letI : Monoid (sourceCoordinateOnOriginal p s encoding physicalAdmission Q d.frame).Carrier :=
    inferInstanceAs (Monoid Q.Carrier)
  letI : Monoid (sourceCoordinateOnOriginal p s encoding physicalAdmission Q e.frame).Carrier :=
    inferInstanceAs (Monoid Q.Carrier)
  refine ⟨⟨?_,?_⟩⟩
  · intro c r a
    exact (rescaled_coordinate_preserves_original_charge_reply
      (sourceCoordinateOnOriginal p s encoding physicalAdmission Q d.frame) d.unit c r a).trans
      (rescaled_coordinate_preserves_original_charge_reply
        (sourceCoordinateOnOriginal p s encoding physicalAdmission Q e.frame) e.unit c r a).symm
  · intro c
    change rescaleCoupling d.unit coupling * (d.unit.val * _) =
      rescaleCoupling e.unit coupling * (e.unit.val * _)
    rw [original_coupling_charge_response_is_preserved,original_coupling_charge_response_is_preserved]
    change coupling * Q.Q (AASC.SMSourceParameter.fromParameter p s encoding physicalAdmission d.frame
      (AASC.SMSourceParameter.toParameter p s encoding physicalAdmission d.frame c)) =
      coupling * Q.Q (AASC.SMSourceParameter.fromParameter p s encoding physicalAdmission e.frame
        (AASC.SMSourceParameter.toParameter p s encoding physicalAdmission e.frame c))
    rw [AASC.SMSourceParameter.original_charge_round_trip,AASC.SMSourceParameter.original_charge_round_trip]

/-- Install the original SOURCE description and derived skin relation before q.
All other original physical fields remain whole; no old q is upgraded. -/
def canonicalBase
    (base : AbelianRefinement (responseSource p (constructedOutput p s encoding)).chargeSite)
    [Monoid base.Q.Carrier] (coupling : base.Q.Carrier) :
    AbelianRefinement (responseSource p (constructedOutput p s encoding)).chargeSite :=
  {base with NormalizationDescription := Description p s encoding base.Q
             normalizationSkin := sourceSkin p s encoding physicalAdmission base.Q coupling}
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
  [Monoid base.Q.Carrier]
  (physicalAdmission : OriginalAssemblyStanding y d0.assemble)
  (coupling : base.Q.Carrier)
variable
  {recipe : OriginalCharacterAnomalyRecipe (p := p) (s := s) (encoding := encoding)
    (P := P) (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled)
    (A := A) raw (canonicalBase p s encoding physicalAdmission base coupling)}
  {originalQualification : AnAlgRefOutput (sourceSchema recipe) → Prop}
  {classSchema : ClassSchema (p := p) (s := s) (encoding := encoding) (P := P)}
  {originalClassQualification : ClassSourceOutput classSchema → Prop}
  {ratioP : OriginalProgramme (prepared p s encoding)}
  {S : OriginalRedChSignature (prepared p s encoding) ratioP}
  {C : CoreFamily (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := (canonicalBase p s encoding physicalAdmission base coupling))}
  {L : SchemaFamily P}
  {other : OtherResidualCarriers (prepared p s encoding) (QualifiedSourceZ originalQualification)}
  {V : OriginalFullV (prepared p s encoding) (QualifiedSourceZ originalQualification)
    (sourceCarriers (extendedSignature (characterSignature S (schemaFamily (completeFamily C))) P L) other)}
  {baseline : a.DefBase} {dSchema : BaselineSchema p s encoding P J a.DefBase}
  {restriction : CharacterRestriction (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := (canonicalBase p s encoding physicalAdmission base coupling)) dSchema}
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
    (currentRest (raw := raw) (base := (canonicalBase p s encoding physicalAdmission base coupling)) (nLat := nLat) (laws := laws)
      (rest := sharedSourceRest (base := (canonicalBase p s encoding physicalAdmission base coupling)) rest) initial realization) (ownedProgramme nRatio))

-- All following source/PSM4/SR2/SR3 laws concern THIS new canonical source point.
-- Its qualification is received only after the description/skin were installed.

def displayedData (d : Description p s encoding base.Q) : ChargeData (modules V (canonicalInputs p s encoding J a sectors product coupled)) :=
  let original := projectCharge (receivePoint q)
  {original with C := {original.C with Q := shownCoordinate p s encoding physicalAdmission base.Q d}}

def wholeReceiver (d : Description p s encoding base.Q) : ChargeData (modules V (canonicalInputs p s encoding J a sectors product coupled)) :=
  let shown := displayedData physicalAdmission coupling (initial := initial) (realization := realization) q d
  letI : Monoid shown.C.Q.Carrier := inferInstanceAs (Monoid base.Q.Carrier)
  {shown with C := {shown.C with Q := rescaleCoordinate shown.C.Q d.unit⁻¹}}

theorem complete_source_and_unit_receiver_is_original
    (d : Description p s encoding base.Q) :
    wholeReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d = projectCharge (receivePoint q) := by
  change {projectCharge (receivePoint q) with C := {(projectCharge (receivePoint q)).C with
    Q := restoredCoordinate p s encoding physicalAdmission base.Q d}} = _
  rw [source_and_unit_inverse_restore_entire_coordinate]
  rfl

def coupledReceiver (d : Description p s encoding base.Q) : ChargeData (modules V (canonicalInputs p s encoding J a sectors product coupled)) × base.Q.Carrier :=
  (wholeReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d,rescaleCoupling d.unit coupling * d.unit.val)

theorem complete_coupled_receiver_is_original
    (d : Description p s encoding base.Q) :
    coupledReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d = (projectCharge (receivePoint q),coupling) :=
  Prod.ext (complete_source_and_unit_receiver_is_original physicalAdmission coupling (initial := initial) (realization := realization) q d)
    (decode_rescaled_coupling d.unit coupling)

/-- All original feature/use/request/domain/authority data, including Type-valued
status or missing-domain information, are interpreted at the computed whole receiver.
The actual source-frame map leaves raw states/operations unchanged; no selector is used. -/
theorem every_original_shared_receiver_preserves_entire_input
    (d : Description p s encoding base.Q) {T : Sort v} (input : T) :
    PProd.mk (coupledReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d) input =
      PProd.mk (projectCharge (receivePoint q),coupling) input := by
  rw [complete_coupled_receiver_is_original]

def authoritative_source_slot_has_constructed_arrow
    (d e : Description p s encoding base.Q) :
    (receivePoint q).parent.val.C.val.normalizationSkin d e :=
  sourceArrow p s encoding physicalAdmission base.Q coupling d e

def actualRatioReadout (d : Description p s encoding base.Q) (u : RatioUse (receivePoint q)) :=
  (coupledReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d,u,
    AASC.SMRatioSharedGuards.decodedComparison (initial := initial) (realization := realization) q
      (wholeReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d).C.Q u)

theorem all_admitted_ratio_readouts_preserve_entire_joint_witness
    (d e : Description p s encoding base.Q) (u : RatioUse (receivePoint q)) :
    actualRatioReadout physicalAdmission coupling (initial := initial) (realization := realization) q d u =
      actualRatioReadout physicalAdmission coupling (initial := initial) (realization := realization) q e u := by
  unfold actualRatioReadout
  rw [complete_coupled_receiver_is_original,complete_coupled_receiver_is_original,
    complete_source_and_unit_receiver_is_original,complete_source_and_unit_receiver_is_original]

theorem all_admitted_ratio_detections_survive_source_normalization
    (d : Description p s encoding base.Q) (u : RatioUse (receivePoint q)) :
    AASC.SMRelativePresentation.coordinateReply
      (wholeReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d).C.Q
      (AASC.SMAuthoritativeRatio.receiveApplication q u.witnessed.val.actual) u.witnessed.val.role u.witnessed.val.query ≠
    AASC.SMRelativePresentation.coordinateReply
      (wholeReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d).C.Q
      (AASC.SMAuthoritativeRatio.receiveApplication q u.witnessed.val.varied) u.witnessed.val.role u.witnessed.val.query :=
  AASC.SMAuthoritativeRatio.authoritative_ratio_detection_survives_all_lawful_decoded_presentations q u
    (wholeReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d).C.Q

/-- Re-execute the actual591/601 full PSM5 evaluator on the same contributing
uses, operation payload, query/domain and decoded CURRENT coordinate vector. -/
def parameterVector (d : Description p s encoding base.Q) (r : recipe.Query) (domain : recipe.Domain r) :=
  fun slot : recipe.CharacterSlot r domain => (wholeReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d).C.Q.Q
    (responseChargeClass (receivePoint q)
      (AASC.SMRatioSharedGuards.coordinateUse (initial := initial) (realization := realization) q r domain slot).source.response)

theorem actual_parameter_vector_is_entire_original_vector
    (d : Description p s encoding base.Q) (r : recipe.Query) (domain : recipe.Domain r) :
    parameterVector physicalAdmission coupling (initial := initial) (realization := realization) q d r domain =
      originalCoordinateVector recipe (AASC.SMRatioSharedGuards.currentZ (initial := initial) (realization := realization) q).output r domain := by
  funext slot
  change (show base.Q.Carrier from (restoredCoordinate p s encoding physicalAdmission base.Q d).Q
    (responseChargeClass (receivePoint q)
      (AASC.SMRatioSharedGuards.coordinateUse (initial := initial) (realization := realization) q r domain slot).source.response)) = _
  exact (restored_coordinate_value_is_original p s encoding physicalAdmission base.Q d _).trans
    (congrFun (AASC.SMRatioSharedGuards.actual_current_vector_is_original_complete_source_vector
      (initial := initial) (realization := realization) q r domain) slot)

def parameterEvaluation (d : Description p s encoding base.Q) (r : recipe.Query) (domain : recipe.Domain r) :=
  recipe.evaluate r domain
    ((AASC.SMRatioSharedGuards.currentZ (initial := initial) (realization := realization) q).output.contributions r domain)
    (AASC.SMRatioSharedGuards.originalContributors (initial := initial) (realization := realization) q r domain)
    ((AASC.SMRatioSharedGuards.currentZ (initial := initial) (realization := realization) q).output.operation r domain).2
    (parameterVector physicalAdmission coupling (initial := initial) (realization := realization) q d r domain)

theorem actual_parameter_evaluation_is_same_original_Z_read
    (d : Description p s encoding base.Q) (r : recipe.Query) (domain : recipe.Domain r) :
    parameterEvaluation physicalAdmission coupling (initial := initial) (realization := realization) q d r domain =
      sourceZRead (AASC.SMRatioSharedGuards.currentZ (initial := initial) (realization := realization) q).output r domain := by
  unfold parameterEvaluation
  rw [actual_parameter_vector_is_entire_original_vector]
  rfl

theorem actual_parameter_PSM5_guard_is_derived
    (d : Description p s encoding base.Q) (r : recipe.Query) (domain : recipe.Domain r) :
    (recipe.answerEq r domain).r
      (parameterEvaluation physicalAdmission coupling (initial := initial) (realization := realization) q d r domain) (recipe.zero r domain) := by
  rw [actual_parameter_evaluation_is_same_original_Z_read]
  exact original_PSM5_output_guard_is_derived
    (AASC.SMRatioSharedGuards.currentZ (initial := initial) (realization := realization) q)
      physicalAdmission r domain

def actualDiscreteReadout (d : Description p s encoding base.Q) (u : LatticeUse (receivePoint q)) :=
  (coupledReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d,u.source,u.entry,u.member,u.ready)

theorem all_original_discrete_membership_and_readiness_are_preserved
    (d e : Description p s encoding base.Q) (u : LatticeUse (receivePoint q)) :
    actualDiscreteReadout physicalAdmission coupling (initial := initial) (realization := realization) q d u =
      actualDiscreteReadout physicalAdmission coupling (initial := initial) (realization := realization) q e u := by
  unfold actualDiscreteReadout
  rw [complete_coupled_receiver_is_original,complete_coupled_receiver_is_original]

/-- The actual whole ratio residual interface: SAME use, all original queries,
both original native normal-form decoders, complete V/status authority retained. -/
def actualResidualReadout (d : Description p s encoding base.Q) (u : RatioUse (receivePoint q))
    (probe : ResidualProbe (n := nRatio) q u) :=
  (coupledReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d,(receivePoint q).parent.val.V,u,probe,
    nativeActual q u probe,nativeVaried q u probe)

theorem all_original_residual_queries_and_statuses_are_preserved
    (d e : Description p s encoding base.Q) (u : RatioUse (receivePoint q))
    (probe : ResidualProbe (n := nRatio) q u) :
    actualResidualReadout physicalAdmission coupling (initial := initial) (realization := realization) q d u probe =
      actualResidualReadout physicalAdmission coupling (initial := initial) (realization := realization) q e u probe := by
  unfold actualResidualReadout
  rw [complete_coupled_receiver_is_original,complete_coupled_receiver_is_original]

/-- Sort-polymorphic whole-source receiver includes every original character,
discrete and other full-V query/domain/status, not just selected ratio probes.
The input/reader is unchanged data of the actual original interface; agreement
of two independently supplied primed readers is not assumed or claimed. -/
theorem every_original_full_V_and_baseline_receiver_is_preserved
    (d e : Description p s encoding base.Q) {T : Sort v} (input : T)
    {Out : Sort v} (read : ChargeData (modules V (canonicalInputs p s encoding J a sectors product coupled)) × base.Q.Carrier → T → Out) :
    read (coupledReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d) input =
      read (coupledReceiver physicalAdmission coupling (initial := initial) (realization := realization) q e) input := by
  rw [complete_coupled_receiver_is_original,complete_coupled_receiver_is_original]

def actualContinuationReadout (d : Description p s encoding base.Q)
    {request : dSchema.Request baseline} {domain : dSchema.Domain baseline request}
    {authority : RatioAuthority ratioRestriction baseline request domain}
    (performance : NativePerformance (nRatio := nRatio) request domain authority) :=
  (coupledReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d,
    AASC.SMRatioContinuation.readout (initial := initial) (realization := realization) q performance)

theorem all_original_bounded_request_domain_authority_and_performances_are_preserved
    (d e : Description p s encoding base.Q)
    {request : dSchema.Request baseline} {domain : dSchema.Domain baseline request}
    {authority : RatioAuthority ratioRestriction baseline request domain}
    (performance : NativePerformance (nRatio := nRatio) request domain authority) :
    actualContinuationReadout physicalAdmission coupling (initial := initial) (realization := realization) q d performance =
      actualContinuationReadout physicalAdmission coupling (initial := initial) (realization := realization) q e performance := by
  unfold actualContinuationReadout
  rw [complete_coupled_receiver_is_original,complete_coupled_receiver_is_original]

def Knorm : Prop :=
  (∀ d e : Description p s encoding base.Q,
    Nonempty ((receivePoint q).parent.val.C.val.normalizationSkin d e)) ∧
  (∀ d : Description p s encoding base.Q,
    wholeReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d = projectCharge (receivePoint q)) ∧
  (∀ (d e : Description p s encoding base.Q) {T : Sort v} (input : T) {Out : Sort v}
    (read : ChargeData (modules V (canonicalInputs p s encoding J a sectors product coupled)) × base.Q.Carrier → T → Out),
    read (coupledReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d) input =
      read (coupledReceiver physicalAdmission coupling (initial := initial) (realization := realization) q e) input) ∧
  (∀ (d e : Description p s encoding base.Q) (u : RatioUse (receivePoint q)),
    actualRatioReadout physicalAdmission coupling (initial := initial) (realization := realization) q d u = actualRatioReadout physicalAdmission coupling (initial := initial) (realization := realization) q e u) ∧
  (∀ (d : Description p s encoding base.Q) (r : recipe.Query) (domain : recipe.Domain r),
    parameterVector physicalAdmission coupling (initial := initial) (realization := realization) q d r domain =
      originalCoordinateVector recipe (AASC.SMRatioSharedGuards.currentZ (initial := initial) (realization := realization) q).output r domain ∧
    parameterEvaluation physicalAdmission coupling (initial := initial) (realization := realization) q d r domain =
      sourceZRead (AASC.SMRatioSharedGuards.currentZ (initial := initial) (realization := realization) q).output r domain ∧
    (recipe.answerEq r domain).r (parameterEvaluation physicalAdmission coupling (initial := initial) (realization := realization) q d r domain) (recipe.zero r domain)) ∧
  (∀ (d e : Description p s encoding base.Q) (u : LatticeUse (receivePoint q)),
    actualDiscreteReadout physicalAdmission coupling (initial := initial) (realization := realization) q d u = actualDiscreteReadout physicalAdmission coupling (initial := initial) (realization := realization) q e u) ∧
  (∀ (d e : Description p s encoding base.Q) (u : RatioUse (receivePoint q)) (probe : ResidualProbe (n := nRatio) q u),
    actualResidualReadout physicalAdmission coupling (initial := initial) (realization := realization) q d u probe = actualResidualReadout physicalAdmission coupling (initial := initial) (realization := realization) q e u probe) ∧
  AASC.SMRatioContinuation.RatioContinuationGuard (initial := initial) (realization := realization) q ∧
  (∀ (d e : Description p s encoding base.Q)
    {request : dSchema.Request baseline} {domain : dSchema.Domain baseline request}
    {authority : RatioAuthority ratioRestriction baseline request domain}
    (performance : NativePerformance (nRatio := nRatio) request domain authority),
    actualContinuationReadout physicalAdmission coupling (initial := initial) (realization := realization) q d performance =
      actualContinuationReadout physicalAdmission coupling (initial := initial) (realization := realization) q e performance)

theorem original_coupled_normalization_consumer :
    Knorm.{v} physicalAdmission coupling (initial := initial) (realization := realization) q :=
  ⟨fun d e => ⟨authoritative_source_slot_has_constructed_arrow physicalAdmission coupling (initial := initial) (realization := realization) q d e⟩,
   complete_source_and_unit_receiver_is_original physicalAdmission coupling (initial := initial) (realization := realization) q,
   fun d e {T} input {Out} read => every_original_full_V_and_baseline_receiver_is_preserved
     physicalAdmission coupling (initial := initial) (realization := realization) q d e (T := T) input (Out := Out) read,
   all_admitted_ratio_readouts_preserve_entire_joint_witness physicalAdmission coupling (initial := initial) (realization := realization) q,
   fun d r domain => ⟨actual_parameter_vector_is_entire_original_vector physicalAdmission coupling (initial := initial) (realization := realization) q d r domain,
     actual_parameter_evaluation_is_same_original_Z_read physicalAdmission coupling (initial := initial) (realization := realization) q d r domain,
     actual_parameter_PSM5_guard_is_derived physicalAdmission coupling (initial := initial) (realization := realization) q d r domain⟩,
   all_original_discrete_membership_and_readiness_are_preserved physicalAdmission coupling (initial := initial) (realization := realization) q,
   all_original_residual_queries_and_statuses_are_preserved physicalAdmission coupling (initial := initial) (realization := realization) q,
   AASC.SMRatioContinuation.original_qualified_ratio_continuation_receiver (initial := initial) (realization := realization) q,
   fun d e {request} {domain} {authority} performance => all_original_bounded_request_domain_authority_and_performances_are_preserved
     physicalAdmission coupling (initial := initial) (realization := realization) q d e
       (request := request) (domain := domain) (authority := authority) performance⟩

def Kparam : Prop :=
  Knorm.{v} physicalAdmission coupling (initial := initial) (realization := realization) q ∧
  (∀ (d : Description p s encoding base.Q) (x z : RawResponse (f := d0.formation) (AASC.SMCharacterOperation.graphs o)),
    sourceCharge p (AASC.SMSourceParameter.output p s encoding physicalAdmission d.frame) x =
      sourceCharge p (AASC.SMSourceParameter.output p s encoding physicalAdmission d.frame) z ↔
    sourceCharge p (constructedOutput p s encoding) x = sourceCharge p (constructedOutput p s encoding) z) ∧
  (∀ d : Description p s encoding base.Q,
    coupledReceiver physicalAdmission coupling (initial := initial) (realization := realization) q d = (projectCharge (receivePoint q),coupling))

theorem original_coupled_parameter_no_selector_consumer :
    Kparam.{v} physicalAdmission coupling (initial := initial) (realization := realization) q :=
  ⟨original_coupled_normalization_consumer physicalAdmission coupling (initial := initial) (realization := realization) q,
    fun d x z => AASC.SMSourceParameter.source_parameter_cannot_create_charge_distinction
      p s encoding physicalAdmission d.frame x z,
    complete_coupled_receiver_is_original physicalAdmission coupling (initial := initial) (realization := realization) q⟩

end Current
end AASC.SMCoupledNormalization
