import SSMOriginalResidualConsumer

/-! Original conditional residual-facing continuation receiver.
The original fixed DefBase request/domain/correspondence selects the actual
same-source reduction operation BEFORE readout. Its original residual comparison
law is explicit; it is not inferred from an opaque qualification or pointwise Kres.
Only the declared same-standing comparison subfamily is covered, not arbitrary
response-changing physical continuation or the whole original Kdef predicate. -/
namespace AASC.SMResidualContinuation
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMChargeNormalization AASC.SMAuthoritativeRatio AASC.SMA4Origin
  AASC.SMA4Retention AASC.SMAbelianAction AASC.SMSourceChargeInput
  AASC.SMResidualRatio AASC.SMLatticeSource AASC.SMLatticeResidual
  AASC.SMLatticeComparison AASC.SMLatticeContinuation AASC.SMOriginalKlat
  AASC.SMPeriodicCharacter AASC.SMCompleteCharacterSource AASC.SMCharacterAnomaly
  AASC.SMCharacterResidual AASC.SMCharacterFullProfile AASC.SMRatioContinuation
open AASC.SMCharacterPeriod AASC.SMCharacterContinuation AASC.SMSameSourceRatioResidual
open AASC.SMCoupledNormalization
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe v
variable {I : Type} {D : I} {y : OriginalYD I D}

section Source
variable {d0 : OriginalPreparation y} {R0 : ResponseGraphs d0.particles}
  (p : Programme R0 d0.formation) (s : OriginalStateFormation (d0 := d0) R0)
  (encoding : OriginalEncoding p s) (P : RawProgramme (prepared p s encoding))
  (J : OriginalSourceRelations p) {B : Type}
  (schema : BaselineSchema p s encoding P J B)

/-- Original partial residual incidence of the WHOLE pre-answer DefBase.
Applicable is the complete original same-standing residual comparison slice,
independent of native/normal-form success. operation retains the original
formation, vacuum, representation, charge and Type-valued response witness.
The fixed request/domain/correspondence retains its original history, branch and
source authority. These field types alone do not certify arbitrary assignments
as that original producer, nor require all physical changes to be equivalent. -/
structure ResidualRestriction where
  Applicable : (b : B) → (request : schema.Request b) →
    (domain : schema.Domain b request) → schema.ProbeCorrespondence b request domain → Type
  operation : (b : B) → (request : schema.Request b) →
    (domain : schema.Domain b request) →
    (probes : schema.ProbeCorrespondence b request domain) →
    Applicable b request domain probes → Occurrence (prepared p s encoding).reduction
  retained : (b : B) → (request : schema.Request b) →
    (domain : schema.Domain b request) →
    (probes : schema.ProbeCorrespondence b request domain) →
    (authority : Applicable b request domain probes) →
    (prepared p s encoding).refinement.Retained
      (presentResidual (prepared p s encoding).reduction
        (operation b request domain probes authority))

variable {p s encoding P J schema}
abbrev ResidualAuthority (restriction : ResidualRestriction p s encoding P J schema)
    (b : B) (request : schema.Request b) (domain : schema.Domain b request) :=
  restriction.Applicable b request domain (schema.probes b request domain)

def continuedOccurrence (restriction : ResidualRestriction p s encoding P J schema)
    (b : B) (request : schema.Request b) (domain : schema.Domain b request)
    (authority : ResidualAuthority restriction b request domain) :=
  restriction.operation b request domain (schema.probes b request domain) authority

def continuedCandidate (restriction : ResidualRestriction p s encoding P J schema)
    (b : B) (request : schema.Request b) (domain : schema.Domain b request)
    (authority : ResidualAuthority restriction b request domain) :
    RefinedCandidate (prepared p s encoding).reduction (prepared p s encoding).schema
      (prepared p s encoding).refinement :=
  ⟨presentResidual (prepared p s encoding).reduction
    (continuedOccurrence restriction b request domain authority),
    restriction.retained b request domain (schema.probes b request domain) authority⟩

/-- ORIGINAL residual-probe comparison on actual source responses only.
No native coordinate, normal form, charge-normal equality or finished Kdef
certificate occurs in this explicit conditional source law. -/
def ResidualSourcePreserving (restriction : ResidualRestriction p s encoding P J schema)
    (b : B) : Prop :=
  ∀ (request : schema.Request b) (domain : schema.Domain b request)
    (authority : ResidualAuthority restriction b request domain) (role : LedgerRole)
    (probe : (prepared p s encoding).schema.Query role),
    ((prepared p s encoding).schema.answerEq role probe).r
      ((prepared p s encoding).schema.read (candidate (prepared p s encoding)).val.1 role probe)
      ((prepared p s encoding).schema.read
        (continuedCandidate restriction b request domain authority).val.1 role probe)

variable (restriction : ResidualRestriction p s encoding P J schema)
  (b : B) (request : schema.Request b) (domain : schema.Domain b request)
  (authority : ResidualAuthority restriction b request domain)

def continuedNormalForm := normalizeRefined (prepared p s encoding).reduction
  (prepared p s encoding).schema (prepared p s encoding).refinement
  (continuedCandidate restriction b request domain authority)

theorem original_residual_law_constructs_normalized_continuation
    (sourceLaw : ResidualSourcePreserving restriction b) :
    residual (prepared p s encoding) = continuedNormalForm restriction b request domain authority :=
  (refined_normal_form_exact (prepared p s encoding).reduction
    (prepared p s encoding).schema (prepared p s encoding).refinement _ _).mpr
      (sourceLaw request domain authority)

theorem original_residual_law_preserves_every_normal_charge_reply
    (sourceLaw : ResidualSourcePreserving restriction b)
    (probe : (prepared p s encoding).reduction.ChargeQuery) :
    normalChargeReply (prepared p s encoding) probe (residual (prepared p s encoding)) =
      normalChargeReply (prepared p s encoding) probe
        (continuedNormalForm restriction b request domain authority) :=
  congrArg (normalChargeReply (prepared p s encoding) probe)
    (original_residual_law_constructs_normalized_continuation restriction b request domain authority sourceLaw)

theorem original_residual_law_preserves_actual_source_charge_witnesses
    (sourceLaw : ResidualSourcePreserving restriction b)
    (probe : (prepared p s encoding).reduction.ChargeQuery) :
    chargeReadClass (prepared p s encoding).reduction probe
      (candidate (prepared p s encoding)).val.1.charge =
    chargeReadClass (prepared p s encoding).reduction probe
      (continuedCandidate restriction b request domain authority).val.1.charge :=
  (prepared p s encoding).refinement.chargeWitnessFidelity
    (candidate (prepared p s encoding)).val
    (continuedCandidate restriction b request domain authority).val
    (candidate (prepared p s encoding)).property
    (continuedCandidate restriction b request domain authority).property
    (sourceLaw request domain authority) probe

theorem original_residual_law_preserves_normalized_charge_class
    (sourceLaw : ResidualSourcePreserving restriction b) :
    (prepared p s encoding).refinement.chargeNormalEq.r
      ((prepared p s encoding).refinement.normalizeCharge
        (candidate (prepared p s encoding)).val (candidate (prepared p s encoding)).property)
      ((prepared p s encoding).refinement.normalizeCharge
        (continuedCandidate restriction b request domain authority).val
        (continuedCandidate restriction b request domain authority).property) :=
  normalized_charge_respects_original (prepared p s encoding).reduction
    (prepared p s encoding).schema (prepared p s encoding).refinement
    (candidate (prepared p s encoding))
    (continuedCandidate restriction b request domain authority)
    (sourceLaw request domain authority)

/-- Failure is retained; no success-selected request/domain is constructed. -/
theorem original_residual_comparison_failure_blocks_normalized_equality
    (failure : ¬ ResidualStanding (prepared p s encoding).reduction
      (prepared p s encoding).schema (candidate (prepared p s encoding)).val.1
      (continuedCandidate restriction b request domain authority).val.1) :
    residual (prepared p s encoding) ≠ continuedNormalForm restriction b request domain authority :=
  fun same => failure ((refined_normal_form_exact (prepared p s encoding).reduction
    (prepared p s encoding).schema (prepared p s encoding).refinement _ _).mp same)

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



variable (residualRestriction : ResidualRestriction p s encoding P J dSchema)
  (request : dSchema.Request baseline) (domain : dSchema.Domain baseline request)
  (authority : ResidualAuthority residualRestriction baseline request domain)

/-- Both the actual induced operation and the COMPLETE original request/domain/
probe correspondence survive into the current canonical source readout. -/
def continuationReadout :=
  (request,domain,dSchema.probes baseline request domain,authority,
    continuedOccurrence residualRestriction baseline request domain authority,
    continuedCandidate residualRestriction baseline request domain authority,
    (receivePoint q).parent.val.V,(receivePoint q).parent.val.Z,
    nfProjection (receivePoint q).parent.val.V,
    continuedNormalForm residualRestriction baseline request domain authority)

theorem continuation_readout_keeps_the_actual_source_operation :
    (continuationReadout (physicalAdmission := physicalAdmission) (coupling := coupling)
      (initial := initial) (realization := realization) q residualRestriction request domain authority).2.2.2.2.1 =
      residualRestriction.operation baseline request domain
        (dSchema.probes baseline request domain) authority := rfl

theorem continuation_readout_keeps_the_whole_original_request :
    (continuationReadout (physicalAdmission := physicalAdmission) (coupling := coupling)
      (initial := initial) (realization := realization) q residualRestriction request domain authority).1 = request ∧
    (continuationReadout (physicalAdmission := physicalAdmission) (coupling := coupling)
      (initial := initial) (realization := realization) q residualRestriction request domain authority).2.1 = domain ∧
    (continuationReadout (physicalAdmission := physicalAdmission) (coupling := coupling)
      (initial := initial) (realization := realization) q residualRestriction request domain authority).2.2.1 =
      dSchema.probes baseline request domain := ⟨rfl,rfl,rfl⟩

theorem actual_current_charge_readout_preserves_original_continuation
    (sourceLaw : ResidualSourcePreserving residualRestriction baseline)
    (probe : (prepared p s encoding).reduction.ChargeQuery) :
    normalChargeReply (prepared p s encoding) probe (nfProjection (receivePoint q).parent.val.V) =
      normalChargeReply (prepared p s encoding) probe
        (continuedNormalForm residualRestriction baseline request domain authority) :=
  original_residual_law_preserves_every_normal_charge_reply
    residualRestriction baseline request domain authority sourceLaw probe

/-- Bounded original residual-facing receiving obligation only. The original
continuation law and genuine complete partial source incidence remain explicit.
Physical response-changing requests are not forced into this equality slice. -/
def ResidualContinuationGuard : Prop :=
  ∀ (request : dSchema.Request baseline) (domain : dSchema.Domain baseline request)
    (authority : ResidualAuthority residualRestriction baseline request domain),
    nfProjection (receivePoint q).parent.val.V =
      continuedNormalForm residualRestriction baseline request domain authority ∧
    ∀ probe : (prepared p s encoding).reduction.ChargeQuery,
      normalChargeReply (prepared p s encoding) probe (nfProjection (receivePoint q).parent.val.V) =
        normalChargeReply (prepared p s encoding) probe
          (continuedNormalForm residualRestriction baseline request domain authority)

omit request domain authority in
theorem original_source_law_constructs_current_residual_continuation
    (sourceLaw : ResidualSourcePreserving residualRestriction baseline) :
    ResidualContinuationGuard (physicalAdmission := physicalAdmission) (coupling := coupling)
      (initial := initial) (realization := realization) q residualRestriction := by
  intro request domain authority
  exact ⟨original_residual_law_constructs_normalized_continuation
    residualRestriction baseline request domain authority sourceLaw,
    fun probe => actual_current_charge_readout_preserves_original_continuation
      (physicalAdmission := physicalAdmission) (coupling := coupling)
      (initial := initial) (realization := realization) q residualRestriction request domain authority sourceLaw probe⟩

omit request domain authority in
theorem residual_continuation_and_closed_point_consumer_have_one_source
    (sourceLaw : ResidualSourcePreserving residualRestriction baseline) :
    ResidualContinuationGuard (physicalAdmission := physicalAdmission) (coupling := coupling)
      (initial := initial) (realization := realization) q residualRestriction ∧
    AASC.SMResidualConsumer.Kres (physicalAdmission := physicalAdmission) (coupling := coupling)
      (initial := initial) (realization := realization) q :=
  ⟨original_source_law_constructs_current_residual_continuation
    (physicalAdmission := physicalAdmission) (coupling := coupling)
    (initial := initial) (realization := realization) q residualRestriction sourceLaw,
    AASC.SMResidualConsumer.original_same_source_residual_consumer
      (physicalAdmission := physicalAdmission) (coupling := coupling)
      (initial := initial) (realization := realization) q⟩
end Current
end AASC.SMResidualContinuation
