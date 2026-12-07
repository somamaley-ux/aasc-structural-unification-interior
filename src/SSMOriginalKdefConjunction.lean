import SSMOriginalResidualContinuation

/-! Original four-clause CONDITIONAL SR4 Kdef consumer on the same canonical
source. Complete original source/partial operation interpretation remains an
original input. This module composes actual proved native/quotient/residual/charge
receivers; it does not assume Kdef or universal physical response identity. -/
namespace AASC.SMOriginalKdef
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




variable (residualRestriction : AASC.SMResidualContinuation.ResidualRestriction p s encoding P J dSchema)

/-- All ORIGINAL baseline requests, with their whole pre-answer domains; all
original partial character/ratio authorities and actual native receipts remain.
No total PSM3 lift or unconditional source occupancy is required. -/
def BoundedContinuation : Prop :=
  (∀ (request : dSchema.Request baseline) (domain : dSchema.Domain baseline request),
    ∃ u : AASC.SMLatticeContinuation.NativePerformance p s encoding P J V a sectors product coupled dSchema nLat, u.request = request ∧ HEq u.domain domain) ∧
  (∀ u : AASC.SMLatticeContinuation.NativePerformance p s encoding P J V a sectors product coupled dSchema nLat, AASC.SMLatticeContinuation.beforeNative p s encoding P J V a sectors product coupled dSchema nLat u ↔ AASC.SMLatticeContinuation.afterNative p s encoding P J V a sectors product coupled dSchema nLat u) ∧
  AASC.SMCharacterContinuation.CharacterContinuationGuard (initial := initial) (realization := realization) (AASC.SMRatioContinuation.characterQualification (initial := initial) (realization := realization) q) ∧ AASC.SMRatioContinuation.RatioContinuationGuard (initial := initial) (realization := realization) q

theorem original_complete_bounded_continuation :
    BoundedContinuation (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q := by
  refine ⟨?_,?_,?_,?_⟩
  · exact AASC.SMLatticeContinuation.every_original_admitted_continuation_has_native_performance p s encoding P J V a sectors product coupled dSchema nLat
  · intro u
    exact AASC.SMLatticeContinuation.actual_native_continuation_preserves_original_comparison
      p s encoding P J V a sectors product coupled dSchema (withCharacterSourceClause (withCharacterSourceClause g (CharacterSourcePreserving restriction)) (RatioSourcePreserving ratioRestriction)) nLat laws q u
  · exact AASC.SMCharacterContinuation.original_qualified_character_continuation_receiver (initial := initial) (realization := realization) (AASC.SMRatioContinuation.characterQualification (initial := initial) (realization := realization) q)
  · exact AASC.SMRatioContinuation.original_qualified_ratio_continuation_receiver (initial := initial) (realization := realization) q

/-- Native answer quotients preserve the complete original heterogeneous
comparison. Exact residual quotient comparison is retained separately: physical
responses need not be literally equal across a lawful change. -/
def QuotientPreservingReduction : Prop :=
  (∀ u : AASC.SMLatticeContinuation.NativePerformance p s encoding P J V a sectors product coupled dSchema nLat, AASC.SMLatticeContinuation.beforeCoordinate p s encoding P J V a sectors product coupled dSchema (withCharacterSourceClause (withCharacterSourceClause g (CharacterSourcePreserving restriction)) (RatioSourcePreserving ratioRestriction)) nLat laws q u ↔ AASC.SMLatticeContinuation.afterCoordinate p s encoding P J V a sectors product coupled dSchema (withCharacterSourceClause (withCharacterSourceClause g (CharacterSourcePreserving restriction)) (RatioSourcePreserving ratioRestriction)) nLat laws q u) ∧
  ∀ (request : dSchema.Request baseline) (domain : dSchema.Domain baseline request)
    (authority : AASC.SMResidualContinuation.ResidualAuthority residualRestriction baseline request domain),
    (nfProjection (receivePoint q).parent.val.V = AASC.SMResidualContinuation.continuedNormalForm residualRestriction baseline request domain authority ↔
      ResidualStanding (prepared p s encoding).reduction (prepared p s encoding).schema (candidate (prepared p s encoding)).val.1 (AASC.SMResidualContinuation.continuedCandidate residualRestriction baseline request domain authority).val.1)

theorem original_complete_quotient_preserving_reduction :
    QuotientPreservingReduction (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction := by
  constructor
  · intro u
    exact AASC.SMLatticeContinuation.actual_coordinate_continuation_preserves_original_comparison
      p s encoding P J V a sectors product coupled dSchema (withCharacterSourceClause (withCharacterSourceClause g (CharacterSourcePreserving restriction)) (RatioSourcePreserving ratioRestriction)) nLat laws q u
  · intro request domain authority
    exact refined_normal_form_exact (prepared p s encoding).reduction (prepared p s encoding).schema (prepared p s encoding).refinement _ _

/-- Actual whole residual point consumer plus its ORIGINAL same-standing
continuation slice. No claim equates every response-changing physical reduction. -/
def ResidualStability : Prop :=
  AASC.SMResidualConsumer.Kres (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q ∧
  AASC.SMResidualContinuation.ResidualContinuationGuard (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction

theorem original_complete_residual_stability
    (sourceLaw : AASC.SMResidualContinuation.ResidualSourcePreserving residualRestriction baseline) :
    ResidualStability (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction :=
  ⟨AASC.SMResidualConsumer.original_same_source_residual_consumer (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q,
    AASC.SMResidualContinuation.original_source_law_constructs_current_residual_continuation
      (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction sourceLaw⟩

/-- Every ORIGINAL charge probe and actual normalized charge class on its
original admitted residual-facing comparison fiber. The heterogeneous physical
comparison families are already universally retained above. -/
def ChargeWitnessPreservation : Prop :=
  ∀ (request : dSchema.Request baseline) (domain : dSchema.Domain baseline request)
    (authority : AASC.SMResidualContinuation.ResidualAuthority residualRestriction baseline request domain),
    (∀ probe : (prepared p s encoding).reduction.ChargeQuery,
      chargeReadClass (prepared p s encoding).reduction probe (candidate (prepared p s encoding)).val.1.charge =
        chargeReadClass (prepared p s encoding).reduction probe (AASC.SMResidualContinuation.continuedCandidate residualRestriction baseline request domain authority).val.1.charge) ∧
    (prepared p s encoding).refinement.chargeNormalEq.r
      ((prepared p s encoding).refinement.normalizeCharge (candidate (prepared p s encoding)).val (candidate (prepared p s encoding)).property)
      ((prepared p s encoding).refinement.normalizeCharge (AASC.SMResidualContinuation.continuedCandidate residualRestriction baseline request domain authority).val (AASC.SMResidualContinuation.continuedCandidate residualRestriction baseline request domain authority).property) ∧
    ∀ probe : (prepared p s encoding).reduction.ChargeQuery,
      normalChargeReply (prepared p s encoding) probe (nfProjection (receivePoint q).parent.val.V) =
        normalChargeReply (prepared p s encoding) probe (AASC.SMResidualContinuation.continuedNormalForm residualRestriction baseline request domain authority)

theorem original_complete_charge_witness_preservation
    (sourceLaw : AASC.SMResidualContinuation.ResidualSourcePreserving residualRestriction baseline) :
    ChargeWitnessPreservation (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction := by
  intro request domain authority
  exact ⟨AASC.SMResidualContinuation.original_residual_law_preserves_actual_source_charge_witnesses
      residualRestriction baseline request domain authority sourceLaw,
    AASC.SMResidualContinuation.original_residual_law_preserves_normalized_charge_class
      residualRestriction baseline request domain authority sourceLaw,
    AASC.SMResidualContinuation.actual_current_charge_readout_preserves_original_continuation
      (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction request domain authority sourceLaw⟩

/-- Exact original SR4Th21.3 FOUR-clause CONDITIONAL point consumer.
Original source interpretation/completeness, qualification and raw comparison
laws remain explicit. No Kdef, native matching equation or finished SM output is
an input; no general Mraw or whole SR4/root conclusion is asserted. -/
def Kdef : Prop :=
  BoundedContinuation (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q ∧
  QuotientPreservingReduction (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction ∧
  ResidualStability (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction ∧
  ChargeWitnessPreservation (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction

theorem original_four_clause_Kdef_consumer
    (sourceLaw : AASC.SMResidualContinuation.ResidualSourcePreserving residualRestriction baseline) :
    Kdef (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction :=
  ⟨original_complete_bounded_continuation (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q,
    original_complete_quotient_preserving_reduction (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction,
    original_complete_residual_stability (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction sourceLaw,
    original_complete_charge_witness_preservation (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction sourceLaw⟩

/-- These tags enumerate consumer fibers, NOT a response spanning basis. -/
inductive Kind where
  | baseline | ratio | character | residual

/-- Exact declared original inventory. Baseline covers every original request
through proved native availability. Ratio keeps all given partial receipt tuples;
character keeps all actual authorities/performance witnesses. Residual includes
exactly the source's same-standing residual incidence, never every physical
change. Source completeness is the original conditional interpretation of these
supplied families; a Sigma constructor does not certify arbitrary assignments. -/
def Invocation : Kind → Type
  | .baseline => AASC.SMLatticeContinuation.NativePerformance p s encoding P J V a sectors product coupled dSchema nLat
  | .ratio => Sigma fun request : dSchema.Request baseline =>
      Sigma fun domain : dSchema.Domain baseline request =>
      Sigma fun authority : RatioAuthority ratioRestriction baseline request domain =>
        AASC.SMRatioContinuation.NativePerformance (nRatio := nRatio) request domain authority
  | .character => Sigma fun request : dSchema.Request baseline =>
      Sigma fun domain : dSchema.Domain baseline request =>
      Sigma fun authority : CharacterAuthority restriction baseline request domain =>
        AASC.SMCharacterContinuation.NativePerformance (initial := initial) (realization := realization) (AASC.SMRatioContinuation.characterQualification (initial := initial) (realization := realization) q) request domain authority
  | .residual => Sigma fun request : dSchema.Request baseline =>
      Sigma fun domain : dSchema.Domain baseline request =>
        AASC.SMResidualContinuation.ResidualAuthority residualRestriction baseline request domain

abbrev Inventory := Sigma (Invocation (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction)

def receive (kind : Kind) (invocation : Invocation (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction kind) :
    Inventory (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction := ⟨kind,invocation⟩

theorem every_original_invocation_is_received_unchanged
    (kind : Kind) (invocation : Invocation (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction kind) :
    (receive (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction kind invocation).1 = kind ∧
    HEq (receive (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction kind invocation).2 invocation := ⟨rfl,HEq.rfl⟩

def comparison : (kind : Kind) → Invocation (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction kind → Prop
  | .baseline, u => AASC.SMLatticeContinuation.beforeNative p s encoding P J V a sectors product coupled dSchema nLat u ↔ AASC.SMLatticeContinuation.afterNative p s encoding P J V a sectors product coupled dSchema nLat u
  | .ratio, x =>
      AASC.SMRatioContinuation.beforeNative (initial := initial) (realization := realization) q x.2.2.2 ↔
        AASC.SMRatioContinuation.afterNative (initial := initial) (realization := realization) q x.2.2.2
  | .character, x =>
      AASC.SMCharacterContinuation.beforeNative (initial := initial) (realization := realization) (AASC.SMRatioContinuation.characterQualification (initial := initial) (realization := realization) q) x.2.2.2 ↔
        AASC.SMCharacterContinuation.afterNative (initial := initial) (realization := realization) (AASC.SMRatioContinuation.characterQualification (initial := initial) (realization := realization) q) x.2.2.2
  | .residual, x => nfProjection (receivePoint q).parent.val.V =
      AASC.SMResidualContinuation.continuedNormalForm residualRestriction baseline x.1 x.2.1 x.2.2

theorem complete_original_inventory_comparisons_are_derived
    (sourceLaw : AASC.SMResidualContinuation.ResidualSourcePreserving residualRestriction baseline)
    (kind : Kind) (invocation : Invocation (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction kind) :
    comparison (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction kind invocation := by
  cases kind with
  | baseline => exact (original_complete_bounded_continuation (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q).2.1 invocation
  | ratio => exact ((original_complete_bounded_continuation (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q).2.2.2
      invocation.1 invocation.2.1 invocation.2.2.1 invocation.2.2.2).1
  | character => exact (((original_complete_bounded_continuation (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q).2.2.1
      invocation.1 invocation.2.1 invocation.2.2.1).2 invocation.2.2.2).1
  | residual => exact (AASC.SMResidualContinuation.original_source_law_constructs_current_residual_continuation
      (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction sourceLaw invocation.1 invocation.2.1 invocation.2.2).1

def readout (t : Inventory (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction) :=
  (t,(receivePoint q).parent.val.V,(receivePoint q).parent.val.Z,(receivePoint q).parent.val.DefBase)

theorem complete_readout_retains_same_source_baseline_and_invocation
    (t : Inventory (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction) :
    (readout (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction t).1 = t ∧
    (readout (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction t).2.1 = V ∧
    (readout (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction t).2.2.1 = V.sourceZ ∧
    (readout (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction t).2.2.2 = baseline := ⟨rfl,rfl,rfl,rfl⟩

/-- Full original conditional point consumer WITH coverage and derived comparison
for every retained original invocation. This does not certify source completeness
by counting tags; genuine ORIGINAL source interpretation is retained explicitly. -/
theorem original_four_clause_Kdef_with_complete_original_coverage
    (sourceLaw : AASC.SMResidualContinuation.ResidualSourcePreserving residualRestriction baseline) :
    Kdef (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction ∧
    ∀ (kind : Kind) (invocation : Invocation (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction kind),
      ∃ received : Inventory (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction,
        received.1 = kind ∧ HEq received.2 invocation ∧
        comparison (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction kind invocation := by
  refine ⟨original_four_clause_Kdef_consumer (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction sourceLaw,?_⟩
  intro kind invocation
  exact ⟨receive (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction kind invocation,rfl,HEq.rfl,
    complete_original_inventory_comparisons_are_derived (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction sourceLaw kind invocation⟩

theorem original_Kdef_and_closed_residual_consumer_have_one_source
    (sourceLaw : AASC.SMResidualContinuation.ResidualSourcePreserving residualRestriction baseline) :
    Kdef (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction ∧ AASC.SMResidualConsumer.Kres (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q :=
  ⟨original_four_clause_Kdef_consumer (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction sourceLaw,
    AASC.SMResidualConsumer.original_same_source_residual_consumer (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q⟩
end Current
end AASC.SMOriginalKdef
