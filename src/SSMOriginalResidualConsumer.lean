import SSMOriginalCoupledNormalization

/-! Original conditional same-source SR4Th20.1 residual consumer.
Actual heterogeneous operations/readers are constructed; all original source,
domain, standing and refinement hypotheses remain explicit. No Mraw/SR4/root claim. -/
namespace AASC.SMResidualConsumer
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
open AASC.SMCoupledNormalization AASC.SMCharacterFullProfile

inductive Feature where
  | charge | ratio | character | discrete

/-- Heterogeneous answers retain both their exact type and value. -/
abbrev Observation := Sigma (fun T : Type => T)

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


/-- Forget only the exposed ratio source-law clause. The SAME source V/C/Z,
original operations and source qualifications remain; this is not old-q transfer. -/
def characterPoint := AASC.SMRatioContinuation.characterQualification
  (initial := initial) (realization := realization) q

/-- A declared original before-probe and actual source use. Its original domain
is kept separately, so a failed/inactive query is not removed by an output test.
The supplied port's extractRespects/sourceBeforeLaw are original source laws;
no Q-to-NF identity or existence of arbitrary ports is assumed. -/
structure ChargeRequest (port : OriginalBeforePort (prepared p s encoding)) where
  probe : port.Probe
  use : RepresentationUse (receivePoint q)

def chargeDomain (port : OriginalBeforePort (prepared p s encoding))
    (r : ChargeRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q port) : Type :=
  port.Domain r.probe r.use.response.index r.use.response.original

abbrev RatioRequest :=
  Sigma fun u : RatioUse (receivePoint q) => ResidualProbe (n := nRatio) q u

abbrev CharacterRequest := AASC.SMCharacterFullProfile.Question
  (initial := initial) (realization := realization) (characterPoint (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q)

abbrev DiscreteRequest := AASC.SMLatticeResidual.Active (inventory (receivePoint q).parent.val.V)


/-- The exact original charge port is retained INSIDE its own admitted request.
The other three complete fibers do not depend on charge-port availability.
ULift changes only the universe; its up/down maps retain every original value. -/
def FeatureQuery : Feature → Type 1
  | .charge => Sigma fun port : OriginalBeforePort (prepared p s encoding) =>
      Sigma fun r : ChargeRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q port => chargeDomain (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q port r
  | .ratio => ULift.{1} (RatioRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q)
  | .character => ULift.{1} (CharacterRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q)
  | .discrete => ULift.{1} (DiscreteRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q)

abbrev WholeQuery := Sigma (FeatureQuery (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q)

def receiveCharge (port : OriginalBeforePort (prepared p s encoding))
    (r : ChargeRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q port) (domain : chargeDomain (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q port r) : WholeQuery (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q :=
  ⟨.charge,⟨port,r,domain⟩⟩

def receiveRatio (r : RatioRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) : WholeQuery (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q := ⟨.ratio,ULift.up r⟩
def receiveCharacter (r : CharacterRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) : WholeQuery (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q := ⟨.character,ULift.up r⟩
def receiveDiscrete (r : DiscreteRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) : WholeQuery (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q := ⟨.discrete,ULift.up r⟩

theorem ratio_receiving_keeps_the_entire_original_query (r : RatioRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :
    (receiveRatio (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q r).2.down = r := rfl

theorem character_receiving_keeps_the_entire_original_query (r : CharacterRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :
    (receiveCharacter (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q r).2.down = r := rfl

theorem discrete_receiving_keeps_the_entire_original_query (r : DiscreteRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :
    (receiveDiscrete (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q r).2.down = r := rfl

def rawChargeBefore (port : OriginalBeforePort (prepared p s encoding))
    (r : ChargeRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q port) :=
  Quotient.mk ((prepared p s encoding).reduction.chargeEq (port.residualQuery r.probe))
    (port.originalBeforeRead
      ((prepared p s encoding).assemble (prepared p s encoding).formation.1
        (prepared p s encoding).formation.2).charge r.probe)

def rawChargeAfter (port : OriginalBeforePort (prepared p s encoding))
    (r : ChargeRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q port) :=
  Quotient.mk ((prepared p s encoding).reduction.chargeEq (port.residualQuery r.probe))
    ((prepared p s encoding).reduction.chargeRead (occurrence (prepared p s encoding)).charge
      (port.residualQuery r.probe))


/-- Actual heterogeneous native/normalized executions. Observation keeps the exact
answer type AND value; it neither chooses a representative nor truncates status. -/
def nativeReply : (kind : Feature) → FeatureQuery (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q kind → Observation
  | .charge, t => ⟨_,(beforeReply q t.1 t.2.1.probe t.2.1.use,afterReply q t.1 t.2.1.probe)⟩
  | .ratio, t => ⟨_,(nativeActual (n := nRatio) q t.down.1 t.down.2,
      nativeVaried (n := nRatio) q t.down.1 t.down.2)⟩
  | .character, t => ⟨_,AASC.SMCharacterFullProfile.reply
      (initial := initial) (realization := realization) (characterPoint (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) t.down⟩
  | .discrete, t => ⟨_,(normalizedLeft (receivePoint q).parent.val.V t.down,
      normalizedRight (receivePoint q).parent.val.V t.down)⟩

/-- Corresponding original replies from the SAME assembled input and reduced
source. Before/after charge replies may differ lawfully. -/
def rawReply : (kind : Feature) → FeatureQuery (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q kind → Observation
  | .charge, t => ⟨_,(rawChargeBefore (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q t.1 t.2.1,rawChargeAfter (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q t.1 t.2.1)⟩
  | .ratio, t => ⟨_,(rawActual (n := nRatio) q t.down.1 t.down.2,
      rawVaried (n := nRatio) q t.down.1 t.down.2)⟩
  | .character, t => ⟨_,AASC.SMCharacterFullProfile.originalRead
      (initial := initial) (realization := realization) (characterPoint (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q)
        t.down.invocation t.down.side t.down.probe⟩
  | .discrete, t => ⟨_,(rawLeft (inventory (receivePoint q).parent.val.V) t.down,
      rawRight (inventory (receivePoint q).parent.val.V) t.down)⟩

theorem all_four_actual_reader_squares_are_derived
    (kind : Feature) (t : FeatureQuery (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q kind) :
    nativeReply (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q kind t = rawReply (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q kind t := by
  cases kind with
  | charge =>
    rcases t with ⟨port,r,domain⟩
    dsimp only [nativeReply,rawReply,rawChargeBefore,rawChargeAfter]
    rw [before_reply_is_actual_original_input_reply q port r.probe r.use domain,
      after_reply_is_actual_original_reduced_reply q port r.probe]
    rfl
  | ratio =>
    dsimp only [nativeReply,rawReply]
    rw [native_actual_is_original_raw_reply,native_varied_is_original_raw_reply]
  | character =>
    dsimp only [nativeReply,rawReply,AASC.SMCharacterFullProfile.reply]
    rw [AASC.SMCharacterFullProfile.current_reader_matches_complete_original_profile]
  | discrete =>
    dsimp only [nativeReply,rawReply]
    rw [normalized_left_is_original_raw_reply,normalized_right_is_original_raw_reply]

def nativeWholeReply
    (t : WholeQuery (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) := nativeReply (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q t.1 t.2

def rawWholeReply
    (t : WholeQuery (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) := rawReply (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q t.1 t.2

theorem complete_original_request_family_has_one_derived_square
    (t : WholeQuery (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :
    nativeWholeReply (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q t = rawWholeReply (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q t :=
  all_four_actual_reader_squares_are_derived (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q t.1 t.2

theorem every_original_admitted_request_is_in_the_dispatcher
   
    (kind : Feature) (t : FeatureQuery (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q kind) :
    ∃ received : WholeQuery (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q, received.1 = kind ∧ HEq received.2 t :=
  ⟨⟨kind,t⟩,rfl,HEq.rfl⟩

def readout (t : WholeQuery (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :=
  (t,(receivePoint q).parent.val.V,(receivePoint q).parent.val.Z,
    nfProjection (receivePoint q).parent.val.V,nativeWholeReply (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q t,rawWholeReply (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q t)

theorem every_reader_uses_the_same_whole_source_and_domain
    (t : WholeQuery (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :
    (readout (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q t).1 = t ∧ (readout (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q t).2.1 = V ∧
    (readout (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q t).2.2.1 = V.sourceZ := ⟨rfl,rfl,rfl⟩

theorem current_character_view_keeps_entire_same_source :
    (receivePoint (characterPoint (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q)).parent.val.V = (receivePoint q).parent.val.V := rfl

/-- The complete stored records survive even where no active call is available. -/
def discreteStatus (w : (inventory (receivePoint q).parent.val.V).Record) :=
  (inventory (receivePoint q).parent.val.V).status w

theorem inactive_discrete_records_keep_original_status
    (w : (inventory (receivePoint q).parent.val.V).Record) :
    discreteStatus (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q w = V.redCh.remaining.2.status w := rfl

def characterStatus (w : (AASC.SMCharacterFullProfile.sourceCore (C := C)).Record) :=
  (receivePoint q).parent.val.V.redCh.remaining.1.2.status w

theorem inactive_character_records_keep_original_status
    (w : (AASC.SMCharacterFullProfile.sourceCore (C := C)).Record) :
    characterStatus (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q w = V.redCh.remaining.1.2.status w := rfl

def leftLatticeRequest (w : DiscreteRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :=
  receiveRequest nLat ((inventory (receivePoint q).parent.val.V).left w.1 w.2)

def rightLatticeRequest (w : DiscreteRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :=
  receiveRequest nLat ((inventory (receivePoint q).parent.val.V).right w.1 w.2)

theorem every_discrete_comparison_has_its_actual_native_operations
    (w : DiscreteRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :
    Nonempty (NativeLift (leftLatticeRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q w) × NativeLift (rightLatticeRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q w)) := by
  obtain ⟨left⟩ := every_original_lattice_request_has_native_lift (leftLatticeRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q w)
  obtain ⟨right⟩ := every_original_lattice_request_has_native_lift (rightLatticeRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q w)
  exact ⟨(left,right)⟩

theorem discrete_operations_keep_exact_original_applications
    (w : DiscreteRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :
    forgetRequest nLat (leftLatticeRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q w) = (inventory V).left w.1 w.2 ∧
    forgetRequest nLat (rightLatticeRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q w) = (inventory V).right w.1 w.2 :=
  ⟨raw_application_receiving_retains_entire_domain nLat _,
    raw_application_receiving_retains_entire_domain nLat _⟩

theorem all_original_reduced_charge_queries_have_actual_readback
    (probe : (prepared p s encoding).reduction.ChargeQuery) :
    normalChargeReply (prepared p s encoding) probe (nfProjection (receivePoint q).parent.val.V) =
      chargeReadClass (prepared p s encoding).reduction probe (candidate (prepared p s encoding)).val.1.charge :=
  normalized_charge_reply_is_actual_reduced_reply (prepared p s encoding) probe

/-- Exact conditional SR4Th20.1 consumer: original source support and lawful
normalization, current coordinate/source-before and actual reduced replies,
ALL ratio queries/status alternatives, ALL original character profiles/periods,
and ALL original lattice tests/native operations. No pre-distinction survival,
finished matching certificate, invented classifier or old-q transfer is input. -/
def Kres : Prop :=
  Nonempty ((prepared p s encoding).reduction.ChargeSupported (prepared p s encoding).formation
    ((prepared p s encoding).assemble (prepared p s encoding).formation.1
      (prepared p s encoding).formation.2).charge (occurrence (prepared p s encoding)).charge) ∧
  (prepared p s encoding).refinement.chargeCondition
    ((prepared p s encoding).refinement.normalizeCharge (candidate (prepared p s encoding)).val
      (candidate (prepared p s encoding)).property) ∧
  (∀ probe : (prepared p s encoding).reduction.ChargeQuery,
    normalChargeReply (prepared p s encoding) probe (nfProjection (receivePoint q).parent.val.V) =
      chargeReadClass (prepared p s encoding).reduction probe (candidate (prepared p s encoding)).val.1.charge) ∧
  (∀ (kind : Feature) (t : FeatureQuery (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q kind),
    nativeReply (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q kind t = rawReply (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q kind t) ∧
  (∀ u : RatioUse (receivePoint q),
    (Nonempty (NativeDistinction (n := nRatio) q u) ↔ Nonempty (RawDistinction (n := nRatio) q u)) ∧
    (NativeCollapse (n := nRatio) q u ↔ RawCollapse (n := nRatio) q u)) ∧
  AASC.SMCharacterSharedGuards.ResidualCompatible
    (initial := initial) (realization := realization) (characterPoint (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) ∧
  (∀ w : DiscreteRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q,
    Nonempty (NativeLift (leftLatticeRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q w) × NativeLift (rightLatticeRequest (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q w))) ∧
  (∀ w : (inventory (receivePoint q).parent.val.V).Record,
    discreteStatus (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q w = V.redCh.remaining.2.status w) ∧
  ∀ w : (AASC.SMCharacterFullProfile.sourceCore (C := C)).Record,
    characterStatus (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q w = V.redCh.remaining.1.2.status w

theorem original_same_source_residual_consumer : Kres (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q :=
  ⟨⟨originalChargeSupport (prepared p s encoding)⟩,
    (prepared p s encoding).refinement.chargeLaw (candidate (prepared p s encoding)).val
      (candidate (prepared p s encoding)).property,
    all_original_reduced_charge_queries_have_actual_readback (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q,
    all_four_actual_reader_squares_are_derived (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q,
    fun u => ⟨residual_distinction_iff_original_raw_distinction (n := nRatio) q u,
      residual_collapse_iff_all_original_raw_probes_agree (n := nRatio) q u⟩,
    AASC.SMCharacterSharedGuards.original_residual_profile_and_period_guard
      (initial := initial) (realization := realization) (characterPoint (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q),
    every_discrete_comparison_has_its_actual_native_operations (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q,
    inactive_discrete_records_keep_original_status (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q,
    inactive_character_records_keep_original_status (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q⟩

theorem residual_and_normalization_consumers_have_one_canonical_source :
    Kres (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q ∧ AASC.SMCoupledNormalization.Kparam.{v} physicalAdmission coupling
      (initial := initial) (realization := realization) q :=
  ⟨original_same_source_residual_consumer (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q,
    AASC.SMCoupledNormalization.original_coupled_parameter_no_selector_consumer
      physicalAdmission coupling (initial := initial) (realization := realization) q⟩

end Current
end AASC.SMResidualConsumer
