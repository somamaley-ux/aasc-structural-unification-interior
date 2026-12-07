import SSMOriginalKdefConjunction

/-! Actual same-candidate admitted-witness ledger and source-image charge quotient.
All original occurrence/history/authority data stay in the raw ledger. Only the
complete original response-observation quotient descends to current charge
coordinates; this is not whole-candidate Mraw equivalence or general SR4. -/
namespace AASC.SMSharedWitnessAssembly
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





/-- Raw source-image ledger: every original feature operand retains an ACTUAL
admitted occurrence, original action/extraction/history, source comparison and
product witness. No representative is chosen globally from Nonempty. -/
structure Entry where
  feature : SourceFeature (receivePoint q)
  operand : SourceOperand feature
  occurrence : OriginalOccurrence p (constructedOutput p s encoding) J a sectors product coupled A.val
    (operandUse feature operand).response

def receive (feature : SourceFeature (receivePoint q)) (operand : SourceOperand feature)
    (occurrence : OriginalOccurrence p (constructedOutput p s encoding) J a sectors product coupled A.val
      (operandUse feature operand).response) : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q := ⟨feature,operand,occurrence⟩

theorem every_original_operand_has_an_admitted_ledger_entry
    (feature : SourceFeature (receivePoint q)) (operand : SourceOperand feature) :
    ∃ entry : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q, entry.feature = feature ∧ HEq entry.operand operand := by
  have retained : Nonempty (OriginalOccurrence p (constructedOutput p s encoding) J a sectors product coupled A.val
    (operandUse feature operand).response) := (operandUse feature operand).retained
  rcases retained with ⟨w⟩
  exact ⟨receive (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q feature operand w,rfl,HEq.rfl⟩

def sourceResponse (entry : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) : RawResponse (f := d0.formation) (AASC.SMCharacterOperation.graphs o) :=
  ⟨(operandUse entry.feature entry.operand).response.index,
    (operandUse entry.feature entry.operand).response.original⟩

def sourceChargeClass (entry : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) := sourceCharge p (constructedOutput p s encoding) (sourceResponse (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry)

def assignedCoordinate (entry : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :=
  (receivePoint q).parent.val.C.val.Q.Q (responseChargeClass (receivePoint q) (operandUse entry.feature entry.operand).response)

theorem assigned_coordinate_is_actual_original_source_class (entry : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :
    assignedCoordinate (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry = (receivePoint q).parent.val.C.val.Q.Q (sourceChargeClass (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry) := rfl

def NativeReported (entry : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) : Prop :=
  boundaryReadClass p entry.occurrence.role entry.occurrence.probe entry.occurrence.entry.boundary
    ((receivePoint q).parent.val.C.val.Q.read (assignedCoordinate (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry) entry.occurrence.role entry.occurrence.probe)

theorem actual_admitted_boundary_is_reported_by_current_coordinate (entry : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :
    NativeReported (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry :=
  coordinate_reports_actual_source_result p (constructedOutput p s encoding) (receivePoint q).parent.val.C.val.Q entry.occurrence.entry

/-- ALL original comparison kinds/counterparts, including outside the finite
patch. The reported boundary is the actual same source entry's extraction. -/
def OriginalGlobalScope (entry : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) : Prop :=
  ∀ (kind : ComparisonKind) (other : OriginalObservation p J)
    (comparison : J.inputComparison kind (localProbeFrame p entry.occurrence.entry) other.frame
      entry.occurrence.admission.originalDomain other.domain)
    (probes : J.probeCorrespondence kind (localProbeFrame p entry.occurrence.entry) other.frame
      entry.occurrence.admission.originalDomain other.domain comparison),
    J.boundaryComparison kind (localProbeFrame p entry.occurrence.entry) other.frame
      entry.occurrence.admission.originalDomain other.domain comparison probes
      entry.occurrence.entry.boundary other.boundary

theorem every_ledger_entry_preserves_full_original_comparison_scope (entry : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :
    OriginalGlobalScope (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry :=
  entry.occurrence.admission.compatible

/-- This quotient identifies response classes only, not raw histories, admitted
operations, product witnesses or different physical constructions. -/
def responseSetoid : Setoid (Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) where
  r left right := sourceWitnessEq p (constructedOutput p s encoding)
    (sourceResponse (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q left) (sourceResponse (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q right)
  iseqv := ⟨fun entry role probe => (p.answerEq role probe).refl
      (originalRead p (constructedOutput p s encoding)
        (sourceResponse (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry).1
        (sourceResponse (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry).2 role probe),
    fun h role probe => (p.answerEq role probe).symm (h role probe),
    fun h k role probe => (p.answerEq role probe).trans (h role probe) (k role probe)⟩

abbrev ResponseQuotient := Quotient (responseSetoid (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q)

theorem actual_current_coordinate_kernel_is_exact_all_original_probes
    (left right : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :
    assignedCoordinate (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q left = assignedCoordinate (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q right ↔
      (responseSetoid (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q).r left right :=
  AASC.SMChargeCoordinateView.coordinate_kernel_is_exact_original_witness_identity
    (responseSource p (constructedOutput p s encoding)).chargeSite (receivePoint q).parent.val.C.val.Q
    (sourceResponse (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q left) (sourceResponse (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q right)

/-- Construct the charge receiver by actual quotient elimination, with the
well-definedness law DERIVED from full source-probe equality. -/
def coordinateReceiver : ResponseQuotient (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q → (receivePoint q).parent.val.C.val.Q.Carrier :=
  Quotient.lift (assignedCoordinate (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q)
    (fun left right same => (actual_current_coordinate_kernel_is_exact_all_original_probes
      (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q left right).mpr same)

theorem response_quotient_receiver_is_faithful : Function.Injective (coordinateReceiver (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) := by
  intro left right
  refine Quotient.inductionOn₂ left right ?_
  intro l r same
  exact Quotient.sound ((actual_current_coordinate_kernel_is_exact_all_original_probes (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q l r).mp same)

/-- Actual source image only. No unused element of Q.Carrier is declared realized. -/
def CoordinateImage := {value : (receivePoint q).parent.val.C.val.Q.Carrier // ∃ entry : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q, assignedCoordinate (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry = value}

def imageReceiver : ResponseQuotient (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q → CoordinateImage (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q :=
  Quotient.lift (fun entry : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q => ⟨assignedCoordinate (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry,⟨entry,rfl⟩⟩)
    (fun left right same => Subtype.ext
      ((actual_current_coordinate_kernel_is_exact_all_original_probes (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q left right).mpr same))

theorem image_receiver_is_same_actual_coordinate (value : ResponseQuotient (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :
    (imageReceiver (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q value).val = coordinateReceiver (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q value := by
  exact Quotient.inductionOn value (fun _ => rfl)

theorem every_original_coordinate_image_has_a_quotient_preimage (value : CoordinateImage (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :
    ∃ source : ResponseQuotient (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q, imageReceiver (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q source = value := by
  rcases value.property with ⟨entry,h⟩
  exact ⟨Quotient.mk _ entry,Subtype.ext h⟩

def quotientReply (value : ResponseQuotient (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) (role : LedgerRole) (probe : p.AD role) :=
  (receivePoint q).parent.val.C.val.Q.read (coordinateReceiver (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q value) role probe

theorem every_quotient_reply_is_the_whole_original_answer
    (entry : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) (role : LedgerRole) (probe : p.AD role) :
    quotientReply (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q (Quotient.mk _ entry) role probe =
      Quotient.mk (p.answerEq role probe)
        (originalRead p (constructedOutput p s encoding) (sourceResponse (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry).1 (sourceResponse (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry).2 role probe) :=
  coordinate_reply_is_original_whole_answer p (constructedOutput p s encoding) (receivePoint q).parent.val.C.val.Q (sourceResponse (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry) role probe

/-- BOTH actual operands and ALL original probes, with no selected witness or
pointwise-to-whole-candidate equivalence substitution. -/
theorem complete_actual_operand_coordinate_and_charge_class_kernel
    (feature feature' : SourceFeature (receivePoint q))
    (operand : SourceOperand feature) (operand' : SourceOperand feature') :
    (responseChargeClass (receivePoint q) (operandUse feature operand).response =
      responseChargeClass (receivePoint q) (operandUse feature' operand').response ↔
      sourceWitnessEq p (constructedOutput p s encoding)
        ⟨(operandUse feature operand).response.index,(operandUse feature operand).response.original⟩
        ⟨(operandUse feature' operand').response.index,(operandUse feature' operand').response.original⟩) ∧
    ((receivePoint q).parent.val.C.val.Q.Q (responseChargeClass (receivePoint q) (operandUse feature operand).response) =
      (receivePoint q).parent.val.C.val.Q.Q (responseChargeClass (receivePoint q) (operandUse feature' operand').response) ↔
      sourceWitnessEq p (constructedOutput p s encoding)
        ⟨(operandUse feature operand).response.index,(operandUse feature operand).response.original⟩
        ⟨(operandUse feature' operand').response.index,(operandUse feature' operand').response.original⟩) :=
  ⟨native_charge_equality_iff_original_full_AD p (constructedOutput p s encoding) _ _,
    AASC.SMChargeCoordinateView.coordinate_kernel_is_exact_original_witness_identity
      (responseSource p (constructedOutput p s encoding)).chargeSite (receivePoint q).parent.val.C.val.Q _ _⟩

/-- Full original witness receiving predicate on the actual source-image POINT.
The raw ledger, original admission/authority and complete comparison family are
retained. It is not general Mraw descent or source existence by a Type name. -/
def Kwit : Prop :=
  ∀ (feature : SourceFeature (receivePoint q)) (operand : SourceOperand feature),
    ∃ entry : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q, entry.feature = feature ∧ HEq entry.operand operand ∧
      NativeReported (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry ∧ OriginalGlobalScope (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry

theorem original_complete_current_point_Kwit : Kwit (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q := by
  intro feature operand
  have retained : Nonempty (OriginalOccurrence p (constructedOutput p s encoding) J a sectors product coupled A.val
    (operandUse feature operand).response) := (operandUse feature operand).retained
  rcases retained with ⟨w⟩
  let entry := receive (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q feature operand w
  exact ⟨entry,rfl,HEq.rfl,
    actual_admitted_boundary_is_reported_by_current_coordinate (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry,
    every_ledger_entry_preserves_full_original_comparison_scope (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry⟩

/-- Point charge-quotient discipline, including actual constructed receiver and
full original answer readback. No whole-candidate ∼ch/Mraw conclusion. -/
def Kquot : Prop :=
  (∀ left right : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q, assignedCoordinate (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q left = assignedCoordinate (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q right ↔
    (responseSetoid (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q).r left right) ∧
  Function.Injective (coordinateReceiver (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) ∧
  (∀ value : CoordinateImage (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q, ∃ source : ResponseQuotient (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q, imageReceiver (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q source = value) ∧
  ∀ (entry : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) (role : LedgerRole) (probe : p.AD role),
    quotientReply (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q (Quotient.mk _ entry) role probe =
      Quotient.mk (p.answerEq role probe)
        (originalRead p (constructedOutput p s encoding) (sourceResponse (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry).1 (sourceResponse (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry).2 role probe)

theorem original_complete_current_point_Kquot : Kquot (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q :=
  ⟨actual_current_coordinate_kernel_is_exact_all_original_probes (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q,
    response_quotient_receiver_is_faithful (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q,
    every_original_coordinate_image_has_a_quotient_preimage (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q,
    every_quotient_reply_is_the_whole_original_answer (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q⟩

def candidate := projectCharge (receivePoint q)

/-- Same candidate, with its actual upstream ancestors. Not separate qualified
points identified after the fact. -/
def SharedWitnessPullback : Prop :=
  AASC.SR4Ancestry.Krep (expandedQualifications p s encoding P J V a sectors product coupled dSchema (withCharacterSourceClause (withCharacterSourceClause g (CharacterSourcePreserving restriction)) (RatioSourcePreserving ratioRestriction))) (candidate (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) ∧
  AASC.SR4Ancestry.Kprod (expandedQualifications p s encoding P J V a sectors product coupled dSchema (withCharacterSourceClause (withCharacterSourceClause g (CharacterSourcePreserving restriction)) (RatioSourcePreserving ratioRestriction))) (candidate (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) ∧
  Kwit (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q ∧ Kquot (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q

theorem original_same_candidate_shared_witness_pullback : SharedWitnessPullback (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q :=
  ⟨AASC.SR4Ancestry.original_source_projection_satisfies_Krep (receivePoint q),
    AASC.SR4Ancestry.original_source_projection_satisfies_Kprod (receivePoint q),
    original_complete_current_point_Kwit (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q,original_complete_current_point_Kquot (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q⟩

def readout (entry : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :=
  (entry,candidate (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q,(receivePoint q).parent.val.V,(receivePoint q).parent.val.Z,(receivePoint q).parent.val.DefBase)

theorem raw_witness_candidate_and_whole_source_are_retained (entry : Entry (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q) :
    (readout (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry).1 = entry ∧
    (readout (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry).2.1 = candidate (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q ∧
    (readout (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry).2.2.1 = V ∧
    (readout (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry).2.2.2.1 = V.sourceZ ∧
    (readout (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q entry).2.2.2.2 = baseline := ⟨rfl,rfl,rfl,rfl,rfl⟩

variable (residualRestriction : AASC.SMResidualContinuation.ResidualRestriction p s encoding P J dSchema)

theorem same_candidate_witness_pullback_and_original_Kdef
    (sourceLaw : AASC.SMResidualContinuation.ResidualSourcePreserving residualRestriction baseline) :
    SharedWitnessPullback (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q ∧ AASC.SMOriginalKdef.Kdef (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction :=
  ⟨original_same_candidate_shared_witness_pullback (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q,
    AASC.SMOriginalKdef.original_four_clause_Kdef_consumer (physicalAdmission := physicalAdmission) (coupling := coupling) (initial := initial) (realization := realization) q residualRestriction sourceLaw⟩
end Current
end AASC.SMSharedWitnessAssembly
