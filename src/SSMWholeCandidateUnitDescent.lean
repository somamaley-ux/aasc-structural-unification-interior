import SSMOriginalA4RetainedWitness

/-! Whole-candidate UNIT-DESCRIPTION decoding on the actual source.
The primed object is557's displayed candidate, with the same physical parent.
The inverse is computed; no covariance/skin/full-candidate equivalence is input.
Exact equality is decode(display)=original, NOT equality of raw displays,
qualification of a new physical point, generalMraw descent or unrestrictedKnorm.
All source guard results, including failure, retain their original value. -/
namespace AASC.SMWholeUnit
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMChargeNormalization AASC.SMAbelianAction AASC.SMAuthoritativeRatio
  AASC.SMAuthoritativeNormalization AASC.SMResidualRatio AASC.SMSourceChargeInput
  AASC.SMA4Origin AASC.SMA4Retention
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe v
variable {I : Type} {D : I} {y : OriginalYD I D}
  {site : ChargeWitnessSite y} {m : SourceModules y} {g : OriginalQualifications m}

/-- Restore the ENTIRE original coordinate object, including Q/read functions.
Only the final readback field is a Prop, so proof irrelevance loses no data. -/
theorem whole_coordinate_inverse_roundtrip (Q : ChargeCoordinate site)
    [Monoid Q.Carrier] (u : Units Q.Carrier) :
    @rescaleCoordinate _ _ _ _ (rescaleCoordinate Q u) (inferInstanceAs (Monoid Q.Carrier)) u⁻¹ = Q := by
  cases Q with
  | mk K q read readback =>
    dsimp only [rescaleCoordinate]
    congr 1
    · funext c
      exact unit_inverse_decode u (q c)
    · funext x role probe
      change read (u.inv * (u.val * x)) role probe = read x role probe
      rw [unit_inverse_decode u x]

variable (physical : RepresentationPoint m g)

/-- Actual inverse of the557 top-level displayed Q. The complete physical
parent and every other field are preserved, not rebuilt or requalified. -/
def decodeDisplay [coordinateMonoid : Monoid physical.parent.val.C.val.Q.Carrier]
    (u : Units physical.parent.val.C.val.Q.Carrier) : ChargeData m :=
  let shown := rescaledNativeCandidate physical u
  letI : Monoid shown.C.Q.Carrier := inferInstanceAs (Monoid physical.parent.val.C.val.Q.Carrier)
  { shown with C := { shown.C with Q := rescaleCoordinate shown.C.Q u⁻¹ } }

theorem decoding_restores_entire_original_candidate
    [coordinateMonoid : Monoid physical.parent.val.C.val.Q.Carrier]
    (u : Units physical.parent.val.C.val.Q.Carrier) :
    decodeDisplay physical u = projectCharge physical := by
  change { projectCharge physical with C := { (projectCharge physical).C with
    Q := @rescaleCoordinate _ _ _ _ (rescaleCoordinate physical.parent.val.C.val.Q u)
      (inferInstanceAs (Monoid physical.parent.val.C.val.Q.Carrier)) u⁻¹ } } = projectCharge physical
  rw [whole_coordinate_inverse_roundtrip]
  rfl

def decodedSourcePair [coordinateMonoid : Monoid physical.parent.val.C.val.Q.Carrier]
    (u : Units physical.parent.val.C.val.Q.Carrier)
    (coupling : physical.parent.val.C.val.Q.Carrier) :
    ChargeData m × physical.parent.val.C.val.Q.Carrier :=
  (decodeDisplay physical u,rescaleCoupling u coupling * u.val)

theorem decoding_restores_entire_candidate_and_coupling
    [coordinateMonoid : Monoid physical.parent.val.C.val.Q.Carrier]
    (u : Units physical.parent.val.C.val.Q.Carrier)
    (coupling : physical.parent.val.C.val.Q.Carrier) :
    decodedSourcePair physical u coupling = (projectCharge physical,coupling) :=
  Prod.ext (decoding_restores_entire_original_candidate physical u)
    (decode_rescaled_coupling u coupling)

/-- Arbitrary ORIGINAL whole-candidate/joint observer, interpreted by this
computed inverse. Sort-polymorphism includes Type-valued domains and receipts.
This does not assert an independently supplied primed prescription is our map. -/
theorem every_original_whole_observer_is_preserved
    [coordinateMonoid : Monoid physical.parent.val.C.val.Q.Carrier]
    (u : Units physical.parent.val.C.val.Q.Carrier)
    (coupling : physical.parent.val.C.val.Q.Carrier)
    {A : Sort v} (observe : ChargeData m × physical.parent.val.C.val.Q.Carrier → A) :
    observe (decodedSourcePair physical u coupling) = observe (projectCharge physical,coupling) :=
  congrArg observe (decoding_restores_entire_candidate_and_coupling physical u coupling)

theorem every_original_domain_or_status_is_preserved
    [coordinateMonoid : Monoid physical.parent.val.C.val.Q.Carrier]
    (u : Units physical.parent.val.C.val.Q.Carrier)
    (coupling : physical.parent.val.C.val.Q.Carrier)
    (condition : ChargeData m × physical.parent.val.C.val.Q.Carrier → Prop) :
    condition (decodedSourcePair physical u coupling) ↔ condition (projectCharge physical,coupling) := by
  rw [decoding_restores_entire_candidate_and_coupling]

/-- Coordinate readback on the raw display is unchanged after its ACTUAL inverse
reader. This is the original full source witness family, not selected tests. -/
theorem displayed_reply_is_original_reply
    [coordinateMonoid : Monoid physical.parent.val.C.val.Q.Carrier]
    (u : Units physical.parent.val.C.val.Q.Carrier)
    (c : ChargeClass m.chargeSite) (role : LedgerRole) (probe : m.chargeSite.Query role) :
    (rescaledNativeCandidate physical u).C.Q.read
      ((rescaledNativeCandidate physical u).C.Q.Q c) role probe =
      (projectCharge physical).C.Q.read ((projectCharge physical).C.Q.Q c) role probe :=
  (rescaled_coordinate_preserves_original_charge_reply physical.parent.val.C.val.Q u c role probe).trans
    (physical.parent.val.C.val.Q.readback c role probe).symm

/-- A constructed sufficient UNIT preservation leg. It is not defined as the
full original candidate equivalence relation and does not classify raw points. -/
structure WholeUnitLeg [coordinateMonoid : Monoid physical.parent.val.C.val.Q.Carrier]
    (coupling : physical.parent.val.C.val.Q.Carrier)
    (u w : Units physical.parent.val.C.val.Q.Carrier) : Type where
  sameParents : (rescaledNativeCandidate physical u).parentRepresentation = representationData physical ∧
    (rescaledNativeCandidate physical w).parentRepresentation = representationData physical
  wholeDecoded : decodedSourcePair physical u coupling = decodedSourcePair physical w coupling
  originalProbeAgreement : ∀ (c : ChargeClass m.chargeSite) (role : LedgerRole) (probe : m.chargeSite.Query role),
    (rescaledNativeCandidate physical u).C.Q.read ((rescaledNativeCandidate physical u).C.Q.Q c) role probe =
    (rescaledNativeCandidate physical w).C.Q.read ((rescaledNativeCandidate physical w).C.Q.Q c) role probe
  combinedResponse : ∀ c : ChargeClass m.chargeSite,
    rescaleCoupling u coupling * (show physical.parent.val.C.val.Q.Carrier from (rescaledNativeCandidate physical u).C.Q.Q c) =
    rescaleCoupling w coupling * (show physical.parent.val.C.val.Q.Carrier from (rescaledNativeCandidate physical w).C.Q.Q c)

section ActualSource
variable {d : OriginalPreparation y} {R : ResponseGraphs d.particles}
  (p : Programme R d.formation) (out : OriginalOutput p) (J : OriginalSourceRelations p)
  (a : OriginalModuleInputs (source (sourcePreparation d p out)))
  (sectors : a.SectorLedger) (product : a.ProductStatus sectors) (coupled : a.CoupledLedger sectors)
  {P : OriginalProgramme (sourcePreparation d p out)} {Z : Type}
  {S : OriginalRedChSignature (sourcePreparation d p out) P}
  {o : OtherResidualCarriers (sourcePreparation d p out) Z}
  {V : OriginalFullV (sourcePreparation d p out) Z (sourceCarriers S o)}
  {A : {A : a.Algebra // a.algebraQualified A}} {baseline : a.DefBase}
  {n : OriginalNativeProgramme V (sourceInputs p out J a sectors product coupled)
    (sourceCore p out J a sectors product coupled V A baseline)}
  {g : OriginalQualifications (modules V (sourceInputs p out J a sectors product coupled))}
  (rest : OriginalChargeRest (modules V (sourceInputs p out J a sectors product coupled)).chargeSite)
  [Monoid rest.Q.Carrier] (baseCoupling : rest.Q.Carrier)

/-- The INPUT here is the ACTUAL already-installed573 token, not a new full
skin/covariance certificate. Whole-candidate recovery is derived from units. -/
def actual_token_gives_whole_unit_leg
    (q : QualifiedSource (g := g) rest baseCoupling (programme n))
    (u w : Description rest.Q)
    (token : (receivePoint q).parent.val.C.val.normalizationSkin u w) :
    WholeUnitLeg (coordinateMonoid := inferInstanceAs (Monoid rest.Q.Carrier)) (receivePoint q) baseCoupling u w := by
  letI : Monoid (receivePoint q).parent.val.C.val.Q.Carrier := inferInstanceAs (Monoid rest.Q.Carrier)
  exact {
    sameParents := ⟨(rescaled_native_keeps_original_S3_and_S2 (receivePoint q) u).1,
      (rescaled_native_keeps_original_S3_and_S2 (receivePoint q) w).1⟩
    wholeDecoded := (decoding_restores_entire_candidate_and_coupling (coordinateMonoid := inferInstanceAs (Monoid rest.Q.Carrier)) (receivePoint q) u baseCoupling).trans
      (decoding_restores_entire_candidate_and_coupling (coordinateMonoid := inferInstanceAs (Monoid rest.Q.Carrier)) (receivePoint q) w baseCoupling).symm
    originalProbeAgreement := by
      intro c role probe
      exact authoritative_skin_eliminates_to_original_probe_agreement rest baseCoupling (programme n) q u w token c role probe
    combinedResponse := by
      intro c
      exact authoritative_skin_eliminates_to_combined_response rest baseCoupling (programme n) q u w token c }

/-- Construct the original token AND whole unit leg without a finished
normalization/equivalence/qualification premise or a chosen physical charge. -/
def construct_actual_source_unit_leg
    (q : QualifiedSource (g := g) rest baseCoupling (programme n)) (u w : Description rest.Q) :
    ((receivePoint q).parent.val.C.val.normalizationSkin u w) ×
      WholeUnitLeg (coordinateMonoid := inferInstanceAs (Monoid rest.Q.Carrier)) (receivePoint q) baseCoupling u w :=
  let token := authoritative_normalization_slot_is_source_defined rest baseCoupling (programme n) q u w
  ⟨token,actual_token_gives_whole_unit_leg p out J a sectors product coupled rest baseCoupling q u w token⟩

/-- Quotient ONLY of this actual source-owned UNIT-DESCRIPTION orbit.
General candidate Mraw and non-unit changes are not identified with it. -/
def actual_source_unit_setoid
    (q : QualifiedSource (g := g) rest baseCoupling (programme n)) : Setoid (Description rest.Q) where
  r := fun u w => Nonempty ((receivePoint q).parent.val.C.val.normalizationSkin u w)
  iseqv := {
    refl := fun u => ⟨authoritative_normalization_slot_is_source_defined rest baseCoupling (programme n) q u u⟩
    symm := by
      intro u w _
      exact ⟨authoritative_normalization_slot_is_source_defined rest baseCoupling (programme n) q w u⟩
    trans := by
      intro u w z _ _
      exact ⟨authoritative_normalization_slot_is_source_defined rest baseCoupling (programme n) q u z⟩ }

/-- ALL original whole candidate/coupling observers descend along the actual
installed unit relation, by the COMPUTED full inverse, not a supplied square. -/
def descend_original_whole_observer
    (q : QualifiedSource (g := g) rest baseCoupling (programme n))
    {B : Sort v}
    (observe : ChargeData (modules V (sourceInputs p out J a sectors product coupled)) × rest.Q.Carrier → B) :
    Quotient (actual_source_unit_setoid p out J a sectors product coupled rest baseCoupling q) → B :=
  letI : Monoid (receivePoint q).parent.val.C.val.Q.Carrier := inferInstanceAs (Monoid rest.Q.Carrier)
  Quotient.lift (fun u => observe (decodedSourcePair (coordinateMonoid := inferInstanceAs (Monoid rest.Q.Carrier)) (receivePoint q) u baseCoupling)) (by
    intro u w equivalent
    rcases equivalent with ⟨token⟩
    exact congrArg observe (actual_token_gives_whole_unit_leg p out J a sectors product coupled rest baseCoupling q u w token).wholeDecoded)

theorem descended_whole_observer_reads_same_original_source
    (q : QualifiedSource (g := g) rest baseCoupling (programme n))
    {B : Sort v}
    (observe : ChargeData (modules V (sourceInputs p out J a sectors product coupled)) × rest.Q.Carrier → B)
    (u : Description rest.Q) :
    descend_original_whole_observer p out J a sectors product coupled rest baseCoupling q observe
      (Quotient.mk _ u) = observe (projectCharge (receivePoint q),baseCoupling) :=
  every_original_whole_observer_is_preserved (coordinateMonoid := inferInstanceAs (Monoid rest.Q.Carrier)) (receivePoint q) u baseCoupling observe

/-- Same actual576 admission occurrence, original comparison authority and
boundary receipt in EVERY displayed unit. No new physical use/q is generated. -/
theorem actual_source_admission_survives_every_unit_description
    (q : QualifiedSource (g := g) rest baseCoupling (programme n))
    (feature : SourceFeature (receivePoint q)) (operand : SourceOperand feature) :
    letI : Monoid (receivePoint q).parent.val.C.val.Q.Carrier := inferInstanceAs (Monoid rest.Q.Carrier)
    ∃ occurrence : OriginalOccurrence p out J a sectors product coupled A.val
      (operandUse feature operand).response,
      (∀ u : Description rest.Q,
        boundaryReadClass p occurrence.role occurrence.probe occurrence.entry.boundary
          ((rescaledNativeCandidate (receivePoint q) u).C.Q.read
            ((rescaledNativeCandidate (receivePoint q) u).C.Q.Q
              (responseChargeClass (receivePoint q) (operandUse feature operand).response)) occurrence.role occurrence.probe)) ∧
      ∀ (kind : ComparisonKind) (other : OriginalObservation p J)
        (comparison : J.inputComparison kind (localProbeFrame p occurrence.entry) other.frame
          occurrence.admission.originalDomain other.domain)
        (probes : J.probeCorrespondence kind (localProbeFrame p occurrence.entry) other.frame
          occurrence.admission.originalDomain other.domain comparison),
        J.boundaryComparison kind (localProbeFrame p occurrence.entry) other.frame
          occurrence.admission.originalDomain other.domain comparison probes occurrence.entry.boundary other.boundary := by
  letI : Monoid (receivePoint q).parent.val.C.val.Q.Carrier := inferInstanceAs (Monoid rest.Q.Carrier)
  rcases every_actual_operand_retains_full_source_comparison_scope p out J a sectors product coupled
    rest baseCoupling q feature operand with ⟨occurrence,support,compatible⟩
  refine ⟨occurrence,?_,compatible⟩
  intro u
  rw [displayed_reply_is_original_reply (coordinateMonoid := inferInstanceAs (Monoid rest.Q.Carrier)) (receivePoint q) u]
  exact support

/-- EVERY original ratio application/query, not the selected572 dispatcher. -/
theorem actual_source_ratio_application_reply_unit_invariant
    (q : QualifiedSource (g := g) rest baseCoupling (programme n)) (u w : Description rest.Q)
    {k : (programme n).Probe} (application : SourceApplication (programme n) k)
    (role : LedgerRole) (probe : (modules V (sourceInputs p out J a sectors product coupled)).chargeSite.Query role) :
    (displayedQ rest.Q u).read ((displayedQ rest.Q u).Q
      (chargeClass _ ⟨(programme n).outputIndex k,sourceOutput application⟩)) role probe =
    (displayedQ rest.Q w).read ((displayedQ rest.Q w).Q
      (chargeClass _ ⟨(programme n).outputIndex k,sourceOutput application⟩)) role probe :=
  (actual_ratio_output_readback_survives_normalization rest baseCoupling (programme n) q u application role probe).trans
    (actual_ratio_output_readback_survives_normalization rest baseCoupling (programme n) q w application role probe).symm

/-- Original detected failure-to-identify stays detected; unit presentation
cannot repair a failed source comparison or create a new source witness. -/
theorem actual_original_ratio_detection_cannot_be_erased_by_units
    (q : QualifiedSource (g := g) rest baseCoupling (programme n)) (u : Description rest.Q)
    (witness : OriginalRatioWitness (programme n)) :
    (displayedQ rest.Q u).read ((displayedQ rest.Q u).Q
      (chargeClass _ ⟨(programme n).outputIndex witness.probe,sourceOutput witness.actual⟩)) witness.role witness.query ≠
    (displayedQ rest.Q u).read ((displayedQ rest.Q u).Q
      (chargeClass _ ⟨(programme n).outputIndex witness.probe,sourceOutput witness.varied⟩)) witness.role witness.query := by
  rw [actual_ratio_output_readback_survives_normalization rest baseCoupling (programme n) q u witness.actual,
    actual_ratio_output_readback_survives_normalization rest baseCoupling (programme n) q u witness.varied]
  intro same
  exact witness.detected (Quotient.exact same)

end ActualSource
end AASC.SMWholeUnit
