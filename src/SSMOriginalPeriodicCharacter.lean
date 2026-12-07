import SSMWholeCandidateUnitDescent

/-! Original PSM4 periodic-character source -> actual native character receiver.
The supplied parameter presentation, original partial composition/identity and
periodic quotient are the ORIGINAL source representation, under PSM4 11.1's
explicit hypotheses. No theorem infers that provenance from a free Type name.
Every source and native output is computed by its actual licensed operation.
The original full source character laws are inputs; native character laws,
all-lift compatibility, quotient readout and authoritative use binding are proved.
No global circle/group/topology, selected lift, coarse-charge action, general
Mraw descent, independent-role or unconditional periodic occupation is asserted.
-/
namespace AASC.SMPeriodicCharacter
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment AASC.SMAbelianAction
  AASC.SMChargeNeutral AASC.SMAuthoritativeRatio AASC.SMAuthoritativeNormalization
  AASC.SMPreparedSource AASC.SMResidualRatio AASC.SMSourceChargeInput
  AASC.SMA4Origin AASC.SMA4Retention
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {m : SourceModules y} {c : ResponseCore m}

/-- Whole ORIGINAL admitted parameter presentation and partial character
composition, fixed before response tests. Composition is source syntax/authority,
never defined by successful output equality. Physical action domains stay partial.
No total group operation or global angular coordinate is required. -/
structure CharacterProgramme (c : ResponseCore m) where
  actions : ChargeActions c
  input : CoreUse c
  Parameter : Type
  action : Parameter → actions.Action
  admission : ∀ t, actions.originalAdmission (action t)
  Compose : Parameter → Parameter → Parameter → Type
  identity : Parameter

variable {f : CharacterProgramme c}

/-- ALL actual original admitted phase applications, with their domain/history
receipts. This is not a freely chosen subset or an outcome-selected family. -/
structure PhaseApplication (f : CharacterProgramme c) where
  parameter : f.Parameter
  domain : f.actions.SourceDomain (f.action parameter)
    f.input.response.index f.input.response.original

def phaseRequest (a : PhaseApplication f) : SingleRequest f.actions :=
  ⟨f.input,f.action a.parameter,f.admission a.parameter,a.domain⟩

def sourcePhase (a : PhaseApplication f) := sourceAfter (phaseRequest a)

def sourcePhaseReply (a : PhaseApplication f) (r : LedgerRole) (q : m.chargeSite.Query r) :=
  sourceAfterReply (phaseRequest a) r q

def nativePhaseReply {a : PhaseApplication f} (n : SingleLift (phaseRequest a))
    (r : LedgerRole) (q : m.chargeSite.Query r) := nativeAfterReply n r q

/-- Receive the ACTUAL original periodic application quotient, whole period
comparison witnesses and actual witnessed period presentation. These are source
data at the original theorem's antecedent, not a relation manufactured here.
Application histories/domains remain in the carrier; bare parameter equality
does not identify different applications. A datum is received only when claimed.
-/
structure OriginalPeriodPresentation (f : CharacterProgramme c) where
  applicationEq : Setoid (PhaseApplication f)
  PeriodComparison : PhaseApplication f → PhaseApplication f → Type
  comparisonClass : ∀ a b, PeriodComparison a b → applicationEq.r a b
  periodLeft : PhaseApplication f
  periodRight : PhaseApplication f
  periodWitness : PeriodComparison periodLeft periodRight

/-- One ORIGINAL partial composition: first b, then a, and its actual direct
composite. No opposite-order domain and no invented intermediate alpha/CoreUse.
-/
structure CompositionRequest (f : CharacterProgramme c) where
  first : f.Parameter
  second : f.Parameter
  direct : f.Parameter
  composition : f.Compose second first direct
  firstDomain : f.actions.SourceDomain (f.action first)
    f.input.response.index f.input.response.original
  secondDomain : f.actions.SourceDomain (f.action second) f.input.response.index
    (f.actions.sourceAct (f.action first) f.input.response.index
      f.input.response.original firstDomain)
  directDomain : f.actions.SourceDomain (f.action direct)
    f.input.response.index f.input.response.original

def sourceSequential (a : CompositionRequest f) :=
  f.actions.sourceAct (f.action a.second) f.input.response.index
    (f.actions.sourceAct (f.action a.first) f.input.response.index
      f.input.response.original a.firstDomain) a.secondDomain

def directRequest (a : CompositionRequest f) : SingleRequest f.actions :=
  ⟨f.input,f.action a.direct,f.admission a.direct,a.directDomain⟩

structure CompositionLift (a : CompositionRequest f) where
  firstDomain : f.actions.NativeDomain (f.action a.first)
    f.input.response.index f.input.response.realized
  secondDomain : f.actions.NativeDomain (f.action a.second) f.input.response.index
    (f.actions.nativeAct (f.action a.first) f.input.response.index
      f.input.response.realized firstDomain)
  direct : SingleLift (directRequest a)

def nativeSequential {a : CompositionRequest f} (n : CompositionLift a) :=
  f.actions.nativeAct (f.action a.second) f.input.response.index
    (f.actions.nativeAct (f.action a.first) f.input.response.index
      f.input.response.realized n.firstDomain) n.secondDomain

theorem every_original_composition_has_native_lift (a : CompositionRequest f) :
    Nonempty (CompositionLift a) := by
  have initial := original_input_has_witness_comparison f.input
  cases f.actions.domainLift (f.action a.first) (f.admission a.first)
      f.input.response.index f.input.response.original f.input.response.realized initial a.firstDomain with
  | intro first =>
    have afterFirst := f.actions.actionSquare (f.action a.first) (f.admission a.first)
      f.input.response.index f.input.response.original f.input.response.realized initial a.firstDomain first
    cases f.actions.domainLift (f.action a.second) (f.admission a.second)
        f.input.response.index
        (f.actions.sourceAct (f.action a.first) f.input.response.index f.input.response.original a.firstDomain)
        (f.actions.nativeAct (f.action a.first) f.input.response.index f.input.response.realized first)
        afterFirst a.secondDomain with
    | intro second =>
      cases every_original_single_request_has_native_lift (directRequest a) with
      | intro direct => exact ⟨⟨first,second,direct⟩⟩

theorem sequential_action_square {a : CompositionRequest f} (n : CompositionLift a) :
    WitnessComparison c f.input.response.index (sourceSequential a) (nativeSequential n) :=
  f.actions.actionSquare (f.action a.second) (f.admission a.second) f.input.response.index
    (f.actions.sourceAct (f.action a.first) f.input.response.index f.input.response.original a.firstDomain)
    (f.actions.nativeAct (f.action a.first) f.input.response.index f.input.response.realized n.firstDomain)
    (f.actions.actionSquare (f.action a.first) (f.admission a.first) f.input.response.index
      f.input.response.original f.input.response.realized
      (original_input_has_witness_comparison f.input) a.firstDomain n.firstDomain)
    a.secondDomain n.secondDomain

structure RawCharacterDatum (c : ResponseCore m) where
  programme : CharacterProgramme c
  periodicPresentation : OriginalPeriodPresentation programme

variable (data : RawCharacterDatum c)

/-- Original source READOUT laws projected from the qualified source object. The full original W_R/answerEq
family is unchanged. Original character/Abelian, composition, identity and
periodic-quotient laws are received at their ORIGINAL source hypotheses.
No native V, native readout, desired receiving square or Kchar is a field. -/
structure SourceCharacterReadoutLaws : Prop where
  abelian : SourceAbResp data.programme.actions (inputCharge data.programme.input)
  periodic : ∀ a b : PhaseApplication data.programme,
    data.periodicPresentation.applicationEq.r a b → ∀ r q,
    (m.chargeSite.answerEq r q).r (sourcePhaseReply a r q) (sourcePhaseReply b r q)
  identity : ∀ (a : PhaseApplication data.programme),
    a.parameter = data.programme.identity → ∀ r q,
    (m.chargeSite.answerEq r q).r (sourcePhaseReply a r q)
      (sourceBeforeReply (phaseRequest a) r q)
  composition : ∀ a : CompositionRequest data.programme, ∀ r q,
    (m.chargeSite.answerEq r q).r
      (m.responseSource.W_R data.programme.input.response.index (sourceSequential a) r q)
      (sourceAfterReply (directRequest a) r q)

structure NativeCharacterReadoutLaws : Prop where
  abelian : NativeAbResp data.programme.actions (inputCharge data.programme.input)
  periodic : ∀ a b : PhaseApplication data.programme,
    data.periodicPresentation.applicationEq.r a b →
    ∀ (na : SingleLift (phaseRequest a)) (nb : SingleLift (phaseRequest b)), ∀ r q,
    (m.chargeSite.answerEq r q).r (nativePhaseReply na r q) (nativePhaseReply nb r q)
  identity : ∀ (a : PhaseApplication data.programme),
    a.parameter = data.programme.identity → ∀ na : SingleLift (phaseRequest a), ∀ r q,
    (m.chargeSite.answerEq r q).r (nativePhaseReply na r q)
      (nativeBeforeReply (phaseRequest a) r q)
  composition : ∀ a : CompositionRequest data.programme, ∀ n : CompositionLift a, ∀ r q,
    (m.chargeSite.answerEq r q).r
      (m.algebraRead c.A.val data.programme.input.response.index (nativeSequential n) r q)
      (nativeAfterReply n.direct r q)

theorem source_character_derives_all_native_character_laws
    (h : SourceCharacterReadoutLaws data) : NativeCharacterReadoutLaws data := by
  refine ⟨original_source_erasure_derives_native_AbResp _ h.abelian,?_,?_,?_⟩
  · intro a b related na nb r q
    exact (m.chargeSite.answerEq r q).trans
      ((m.chargeSite.answerEq r q).symm (single_action_witness_square na r q))
      ((m.chargeSite.answerEq r q).trans (h.periodic a b related r q)
        (single_action_witness_square nb r q))
  · intro a identity na r q
    exact (m.chargeSite.answerEq r q).trans
      ((m.chargeSite.answerEq r q).symm (single_action_witness_square na r q))
      ((m.chargeSite.answerEq r q).trans (h.identity a identity r q)
        (original_input_has_witness_comparison data.programme.input r q))
  · intro a n r q
    exact (m.chargeSite.answerEq r q).trans
      ((m.chargeSite.answerEq r q).symm (sequential_action_square n r q))
      ((m.chargeSite.answerEq r q).trans (h.composition a r q)
        (single_action_witness_square n.direct r q))

theorem all_native_character_readout_laws_reflect_source_readouts
    (h : NativeCharacterReadoutLaws data) : SourceCharacterReadoutLaws data := by
  refine ⟨native_AbResp_reflects_original_source_erasure _ h.abelian,?_,?_,?_⟩
  · intro a b related r q
    cases every_original_single_request_has_native_lift (phaseRequest a) with
    | intro na =>
      cases every_original_single_request_has_native_lift (phaseRequest b) with
      | intro nb =>
        exact (m.chargeSite.answerEq r q).trans (single_action_witness_square na r q)
          ((m.chargeSite.answerEq r q).trans (h.periodic a b related na nb r q)
            ((m.chargeSite.answerEq r q).symm (single_action_witness_square nb r q)))
  · intro a identity r q
    cases every_original_single_request_has_native_lift (phaseRequest a) with
    | intro na =>
      exact (m.chargeSite.answerEq r q).trans (single_action_witness_square na r q)
        ((m.chargeSite.answerEq r q).trans (h.identity a identity na r q)
          ((m.chargeSite.answerEq r q).symm
            (original_input_has_witness_comparison data.programme.input r q)))
  · intro a r q
    cases every_original_composition_has_native_lift a with
    | intro n =>
      exact (m.chargeSite.answerEq r q).trans (sequential_action_square n r q)
        ((m.chargeSite.answerEq r q).trans (h.composition a n r q)
          ((m.chargeSite.answerEq r q).symm (single_action_witness_square n.direct r q)))

theorem source_native_character_readout_laws_are_equivalent :
    SourceCharacterReadoutLaws data ↔ NativeCharacterReadoutLaws data :=
  ⟨source_character_derives_all_native_character_laws data,
    all_native_character_readout_laws_reflect_source_readouts data⟩

/-- A generic READOUT view only. Its four laws do not certify genuine
periodicity, and it MUST NOT be used as the original qualified witness carrier.
It is a projection of the independently received original source output below. -/
structure CharacterReadoutView (c : ResponseCore m) where
  data : RawCharacterDatum c
  sourceLaw : SourceCharacterReadoutLaws data

/-- The FIXED actual qualified periodic-character OUTPUT of the original PSM4
source theorem, before C/q. Witness is the WHOLE original source carrier, with
all original representation/period/composition/origin/qualification data.
It is RECEIVED at that original conditional source boundary, not constructed
from RawCharacterDatum, SourceCharacterReadoutLaws, a chosen setoid or a flag.
The view is its complete ORIGINAL source programme/parameter/application/domain
and comparison projection, never a selected successful subset. These exact
source projections and raw source laws are original inputs; they contain no
native character, Q, receiving square or Kchar conclusion. The generic Lean
interface alone does not establish that an arbitrary chosen Witness has this
original interpretation or that such a source output exists unconditionally.
-/
structure OriginalCharacterSource (c : ResponseCore m) where
  Witness : Type
  sourceView : Witness → RawCharacterDatum c
  sourceLaw : ∀ w, SourceCharacterReadoutLaws (sourceView w)

abbrev NativeOccurrence (data : RawCharacterDatum c) :=
  Σ a : PhaseApplication data.programme, SingleLift (phaseRequest a)

abbrev ResponseProfile := (r : LedgerRole) → (q : m.chargeSite.Query r) →
  Quotient (m.chargeSite.answerEq r q)

def sourceProfile (a : PhaseApplication data.programme) : ResponseProfile (m := m) :=
  fun r q => Quotient.mk _ (sourcePhaseReply a r q)

def nativeProfile (a : NativeOccurrence data) : ResponseProfile (m := m) :=
  fun r q => Quotient.mk _ (nativePhaseReply a.2 r q)

def nativePeriodSetoid : Setoid (NativeOccurrence data) where
  r := fun a b => data.periodicPresentation.applicationEq.r a.1 b.1
  iseqv := ⟨fun a => data.periodicPresentation.applicationEq.refl a.1,
    fun h => data.periodicPresentation.applicationEq.symm h,
    fun h k => data.periodicPresentation.applicationEq.trans h k⟩

def periodProjection : Quotient (nativePeriodSetoid data) →
    Quotient data.periodicPresentation.applicationEq :=
  Quotient.lift (fun a => Quotient.mk _ a.1) (fun _ _ h => Quotient.sound h)

theorem native_period_projection_covers_every_original_application_class :
    Function.Surjective (periodProjection data) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  cases every_original_single_request_has_native_lift (phaseRequest a) with
  | intro n => exact ⟨Quotient.mk _ ⟨a,n⟩,rfl⟩

def sourceQuotientReadout (h : SourceCharacterReadoutLaws data) :
    Quotient data.periodicPresentation.applicationEq → ResponseProfile (m := m) :=
  Quotient.lift (sourceProfile data) (by
    intro a b related
    funext r q
    exact Quotient.sound (h.periodic a b related r q))

def nativeQuotientReadout (h : SourceCharacterReadoutLaws data) :
    Quotient (nativePeriodSetoid data) → ResponseProfile (m := m) :=
  Quotient.lift (nativeProfile data) (by
    intro a b related
    funext r q
    exact Quotient.sound ((source_character_derives_all_native_character_laws data h).periodic
      a.1 b.1 related a.2 b.2 r q))

theorem actual_native_profile_is_original_source_profile (a : NativeOccurrence data) :
    nativeProfile data a = sourceProfile data a.1 := by
  funext r q
  exact (Quotient.sound (single_action_witness_square a.2 r q)).symm

theorem actual_periodic_quotient_readout_square (h : SourceCharacterReadoutLaws data)
    (a : Quotient (nativePeriodSetoid data)) :
    nativeQuotientReadout data h a = sourceQuotientReadout data h (periodProjection data a) := by
  refine Quotient.inductionOn a ?_
  exact actual_native_profile_is_original_source_profile data

theorem every_native_lift_of_same_source_application_has_same_readout
    (a : PhaseApplication data.programme) (n k : SingleLift (phaseRequest a)) :
    nativeProfile data ⟨a,n⟩ = nativeProfile data ⟨a,k⟩ :=
  (actual_native_profile_is_original_source_profile data ⟨a,n⟩).trans
    (actual_native_profile_is_original_source_profile data ⟨a,k⟩).symm

theorem actual_original_period_witness_has_native_quotient_readout (h : SourceCharacterReadoutLaws data)
    (left : SingleLift (phaseRequest data.periodicPresentation.periodLeft))
    (right : SingleLift (phaseRequest data.periodicPresentation.periodRight)) :
    nativeProfile data ⟨data.periodicPresentation.periodLeft,left⟩ =
      nativeProfile data ⟨data.periodicPresentation.periodRight,right⟩ := by
  funext r q
  exact Quotient.sound ((source_character_derives_all_native_character_laws data h).periodic _ _
    (data.periodicPresentation.comparisonClass _ _ data.periodicPresentation.periodWitness) left right r q)

theorem actual_native_period_violation_refutes_this_source_datum
    (a b : PhaseApplication data.programme) (related : data.periodicPresentation.applicationEq.r a b)
    (na : SingleLift (phaseRequest a)) (nb : SingleLift (phaseRequest b))
    (r : LedgerRole) (q : m.chargeSite.Query r)
    (violation : ¬ (m.chargeSite.answerEq r q).r (nativePhaseReply na r q) (nativePhaseReply nb r q)) :
    ¬ SourceCharacterReadoutLaws data :=
  fun h => violation ((source_character_derives_all_native_character_laws data h).periodic a b related na nb r q)

/-- Canonical image of the FIXED original qualified source OUTPUT. The whole
original witness is retained, NOT reconstructed from the weaker readout view. -/
def sourceCharacterImage (src : OriginalCharacterSource c)
    (charge : ChargeClass m.chargeSite) : Type :=
  {w : src.Witness // inputCharge (src.sourceView w).programme.input = charge}

abbrev characterRest (src : OriginalCharacterSource c) (rest : OriginalChargeRest m.chargeSite) :
    OriginalChargeRest m.chargeSite := {rest with U1Like := sourceCharacterImage src}

section Authoritative
variable {g : OriginalQualifications m} {s : SourceRatioProgramme c}
  {rest : OriginalChargeRest m.chargeSite} {src : OriginalCharacterSource c}
  (q : OriginalSourceQualification g (characterRest src rest) s)

def actualOriginalWitness (u : CharacterUse (receivePoint q)) : src.Witness := u.witnessed.val

def actualDatum (u : CharacterUse (receivePoint q)) : CharacterReadoutView c :=
  ⟨src.sourceView (actualOriginalWitness q u),src.sourceLaw (actualOriginalWitness q u)⟩

theorem authoritative_character_is_entire_original_source_image :
    (projectCharge (receivePoint q)).Char = sourceCharacterImage src := rfl

theorem actual_character_inner_source_has_original_outer_charge (u : CharacterUse (receivePoint q)) :
    inputCharge (actualDatum q u).data.programme.input =
      responseChargeClass (receivePoint q) u.source.response := u.witnessed.property

theorem every_authoritative_character_derives_native_readout_laws (u : CharacterUse (receivePoint q)) :
    NativeCharacterReadoutLaws (actualDatum q u).data :=
  source_character_derives_all_native_character_laws _ (actualDatum q u).sourceLaw

def innerUse (u : CharacterUse (receivePoint q)) : RepresentationUse (receivePoint q) :=
  let a := (actualDatum q u).data.programme.input
  ⟨a.response,a.retained,a.productRole,a.productWitness⟩

theorem inner_and_outer_character_charges_agree (u : CharacterUse (receivePoint q)) :
    responseChargeClass (receivePoint q) (innerUse q u).response =
      responseChargeClass (receivePoint q) u.source.response :=
  actual_character_inner_source_has_original_outer_charge q u

/-- Actual native partial-operation port. The original source application and
actual native-domain witness remain in the question, never chosen by a reader.
-/
structure CharacterQuestion where
  use : CharacterUse (receivePoint q)
  occurrence : NativeOccurrence (actualDatum q use).data
  role : LedgerRole
  probe : m.chargeSite.Query role

def CharacterAnswer (a : CharacterQuestion q) :=
  m.chargeSite.Answer a.role a.probe × Quotient (m.chargeSite.answerEq a.role a.probe)

def characterReply (a : CharacterQuestion q) : CharacterAnswer q a :=
  (nativePhaseReply a.occurrence.2 a.role a.probe,
    Quotient.mk _ (nativePhaseReply a.occurrence.2 a.role a.probe))

def characterReadout (a : CharacterQuestion q) := (a,characterReply q a)

theorem actual_character_reply_is_computed_native_action (a : CharacterQuestion q) :
    (characterReply q a).1 =
      m.algebraRead c.A.val (actualDatum q a.use).data.programme.input.response.index
        (nativeAfter a.occurrence.2) a.role a.probe := rfl

theorem actual_character_reply_matches_whole_original_source (a : CharacterQuestion q) :
    (characterReply q a).2 = sourceProfile (actualDatum q a.use).data a.occurrence.1 a.role a.probe :=
  congrFun (congrFun (actual_native_profile_is_original_source_profile _ a.occurrence) a.role) a.probe

theorem actual_character_reply_is_owned_period_quotient_readout (a : CharacterQuestion q) :
    (characterReply q a).2 =
      nativeQuotientReadout (actualDatum q a.use).data (actualDatum q a.use).sourceLaw
        (Quotient.mk _ a.occurrence) a.role a.probe := rfl

theorem every_original_character_application_query_has_actual_native_question
    (u : CharacterUse (receivePoint q)) (a : PhaseApplication (actualDatum q u).data.programme)
    (r : LedgerRole) (probe : m.chargeSite.Query r) :
    ∃ lift : SingleLift (phaseRequest a),
      (characterReply q (⟨u,⟨a,lift⟩,r,probe⟩ : CharacterQuestion q)).1 =
        nativePhaseReply lift r probe := by
  cases every_original_single_request_has_native_lift (phaseRequest a) with
  | intro lift => exact ⟨lift,rfl⟩

theorem actual_character_readout_retains_full_request (a : CharacterQuestion q) :
    (characterReadout q a).1 = a := rfl

theorem actual_character_readout_retains_whole_original_source_witness (a : CharacterQuestion q) :
    actualOriginalWitness q (characterReadout q a).1.use = actualOriginalWitness q a.use := rfl

end Authoritative


/-- Literal preservation of other original source data: this source-first field
expansion is made BEFORE qualification, not on an old qualified physical point. -/
theorem character_rest_preserves_all_other_source_fields (src : OriginalCharacterSource c)
    (rest : OriginalChargeRest m.chargeSite) :
    (characterRest src rest).Q = rest.Q ∧
    (characterRest src rest).AbResp = rest.AbResp ∧
    (characterRest src rest).NormalizationDescription = rest.NormalizationDescription ∧
    (characterRest src rest).normalizationSkin = rest.normalizationSkin ∧
    (characterRest src rest).Neutral = rest.Neutral ∧
    (characterRest src rest).ConjCh = rest.ConjCh ∧
    (characterRest src rest).Lambda = rest.Lambda ∧
    (characterRest src rest).anomalyGuardFail = rest.anomalyGuardFail ∧
    (characterRest src rest).vacuumGuardFail = rest.vacuumGuardFail :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Existing573/577 normalization and this source field expansion operate on
separate fields; their SAME source-defined point may use both accepted APIs. -/
theorem character_source_rest_commutes_with_original_normalization (src : OriginalCharacterSource c)
    (rest : OriginalChargeRest m.chargeSite) [Monoid rest.Q.Carrier]
    (base : rest.Q.Carrier) :
    characterRest src (sourceRest rest base) = sourceRest (characterRest src rest) base := rfl

section Canonical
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
  {rest : OriginalChargeRest (modules V (sourceInputs p out J a sectors product coupled)).chargeSite}
  {src : OriginalCharacterSource (core V (sourceInputs p out J a sectors product coupled)
    (sourceCore p out J a sectors product coupled V A baseline))}
  (q : OriginalSourceQualification g (characterRest src rest) (programme n))

/-- Both entire source inputs are retained: the outer actual CharacterUse and
its inner source-character witness. Equality of charge classes is NOT equality
of their states/histories, nor a license to apply the inner action to the outer.
-/
theorem every_actual_character_keeps_outer_and_inner_original_admission
    (u : CharacterUse (receivePoint q)) :
    Nonempty (OriginalOccurrence p out J a sectors product coupled A.val u.source.response) ∧
    Nonempty (OriginalOccurrence p out J a sectors product coupled A.val (innerUse q u).response) :=
  ⟨u.source.retained,(innerUse q u).retained⟩

/-- Original partial graphs and full AD are unchanged for an actual phase
output. No all-active premise, selected result or manufactured alpha is used.
ALL actual original entries are eligible, with their original graph receipts. -/
theorem actual_character_phase_native_boundary_support
    (u : CharacterUse (receivePoint q))
    (x : NativeOccurrence (actualDatum q u).data)
    {role : LedgerRole} {probe : p.AD role}
    (entry : ApplicationEntry p (actualDatum q u).data.programme.input.response.index
      (sourcePhase x.1) role probe) :
    p.supportsBoundary role probe (nativePhaseReply x.2 role probe) entry.boundary :=
  (p.boundarySupportStable role probe _ _ (single_action_witness_square x.2 role probe)
    entry.boundary).mp (actual_application_result_is_reported p out entry)

theorem actual_character_phase_native_status_support
    (u : CharacterUse (receivePoint q))
    (x : NativeOccurrence (actualDatum q u).data)
    {role : LedgerRole} {probe : p.AD role}
    (entry : StatusEntry p (actualDatum q u).data.programme.input.response.index
      (sourcePhase x.1) role probe) :
    p.supportsStatus role probe (nativePhaseReply x.2 role probe) entry.status := by
  apply (p.statusSupportStable role probe _ _ (single_action_witness_square x.2 role probe)
    entry.status).mp
  exact ((out.wholeReply _ _ role probe).statusFidelity entry.status).mpr ⟨⟨entry,⟨(p.statusEq role probe).refl entry.status⟩⟩⟩

/-- Receive the SAME original globally admitted comparison for EVERY actual
periodic output entry. Original heterogeneous input/probe/domain comparison
recipes remain original conclusions, never successful-only frame filters. -/
theorem actual_character_phase_preserves_full_original_global_comparison
    (u : CharacterUse (receivePoint q))
    (x : NativeOccurrence (actualDatum q u).data)
    {role : LedgerRole} {probe : p.AD role}
    (entry : ApplicationEntry p (actualDatum q u).data.programme.input.response.index
      (sourcePhase x.1) role probe) (admission : SourceAdmission p J entry) :
    p.supportsBoundary role probe (nativePhaseReply x.2 role probe) entry.boundary ∧
    ∀ (kind : ComparisonKind) (other : OriginalObservation p J)
      (comparison : J.inputComparison kind (localProbeFrame p entry) other.frame
        admission.originalDomain other.domain)
      (probes : J.probeCorrespondence kind (localProbeFrame p entry) other.frame
        admission.originalDomain other.domain comparison),
      J.boundaryComparison kind (localProbeFrame p entry) other.frame
        admission.originalDomain other.domain comparison probes entry.boundary other.boundary :=
  ⟨actual_character_phase_native_boundary_support p out J a sectors product coupled q u x entry,
    admission.compatible⟩

/-- The original572 consumer remains a mandatory existing branch, evaluated on
this SAME qualified source point. Its five branches/whole raw tap stay intact.
The new branch evaluates the missing actual periodic operation, not its unary
input-charge projection. No free downstream interpreter or classifier appears.
-/
abbrev Question (w : AASC.SMPreparedChoice.PreparedChoice (AASC.SMPreparedAnomaly.pointPreparation q)) :=
  Sum (CharacterQuestion q) (AASC.SMJointConsumer.Question q w)

def Answer (w : AASC.SMPreparedChoice.PreparedChoice (AASC.SMPreparedAnomaly.pointPreparation q)) :
    Question p out J a sectors product coupled q w → Type
  | .inl req => CharacterAnswer q req
  | .inr req => AASC.SMJointConsumer.WholeAnswer q w req

def execute (w : AASC.SMPreparedChoice.PreparedChoice (AASC.SMPreparedAnomaly.pointPreparation q)) :
    (req : Question p out J a sectors product coupled q w) → Answer p out J a sectors product coupled q w req
  | .inl req => characterReply q req
  | .inr req => AASC.SMJointConsumer.execute q w req

theorem existing_complete_native_consumer_is_preserved
    (w : AASC.SMPreparedChoice.PreparedChoice (AASC.SMPreparedAnomaly.pointPreparation q))
    (req : AASC.SMJointConsumer.Question q w) :
    execute p out J a sectors product coupled q w (.inr req) = AASC.SMJointConsumer.execute q w req := rfl

theorem actual_character_operation_is_consumed
    (w : AASC.SMPreparedChoice.PreparedChoice (AASC.SMPreparedAnomaly.pointPreparation q))
    (req : CharacterQuestion q) :
    execute p out J a sectors product coupled q w (.inl req) = characterReply q req := rfl

end Canonical
end AASC.SMPeriodicCharacter
