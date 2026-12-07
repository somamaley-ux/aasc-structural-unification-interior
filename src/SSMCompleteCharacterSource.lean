import SSMOriginalCharacterOperation

/-! Actual original PSM4 complete source view from its E-only projections.
The WHOLE original source witness remains the supplied upstream object. Its
primitive phase-call/history, initial E, composition and periodic projections
precede native realization. Native programme and sourceView are COMPUTED.
Original source laws are full-query laws on actual admitted raw performances;
they do not certify an arbitrary witness carrier as the genuine source output.
Original PSM3 input/domain/action receipts remain conditional original data.
No old q is modified or transported, and no full SR4 shared guard is inferred. -/
namespace AASC.SMCompleteCharacterSource
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment AASC.SMPreparedSource
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMAbelianAction AASC.SMChargeNeutral
  AASC.SMAuthoritativeRatio AASC.SMSourceChargeInput AASC.SMResidualRatio
  AASC.SMLatticeResidual AASC.SMLatticeComparison AASC.SMPeriodicCharacter
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {o : AASC.SMCharacterOperation.OriginalOperations k}
  {f : Formation y}

/-- Original E-only programme projection. No native CoreUse or desired square
is supplied, and its partial domain is the exact589 call/history/authority type. -/
structure RawCharacterProgramme (o : AASC.SMCharacterOperation.OriginalOperations k) (f : Formation y) where
  inputIndex : ParticleIndex k f
  inputState : NativeE (AASC.SMCharacterOperation.graphs o) inputIndex
  family : AASC.SMCharacterOperation.PhaseFamily o f
  Compose : family.Parameter → family.Parameter → family.Parameter → Type
  identity : family.Parameter
  admitted : ∀ t, family.Admission t

variable (P : RawCharacterProgramme o f)

structure RawPhaseApplication (P : RawCharacterProgramme o f) where
  parameter : P.family.Parameter
  domain : AASC.SMCharacterOperation.phaseDomain o P.family parameter P.inputIndex P.inputState

def rawPhaseOutput (x : RawPhaseApplication P) :=
  AASC.SMCharacterOperation.phaseOutput o P.family x.parameter P.inputIndex P.inputState x.domain

structure RawComposition (P : RawCharacterProgramme o f) where
  first : P.family.Parameter
  second : P.family.Parameter
  direct : P.family.Parameter
  composition : P.Compose second first direct
  firstDomain : AASC.SMCharacterOperation.phaseDomain o P.family first P.inputIndex P.inputState
  secondDomain : AASC.SMCharacterOperation.phaseDomain o P.family second P.inputIndex
    (AASC.SMCharacterOperation.phaseOutput o P.family first P.inputIndex P.inputState firstDomain)
  directDomain : AASC.SMCharacterOperation.phaseDomain o P.family direct P.inputIndex P.inputState

def rawSequential (x : RawComposition P) :=
  AASC.SMCharacterOperation.phaseOutput o P.family x.second P.inputIndex
    (AASC.SMCharacterOperation.phaseOutput o P.family x.first P.inputIndex P.inputState x.firstDomain)
    x.secondDomain

def rawDirect (x : RawComposition P) :=
  AASC.SMCharacterOperation.phaseOutput o P.family x.direct P.inputIndex P.inputState x.directDomain

/-- Exactly the ORIGINAL admitted two-order raw request inventory. An entry
requires all actual invocation/history authorities and partial domains. No
execution or law at arbitrary inactive E inputs is asserted. -/
structure RawOrderRequest (family : AASC.SMCharacterOperation.PhaseFamily o f) where
  index : ParticleIndex k f
  input : NativeE (AASC.SMCharacterOperation.graphs o) index
  a : family.Parameter
  b : family.Parameter
  aAdmission : family.Admission a
  bAdmission : family.Admission b
  sourceB : AASC.SMCharacterOperation.phaseDomain o family b index input
  sourceAfterB : AASC.SMCharacterOperation.phaseDomain o family a index
    (AASC.SMCharacterOperation.phaseOutput o family b index input sourceB)
  sourceA : AASC.SMCharacterOperation.phaseDomain o family a index input
  sourceAfterA : AASC.SMCharacterOperation.phaseDomain o family b index
    (AASC.SMCharacterOperation.phaseOutput o family a index input sourceA)

def rawAB {family : AASC.SMCharacterOperation.PhaseFamily o f} (x : RawOrderRequest family) :=
  AASC.SMCharacterOperation.phaseOutput o family x.a x.index
    (AASC.SMCharacterOperation.phaseOutput o family x.b x.index x.input x.sourceB) x.sourceAfterB

def rawBA {family : AASC.SMCharacterOperation.PhaseFamily o f} (x : RawOrderRequest family) :=
  AASC.SMCharacterOperation.phaseOutput o family x.b x.index
    (AASC.SMCharacterOperation.phaseOutput o family x.a x.index x.input x.sourceA) x.sourceAfterA

/-- Original complete application quotient and witnessed period, including
actual domain/history records. Not a primitive circle or a chosen native period. -/
structure RawPeriodPresentation (P : RawCharacterProgramme o f) where
  applicationEq : Setoid (RawPhaseApplication P)
  PeriodComparison : RawPhaseApplication P → RawPhaseApplication P → Type
  comparisonClass : ∀ x z, PeriodComparison x z → applicationEq.r x z
  periodLeft : RawPhaseApplication P
  periodRight : RawPhaseApplication P
  periodWitness : PeriodComparison periodLeft periodRight

section Source
variable {d0 : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d0.particles}
  (p : Programme (AASC.SMCharacterOperation.graphs o) d0.formation) (out : OriginalOutput p)
  (P : RawCharacterProgramme o d0.formation) (period : RawPeriodPresentation P)

/-- The original source-only equations at PSM4 Th6.1/11.1 hypotheses. These
are not native laws or SR4 guard conclusions. The Abelian clause ranges over
all actual original two-order requests in the full W_R class, not only the
chosen initial E value; no ambient E activity is demanded. -/
structure RawReadoutLaws : Prop where
  abelian : ∀ x : RawOrderRequest P.family,
    originalStanding (source (sourcePreparation d0 p out)).chargeSite.answerEq
      (source (sourcePreparation d0 p out)).chargeSite.rawRead
      ⟨x.index,x.input⟩ ⟨P.inputIndex,P.inputState⟩ → ∀ r q,
    (p.answerEq r q).r (originalRead p out x.index (rawAB x) r q)
      (originalRead p out x.index (rawBA x) r q)
  periodic : ∀ x z : RawPhaseApplication P, period.applicationEq.r x z → ∀ r q,
    (p.answerEq r q).r (originalRead p out P.inputIndex (rawPhaseOutput P x) r q)
      (originalRead p out P.inputIndex (rawPhaseOutput P z) r q)
  identity : ∀ x : RawPhaseApplication P, x.parameter = P.identity → ∀ r q,
    (p.answerEq r q).r (originalRead p out P.inputIndex (rawPhaseOutput P x) r q)
      (originalRead p out P.inputIndex P.inputState r q)
  composition : ∀ x : RawComposition P, ∀ r q,
    (p.answerEq r q).r (originalRead p out P.inputIndex (rawSequential P x) r q)
      (originalRead p out P.inputIndex (rawDirect P x) r q)

/-- E-only projections of the WHOLE original physical source construction
witness. Its original origin/context data remain in Witness, not replaced by a
period/readout pair. These primitive projections alone do NOT certify PSM4
qualification; the exact whole source packet and qualification are retained
below. No V/native/q occurs in this declaration. -/
structure OriginalRawSource where
  Witness : Type
  programme : Witness → RawCharacterProgramme o d0.formation
  period : (w : Witness) → RawPeriodPresentation (programme w)
  laws : ∀ w, RawReadoutLaws p out (programme w) (period w)

variable (raw : OriginalRawSource p out)

/-- The original source-defined component, not an opaque periodic token paired
with independent operations. Its initial charge comes from the actual raw E. -/
def sourceU1Like (charge : ChargeClass (source (sourcePreparation d0 p out)).chargeSite) : Type :=
  {w : raw.Witness // chargeClass (source (sourcePreparation d0 p out)).chargeSite
    ⟨(raw.programme w).inputIndex,(raw.programme w).inputState⟩ = charge}

/-- SOURCE-FIRST full AbRef construction. Every other original field is literal.
No qualification of base or an old q is transferred to this packet. -/
def sourceWholeRefinement (base : AbelianRefinement (source (sourcePreparation d0 p out)).chargeSite) :
    AbelianRefinement (source (sourcePreparation d0 p out)).chargeSite :=
  {base with U1Like := sourceU1Like p out raw}

theorem source_whole_refinement_keeps_all_other_fields
    (base : AbelianRefinement (source (sourcePreparation d0 p out)).chargeSite) :
    (sourceWholeRefinement p out raw base).Q = base.Q ∧
    (sourceWholeRefinement p out raw base).AbResp = base.AbResp ∧
    (sourceWholeRefinement p out raw base).NormalizationDescription = base.NormalizationDescription ∧
    (sourceWholeRefinement p out raw base).normalizationSkin = base.normalizationSkin ∧
    (sourceWholeRefinement p out raw base).Ratio = base.Ratio ∧
    (sourceWholeRefinement p out raw base).Neutral = base.Neutral ∧
    (sourceWholeRefinement p out raw base).ConjCh = base.ConjCh ∧
    (sourceWholeRefinement p out raw base).Lambda = base.Lambda ∧
    (sourceWholeRefinement p out raw base).anomalyGuardFail = base.anomalyGuardFail ∧
    (sourceWholeRefinement p out raw base).vacuumGuardFail = base.vacuumGuardFail :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The canonical WHOLE qualified original source witness. Qualification of
THIS exact source-defined AbRef is an ORIGINAL PSM4 receipt, not inferred from
four raw laws. Raw origin is unchanged; no arbitrary C/matching equation is input. -/
structure QualifiedWholeWitness
    (base : AbelianRefinement (source (sourcePreparation d0 p out)).chargeSite)
    (originalQualification : AbelianRefinement (source (sourcePreparation d0 p out)).chargeSite → Prop) where
  qualification : originalQualification (sourceWholeRefinement p out raw base)
  origin : raw.Witness

def wholeOutput
    (base : AbelianRefinement (source (sourcePreparation d0 p out)).chargeSite)
    (originalQualification : AbelianRefinement (source (sourcePreparation d0 p out)).chargeSite → Prop)
    (w : QualifiedWholeWitness p out raw base originalQualification) :
    {C : AbelianRefinement (source (sourcePreparation d0 p out)).chargeSite // originalQualification C} :=
  ⟨sourceWholeRefinement p out raw base,w.qualification⟩

end Source

section Native
variable {d0 : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d0.particles}
  (p : Programme (AASC.SMCharacterOperation.graphs o) d0.formation) (out : OriginalOutput p)
  {Z : Type} {F : OriginalResidualCarriers (sourcePreparation d0 p out) Z}
  (V : OriginalFullV (sourcePreparation d0 p out) Z F)
  (a : OriginalModuleInputs (source (sourcePreparation d0 p out)))
  (c : OriginalCoreInputs (modules V a))
  (P : RawCharacterProgramme o d0.formation)
  (input : MemberLift (V := V) (a := a) (c := c) P.inputIndex P.inputState)
  (native : AASC.SMCharacterOperation.NativeRealization p out V a (core V a c) P.family)

def nativeProgramme : CharacterProgramme (core V a c) :=
  AASC.SMCharacterOperation.characterProgramme p out V a (core V a c) P.family native
    (memberUse input) P.Compose P.identity P.admitted

/-- Whole inverse maps retain parameter, actual call, original input/domain
history and authority. No quotient representative or native lift is selected. -/
def forgetPhase (x : PhaseApplication (nativeProgramme p out V a c P input native)) : RawPhaseApplication P :=
  ⟨x.parameter,x.domain⟩

def receivePhase (x : RawPhaseApplication P) : PhaseApplication (nativeProgramme p out V a c P input native) :=
  ⟨x.parameter,x.domain⟩

theorem raw_phase_round_trip (x : RawPhaseApplication P) :
    forgetPhase p out V a c P input native (receivePhase p out V a c P input native x) = x := by
  cases x; rfl

theorem native_phase_round_trip (x : PhaseApplication (nativeProgramme p out V a c P input native)) :
    receivePhase p out V a c P input native (forgetPhase p out V a c P input native x) = x := by
  cases x; rfl

def forgetComposition (x : CompositionRequest (nativeProgramme p out V a c P input native)) : RawComposition P :=
  ⟨x.first,x.second,x.direct,x.composition,x.firstDomain,x.secondDomain,x.directDomain⟩

def forgetOrderRequest (x : SourceRequest (nativeProgramme p out V a c P input native).actions) :
    RawOrderRequest P.family :=
  ⟨x.input.response.index,x.input.response.original,x.a,x.b,x.aAdmission,x.bAdmission,
    x.sourceB,x.sourceAfterB,x.sourceA,x.sourceAfterA⟩

variable (period : RawPeriodPresentation P)

def nativePeriod : OriginalPeriodPresentation (nativeProgramme p out V a c P input native) where
  applicationEq :=
    { r := fun x z => period.applicationEq.r (forgetPhase p out V a c P input native x)
        (forgetPhase p out V a c P input native z)
      iseqv := ⟨fun x => period.applicationEq.refl (forgetPhase p out V a c P input native x),fun h => period.applicationEq.symm h,
        fun h k => period.applicationEq.trans h k⟩ }
  PeriodComparison := fun x z => period.PeriodComparison (forgetPhase p out V a c P input native x)
    (forgetPhase p out V a c P input native z)
  comparisonClass := fun x z witness => period.comparisonClass
    (forgetPhase p out V a c P input native x) (forgetPhase p out V a c P input native z) witness
  periodLeft := receivePhase p out V a c P input native period.periodLeft
  periodRight := receivePhase p out V a c P input native period.periodRight
  periodWitness := period.periodWitness

def nativeDatum : RawCharacterDatum (core V a c) :=
  ⟨nativeProgramme p out V a c P input native,nativePeriod p out V a c P input native period⟩

theorem original_raw_laws_construct_source_view_laws
    (laws : RawReadoutLaws p out P period) :
    SourceCharacterReadoutLaws (nativeDatum p out V a c P input native period) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro request sameClass
    have originalClass : chargeClass (source (sourcePreparation d0 p out)).chargeSite
        ⟨request.input.response.index,request.input.response.original⟩ =
        chargeClass (source (sourcePreparation d0 p out)).chargeSite ⟨P.inputIndex,P.inputState⟩ := sameClass
    exact laws.abelian (forgetOrderRequest p out V a c P input native request)
      ((source_charge_class_exact _ _ _).mp originalClass)
  · intro x z related
    exact laws.periodic (forgetPhase p out V a c P input native x)
      (forgetPhase p out V a c P input native z) related
  · intro x identity
    exact laws.identity (forgetPhase p out V a c P input native x) identity
  · intro x
    exact laws.composition (forgetComposition p out V a c P input native x)

variable (raw : OriginalRawSource p out)
  (base : AbelianRefinement (source (sourcePreparation d0 p out)).chargeSite)
  (initial : ∀ w, MemberLift (V := V) (a := a) (c := c)
    (raw.programme w).inputIndex (raw.programme w).inputState)
  (realization : ∀ w, AASC.SMCharacterOperation.NativeRealization p out V a (core V a c) (raw.programme w).family)

/-- The actual complete source has the WHOLE original qualified AbRef and raw
construction witness, with its original qualifier LITERALLY a.chargeQualified.
The programme/source law are computed from the same origin; an opaque component
with an unrelated callback is not received. Qualification is not manufactured. -/
def completeSource : OriginalCharacterSource (core V a c) where
  Witness := QualifiedWholeWitness p out raw base a.chargeQualified
  sourceView := fun w => nativeDatum p out V a c (raw.programme w.origin)
    (initial w.origin) (realization w.origin) (raw.period w.origin)
  sourceLaw := fun w => original_raw_laws_construct_source_view_laws p out V a c
    (raw.programme w.origin) (initial w.origin) (realization w.origin)
    (raw.period w.origin) (raw.laws w.origin)

/-- No arbitrary original C or old qualified point is reconstructed. For THIS
constructed source packet, the actual source qualification gives a canonical
full witness, retaining the SAME raw origin and all whole-packet observers. -/
def sourceComponentReceive
    (qualification : a.chargeQualified (sourceWholeRefinement p out raw base))
    (charge : ChargeClass (modules V a).chargeSite)
    (w : (sourceWholeRefinement p out raw base).U1Like charge) :
    sourceCharacterImage (completeSource p out V a c raw base initial realization) charge :=
  ⟨⟨qualification,w.val⟩,w.property⟩

def sourceComponentForget
    (charge : ChargeClass (modules V a).chargeSite)
    (w : sourceCharacterImage (completeSource p out V a c raw base initial realization) charge) :
    (sourceWholeRefinement p out raw base).U1Like charge := ⟨w.val.origin,w.property⟩

theorem original_component_round_trip
    (qualification : a.chargeQualified (sourceWholeRefinement p out raw base))
    (charge : ChargeClass (modules V a).chargeSite)
    (w : (sourceWholeRefinement p out raw base).U1Like charge) :
    sourceComponentForget p out V a c raw base initial realization charge
      (sourceComponentReceive p out V a c raw base initial realization qualification charge w) = w := by
  cases w; rfl

theorem qualified_component_round_trip
    (qualification : a.chargeQualified (sourceWholeRefinement p out raw base))
    (charge : ChargeClass (modules V a).chargeSite)
    (w : sourceCharacterImage (completeSource p out V a c raw base initial realization) charge) :
    sourceComponentReceive p out V a c raw base initial realization qualification charge
      (sourceComponentForget p out V a c raw base initial realization charge w) = w := by
  rcases w with ⟨⟨_h,origin⟩,_eq⟩
  rfl

end Native

section Current
open AASC.SMAnomaly AASC.SMLatticeSource AASC.SMLatticeContinuation
  AASC.SMOriginalKlat AASC.SMSameSourceRatioResidual

variable {d0 : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d0.particles}
  {p : Programme (AASC.SMCharacterOperation.graphs o) d0.formation}
  {s : OriginalStateFormation (d0 := d0) (AASC.SMCharacterOperation.graphs o)}
  {encoding : OriginalEncoding p s} {P : AASC.SMLatticeResidual.RawProgramme (prepared p s encoding)}
  {J : OriginalSourceRelations p}
  {a : OriginalModuleInputs (source (prepared p s encoding))}
  {sectors : a.SectorLedger} {product : a.ProductStatus sectors} {coupled : a.CoupledLedger sectors}
  {A : {A : a.Algebra // a.algebraQualified A}}
  {zSchema : AnAlgRefSchema (p := p) (s := s) (encoding := encoding)
    (P := P) (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (A := A)}
  {originalQualification : AnAlgRefOutput zSchema → Prop}
  {classSchema : ClassSchema (p := p) (s := s) (encoding := encoding) (P := P)}
  {originalClassQualification : ClassSourceOutput classSchema → Prop}
  {ratioP : OriginalProgramme (prepared p s encoding)}
  {S : OriginalRedChSignature (prepared p s encoding) ratioP}
  {L : SchemaFamily P}
  {other : OtherResidualCarriers (prepared p s encoding) (QualifiedSourceZ originalQualification)}
  {V : OriginalFullV (prepared p s encoding) (QualifiedSourceZ originalQualification)
    (sourceCarriers (extendedSignature S P L) other)}
  {baseline : a.DefBase} {dSchema : BaselineSchema p s encoding P J a.DefBase}
  {g : OriginalQualifications (modules V (canonicalInputs p s encoding J a sectors product coupled))}
  {nLat : NativeProgramme (V := V) (a := canonicalInputs p s encoding J a sectors product coupled)
    (c := canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)) P}
  {laws : RawClosure P}
  {rest : OriginalChargeRest (modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite}
  {nRatio : OriginalNativeProgramme (P := ratioP) V
    (canonicalInputs p s encoding J a sectors product coupled)
    (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline))}
  {raw : OriginalRawSource p (constructedOutput p s encoding)}
  {base : AbelianRefinement (source (prepared p s encoding)).chargeSite}
  (initial : ∀ w, MemberLift (V := V) (a := canonicalInputs p s encoding J a sectors product coupled)
    (c := canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline))
    (raw.programme w).inputIndex (raw.programme w).inputState)
  (realization : ∀ w, AASC.SMCharacterOperation.NativeRealization p (constructedOutput p s encoding)
    V (canonicalInputs p s encoding J a sectors product coupled)
    (core V (canonicalInputs p s encoding J a sectors product coupled)
      (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)))
    (raw.programme w).family)

/-- ACTUAL canonical source-view instance, not a free srcChar field or an old
qualified-point update. Same prepared p/encoding, V, core, source qualifier. -/
def currentSource := completeSource p (constructedOutput p s encoding) V
  (canonicalInputs p s encoding J a sectors product coupled)
  (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline))
  raw base initial realization

def currentRest := AASC.SMSameSourceCharacterAdmission.combinedRest
  (nLat := nLat) (laws := laws) (currentSource (raw := raw) (base := base) initial realization) rest

variable (q : OriginalSourceQualification
  (expandedQualifications p s encoding P J V a sectors product coupled dSchema g)
  (currentRest (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization) (ownedProgramme nRatio))

def currentView := AASC.SMSameSourceCharacterAdmission.characterView
  (srcChar := currentSource (raw := raw) (base := base) initial realization) q

abbrev CurrentQuestion := AASC.SMSameSourceCharacterAdmission.Question
  (srcChar := currentSource (raw := raw) (base := base) initial realization) q

def currentWholeWitness (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) :
    QualifiedWholeWitness p (constructedOutput p s encoding) raw base
      (canonicalInputs p s encoding J a sectors product coupled).chargeQualified :=
  actualOriginalWitness (currentView (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) x.use

def currentOrigin (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) : raw.Witness :=
  (currentWholeWitness (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x).origin

def currentWholeOutput (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) :=
  wholeOutput p (constructedOutput p s encoding) raw base
    (canonicalInputs p s encoding J a sectors product coupled).chargeQualified
    (currentWholeWitness (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x)

/-- The current native character is the actual component of the SAME
source-defined whole qualified packet, not an opaque unrelated periodic tag. -/
def currentOriginalComponent (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) :
    (sourceWholeRefinement p (constructedOutput p s encoding) raw base).U1Like
      (responseChargeClass (receivePoint q) x.use.source.response) :=
  sourceComponentForget p (constructedOutput p s encoding) V
    (canonicalInputs p s encoding J a sectors product coupled)
    (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline))
    raw base initial realization _ x.use.witnessed

theorem current_component_retains_the_same_original_origin (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) :
    (currentOriginalComponent (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x).val = currentOrigin (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x := rfl

def currentRawPhase (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) :
    RawPhaseApplication (raw.programme (currentOrigin (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x)) :=
  forgetPhase p (constructedOutput p s encoding) V
    (canonicalInputs p s encoding J a sectors product coupled)
    (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline))
    (raw.programme (currentOrigin (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x))
    (initial (currentOrigin (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x)) (realization (currentOrigin (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x))
    x.occurrence.1

def currentOutputIndex (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) :=
  (raw.programme (currentOrigin (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x)).inputIndex

def currentOutput (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) :=
  rawPhaseOutput _ (currentRawPhase (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x)

/-- Constructed actual phase event. Its call and domain/history are EXACTLY
those carried by the original application, before any subsequent output probe. -/
def currentPhaseGraph (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) :
    actionGraph (AASC.SMCharacterOperation.graphs o) (currentRawPhase (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x).domain.1
      (raw.programme (currentOrigin (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x)).inputState (currentOutput (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x) :=
  AASC.SMCharacterOperation.phase_output_has_same_original_execution o
    (raw.programme (currentOrigin (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x)).family
    (currentRawPhase (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x).parameter _ _ (currentRawPhase (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x).domain

def currentFrame (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) :=
  encoding.frame (currentOutputIndex (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x) (currentOutput (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x) x.role x.probe

def currentObservedSource (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) :=
  observe p s (currentFrame (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x)

/-- Actual finite-test/assembled observation from the SAME source encoding;
no desired native/frame comparison equation is supplied. Includes inactive
readouts according to the original full source encoding and its status graph. -/
theorem current_native_reply_is_actual_original_frame (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) :
    (AASC.SMSameSourceCharacterAdmission.reply (srcChar := currentSource (raw := raw) (base := base) initial realization) q x).2 =
      Quotient.mk (p.answerEq x.role x.probe) (currentObservedSource (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x) :=
  (AASC.SMSameSourceCharacterAdmission.current_character_reply_matches_original_source_and_period_quotient (srcChar := currentSource (raw := raw) (base := base) initial realization) q x).2.1

/-- The COMPLETE original partial output-probe/admission fiber. This is a
subsequent event at the computed source result, not the phase execution itself.
No inhabitant for every query, native alpha output or status selector is asserted. -/
abbrev CurrentOutputProbe (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) :=
  Σ entry : ApplicationEntry p (currentOutputIndex (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x)
      (currentOutput (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x) x.role x.probe, SourceAdmission p J entry

abbrev CurrentOutputStatus (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) :=
  StatusEntry p (currentOutputIndex (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x) (currentOutput (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x) x.role x.probe

theorem every_actual_output_probe_has_native_boundary_readback
    (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) (entry : CurrentOutputProbe (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x) :
    p.supportsBoundary x.role x.probe (AASC.SMSameSourceCharacterAdmission.reply (srcChar := currentSource (raw := raw) (base := base) initial realization) q x).1 entry.1.boundary :=
  (p.boundarySupportStable x.role x.probe _ _ (single_action_witness_square x.occurrence.2 x.role x.probe)
    entry.1.boundary).mp (actual_application_result_is_reported p (constructedOutput p s encoding) entry.1)

theorem every_actual_output_status_has_native_readback
    (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) (entry : CurrentOutputStatus (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x) :
    p.supportsStatus x.role x.probe (AASC.SMSameSourceCharacterAdmission.reply (srcChar := currentSource (raw := raw) (base := base) initial realization) q x).1 entry.status := by
  apply (p.statusSupportStable x.role x.probe _ _ (single_action_witness_square x.occurrence.2 x.role x.probe)
    entry.status).mp
  exact (((constructedOutput p s encoding).wholeReply _ _ x.role x.probe).statusFidelity entry.status).mpr
    ⟨⟨entry,⟨(p.statusEq x.role x.probe).refl entry.status⟩⟩⟩

/-- All original heterogeneous comparison branches remain source-indexed;
we derive the native boundary leg and retain the actual source admission law. -/
theorem every_actual_output_probe_keeps_original_comparison
    (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) (entry : CurrentOutputProbe (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x) :
    p.supportsBoundary x.role x.probe (AASC.SMSameSourceCharacterAdmission.reply (srcChar := currentSource (raw := raw) (base := base) initial realization) q x).1 entry.1.boundary ∧
    ∀ (kind : ComparisonKind) (other : OriginalObservation p J)
      (comparison : J.inputComparison kind (localProbeFrame p entry.1) other.frame
        entry.2.originalDomain other.domain)
      (probes : J.probeCorrespondence kind (localProbeFrame p entry.1) other.frame
        entry.2.originalDomain other.domain comparison),
      J.boundaryComparison kind (localProbeFrame p entry.1) other.frame
        entry.2.originalDomain other.domain comparison probes entry.1.boundary other.boundary :=
  ⟨every_actual_output_probe_has_native_boundary_readback (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x entry,entry.2.compatible⟩

def currentReadout (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) :=
  (x,V,V.sourceZ,currentWholeOutput (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x,currentOrigin (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x,
    currentFrame (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x,
    currentObservedSource (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x,
    AASC.SMSameSourceCharacterAdmission.reply (srcChar := currentSource (raw := raw) (base := base) initial realization) q x)

theorem current_readout_keeps_entire_qualified_original_packet (x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q) :
    (currentReadout (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x).2.2.2.1 = currentWholeOutput (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x := rfl

/-- Bounded ACTUAL source instance plus its computed source-operation/frame
leg. Qualification of the source packet is the ORIGINAL receipt carried in
its whole witness, not a theorem inferred from its weak raw readout laws. -/
theorem complete_current_source_binding :
    AASC.SMSameSourceCharacterAdmission.CurrentCharacterReceiver
      (srcChar := currentSource (raw := raw) (base := base) initial realization) q ∧
    ∀ x : CurrentQuestion (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q,
      Nonempty (actionGraph (AASC.SMCharacterOperation.graphs o)
        (currentRawPhase (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x).domain.1
        (raw.programme (currentOrigin (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x)).inputState
        (currentOutput (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x)) ∧
      (canonicalInputs p s encoding J a sectors product coupled).chargeQualified
        (sourceWholeRefinement p (constructedOutput p s encoding) raw base) ∧
      (AASC.SMSameSourceCharacterAdmission.reply (srcChar := currentSource (raw := raw) (base := base) initial realization) q x).2 =
        Quotient.mk (p.answerEq x.role x.probe) (currentObservedSource (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x) :=
  ⟨AASC.SMSameSourceCharacterAdmission.current_complete_character_receiver_is_constructed (srcChar := currentSource (raw := raw) (base := base) initial realization) q,
    fun x => ⟨⟨currentPhaseGraph (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x⟩,
      (currentWholeOutput (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x).property,
      current_native_reply_is_actual_original_frame (raw := raw) (base := base) (nLat := nLat) (laws := laws) (rest := rest) initial realization q x⟩⟩

end Current
end AASC.SMCompleteCharacterSource
