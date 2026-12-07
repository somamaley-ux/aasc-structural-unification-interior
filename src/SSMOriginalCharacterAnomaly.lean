import SSMCompleteCharacterSource

/-! SR4 Definition15.1: original character-affected PSM5 source incidence.
The source-owned PSM5 query/domain, prior A5 probe, complete affected contribution
projection and original operation/evaluator precede V/current qualification.
Its actual OperationData contains the original whole PSM4 witnesses; evaluate
computes their source Q coordinates. No detached Remaining tag or finished
native/source evaluation equation is received. Original full PSM4/PSM5 source
qualifications, interpretation and domain completeness remain conditional inputs.
No total phase-to-anomaly map, phase-output realization or whole Kchar is inferred.
-/
namespace AASC.SMCharacterAnomaly
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment AASC.SMPreparedSource
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMAbelianAction AASC.SMChargeNeutral
  AASC.SMAuthoritativeRatio AASC.SMSourceChargeInput AASC.SMResidualRatio
  AASC.SMLatticeResidual AASC.SMLatticeComparison AASC.SMPeriodicCharacter
  AASC.SMCompleteCharacterSource AASC.SMOriginalKlat
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}

section Source
variable {d0 : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d0.particles}
  {p : Programme (AASC.SMCharacterOperation.graphs o) d0.formation}
  {s : OriginalStateFormation (d0 := d0) (AASC.SMCharacterOperation.graphs o)}
  {encoding : OriginalEncoding p s} {P : AASC.SMLatticeResidual.RawProgramme (prepared p s encoding)}
  {J : OriginalSourceRelations p}
  {a : OriginalModuleInputs (source (prepared p s encoding))}
  {sectors : a.SectorLedger} {product : a.ProductStatus sectors} {coupled : a.CoupledLedger sectors}
  {A : {A : a.Algebra // a.algebraQualified A}}
  (raw : OriginalRawSource p (constructedOutput p s encoding))
  (base : AbelianRefinement (source (prepared p s encoding)).chargeSite)

/-- The whole ORIGINAL PSM4 source witness, including qualification of THIS
source-defined full packet. Not qualification of an old base or current q. -/
abbrev SourceCharacter := QualifiedWholeWitness p (constructedOutput p s encoding) raw base
  (canonicalInputs p s encoding J a sectors product coupled).chargeQualified

/-- Source coordinate computation on the exact original initial response class.
No phase-output E, native alpha output, or same-charge representative is selected. -/
def sourceCharacterCoordinate (w : SourceCharacter (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base) : base.Q.Carrier :=
  base.Q.Q (chargeClass (source (prepared p s encoding)).chargeSite
    ⟨(raw.programme w.origin).inputIndex,(raw.programme w.origin).inputState⟩)

/-- Typed projection of the SAME original complete affected PSM5 source family.
Query/Domain/priorProbe are its pre-existing A5 inventory. CharacterSlot is the
actual contributing character-class projection; it is NOT all phases or a new
probe chosen from an algebraic formula. Other affected contributions, statuses,
aggregation/trace/mixed/contact data remain in OperationData/Remaining.
The original source interpretation/completeness and PSM5 hypotheses are received,
not certified by arbitrary types satisfying this signature. No sum, power,
chirality, multiplicity, selected phase/output, or final guard is imposed here. -/
structure OriginalCharacterAnomalyRecipe where
  Query : Type
  Domain : Query → Type
  priorProbe : (q : Query) → Domain q → OriginalProbe y
  CharacterSlot : (q : Query) → Domain q → Type
  LatticeSlot : (q : Query) → Domain q → Type
  OperationData : (q : Query) → (d : Domain q) → OriginalProbe y →
    (LatticeSlot q d → OriginalContribution (p := p) (s := s) (encoding := encoding)
      (P := P) (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (A := A)) →
    (CharacterSlot q d → SourceCharacter (J := J) (a := a) (sectors := sectors)
      (product := product) (coupled := coupled) raw base) → Type
  Coordinate : (q : Query) → Domain q → Type
  answerEq : (q : Query) → (d : Domain q) → Setoid (Coordinate q d)
  zero : (q : Query) → (d : Domain q) → Coordinate q d
  evaluate : (q : Query) → (d : Domain q) →
    (lattice : LatticeSlot q d → OriginalContribution (p := p) (s := s) (encoding := encoding)
      (P := P) (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (A := A)) →
    (characters : CharacterSlot q d → SourceCharacter (J := J) (a := a) (sectors := sectors)
      (product := product) (coupled := coupled) raw base) →
    OperationData q d (priorProbe q d) lattice characters →
    (CharacterSlot q d → base.Q.Carrier) → Coordinate q d
  Remaining : Type

variable {raw base}
  (recipe : OriginalCharacterAnomalyRecipe (p := p) (s := s) (encoding := encoding)
    (P := P) (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (A := A) raw base)

/-- Source-first specialization of the existing WHOLE PSM5 schema. Its operation
payload itself contains the original contributors. Evaluation executes their
computed source-coordinate vector, rather than receiving a matching equation. -/
def sourceSchema : AnAlgRefSchema (p := p) (s := s) (encoding := encoding)
    (P := P) (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (A := A) where
  Query := recipe.Query
  Domain := recipe.Domain
  probe := recipe.priorProbe
  LatticeSlot := recipe.LatticeSlot
  OperationData := fun r d prior lattice =>
    Σ characters : recipe.CharacterSlot r d → SourceCharacter (J := J) (a := a)
      (sectors := sectors) (product := product) (coupled := coupled) raw base,
      recipe.OperationData r d prior lattice characters
  Coordinate := recipe.Coordinate
  answerEq := recipe.answerEq
  zero := recipe.zero
  evaluate := fun r d lattice operation =>
    recipe.evaluate r d lattice operation.1 operation.2
      (fun slot => sourceCharacterCoordinate raw base (operation.1 slot))
  Remaining := recipe.Remaining

variable (z : AnAlgRefOutput (sourceSchema recipe)) (r : recipe.Query) (d : recipe.Domain r)

def originalCharacters := (z.operation r d).1

def originalCoordinateVector := fun slot : recipe.CharacterSlot r d =>
  sourceCharacterCoordinate raw base (originalCharacters recipe z r d slot)

theorem original_schema_preserves_query_domain_probe_and_remaining :
    (sourceSchema recipe).Query = recipe.Query ∧
    (sourceSchema recipe).Domain = recipe.Domain ∧
    (sourceSchema recipe).probe = recipe.priorProbe ∧
    (sourceSchema recipe).Remaining = recipe.Remaining := ⟨rfl,rfl,rfl,rfl⟩

theorem source_evaluation_executes_actual_character_contributions :
    sourceZRead z r d = recipe.evaluate r d (z.contributions r d)
      (originalCharacters recipe z r d) (z.operation r d).2
      (originalCoordinateVector recipe z r d) := rfl

/-- Same source Q AND normalization description/skin are installed BEFORE the
separate current qualification. This does not transfer any old qualification. -/
def sharedSourceRest (rest : OriginalChargeRest (source (prepared p s encoding)).chargeSite) :
    OriginalChargeRest (source (prepared p s encoding)).chargeSite :=
  {rest with
    Q := base.Q
    NormalizationDescription := base.NormalizationDescription
    normalizationSkin := base.normalizationSkin}

theorem shared_source_rest_retains_other_original_data
    (rest : OriginalChargeRest (source (prepared p s encoding)).chargeSite) :
    (sharedSourceRest (base := base) rest).Q = base.Q ∧
    (sharedSourceRest (base := base) rest).NormalizationDescription = base.NormalizationDescription ∧
    (sharedSourceRest (base := base) rest).normalizationSkin = base.normalizationSkin ∧
    (sharedSourceRest (base := base) rest).AbResp = rest.AbResp ∧
    (sharedSourceRest (base := base) rest).Neutral = rest.Neutral ∧
    (sharedSourceRest (base := base) rest).ConjCh = rest.ConjCh ∧
    (sharedSourceRest (base := base) rest).Lambda = rest.Lambda ∧
    (sharedSourceRest (base := base) rest).U1Like = rest.U1Like ∧
    (sharedSourceRest (base := base) rest).anomalyGuardFail = rest.anomalyGuardFail ∧
    (sharedSourceRest (base := base) rest).vacuumGuardFail = rest.vacuumGuardFail :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Source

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
  (initial : ∀ w, MemberLift (V := V) (a := canonicalInputs p s encoding J a sectors product coupled)
    (c := canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline))
    (raw.programme w).inputIndex (raw.programme w).inputState)
  (realization : ∀ w, AASC.SMCharacterOperation.NativeRealization p (constructedOutput p s encoding)
    V (canonicalInputs p s encoding J a sectors product coupled)
    (core V (canonicalInputs p s encoding J a sectors product coupled)
      (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)))
    (raw.programme w).family)


variable (q : OriginalSourceQualification
  (expandedQualifications p s encoding P J V a sectors product coupled dSchema g)
  (currentRest (raw := raw) (base := base) (nLat := nLat) (laws := laws)
    (rest := sharedSourceRest (base := base) rest) initial realization) (ownedProgramme nRatio))

/-- Original whole source Z at this actual current point. No second anomaly
ledger, tag-only readout or independently selected anomaly result is installed. -/
def currentZ := (receivePoint q).parent.val.Z

def currentCharacters (r : recipe.Query) (d : recipe.Domain r) :=
  originalCharacters recipe (currentZ (initial := initial) (realization := realization) q).output r d

/-- Q-input incidence for THIS original contributing class, using the declared
initial PSM3 realization. OriginalOperationData retains any additional source-owned
carrier payload unchanged; it is not identified with this native initial witness.
Phase outputs are not substituted for this class. -/
def currentCoordinateUse (r : recipe.Query) (d : recipe.Domain r) (slot : recipe.CharacterSlot r d) :
    CharacterUse (receivePoint q) :=
  let w := currentCharacters (initial := initial) (realization := realization) q r d slot
  let input := memberUse (initial w.origin)
  ⟨⟨input.response,input.retained,input.productRole,input.productWitness⟩,⟨w,rfl⟩⟩

def currentCoordinateVector (r : recipe.Query) (d : recipe.Domain r) :=
  fun slot : recipe.CharacterSlot r d => (receivePoint q).parent.val.C.val.Q.Q
    (responseChargeClass (receivePoint q)
      (currentCoordinateUse (initial := initial) (realization := realization) q r d slot).source.response)

theorem actual_current_coordinate_vector_is_original_source_vector
    (r : recipe.Query) (d : recipe.Domain r) :
    currentCoordinateVector (initial := initial) (realization := realization) q r d =
      originalCoordinateVector recipe (currentZ (initial := initial) (realization := realization) q).output r d := rfl

/-- SAME original operation payload is executed on the constructed current
contribution coordinates. No native-source result equation is a premise. -/
def currentEvaluation (r : recipe.Query) (d : recipe.Domain r) :=
  recipe.evaluate r d ((currentZ (initial := initial) (realization := realization) q).output.contributions r d)
    (currentCharacters (initial := initial) (realization := realization) q r d)
    ((currentZ (initial := initial) (realization := realization) q).output.operation r d).2
    (currentCoordinateVector (initial := initial) (realization := realization) q r d)

theorem current_evaluation_is_actual_source_Z_read (r : recipe.Query) (d : recipe.Domain r) :
    currentEvaluation (initial := initial) (realization := realization) q r d =
      sourceZRead (currentZ (initial := initial) (realization := realization) q).output r d := by
  exact congrArg (recipe.evaluate r d
    ((currentZ (initial := initial) (realization := realization) q).output.contributions r d)
    (currentCharacters (initial := initial) (realization := realization) q r d)
    ((currentZ (initial := initial) (realization := realization) q).output.operation r d).2)
      (actual_current_coordinate_vector_is_original_source_vector (initial := initial) (realization := realization) q r d)

theorem every_actual_contribution_keeps_whole_original_PSM4_witness
    (r : recipe.Query) (d : recipe.Domain r) (slot : recipe.CharacterSlot r d) :
    actualOriginalWitness (AASC.SMSameSourceCharacterAdmission.characterView q)
      (currentCoordinateUse (initial := initial) (realization := realization) q r d slot) =
        currentCharacters (initial := initial) (realization := realization) q r d slot := rfl

theorem every_actual_contribution_has_native_periodic_readout_laws
    (r : recipe.Query) (d : recipe.Domain r) (slot : recipe.CharacterSlot r d) :
    NativeCharacterReadoutLaws (actualDatum (AASC.SMSameSourceCharacterAdmission.characterView q)
      (currentCoordinateUse (initial := initial) (realization := realization) q r d slot)).data :=
  every_authoritative_character_derives_native_readout_laws
    (AASC.SMSameSourceCharacterAdmission.characterView q)
      (currentCoordinateUse (initial := initial) (realization := realization) q r d slot)

/-- A5 + the ORIGINAL qualified PSM5 source law imply the actual current
operation's guard, after deriving the shared coordinate/evaluation connection. -/
theorem original_A5_PSM5_derives_current_character_guard
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble)
    (r : recipe.Query) (d : recipe.Domain r) :
    (recipe.answerEq r d).r (currentEvaluation (initial := initial) (realization := realization) q r d) (recipe.zero r d) := by
  rw [current_evaluation_is_actual_source_Z_read (initial := initial) (realization := realization) q r d]
  exact original_PSM5_output_guard_is_derived
    (currentZ (initial := initial) (realization := realization) q) physicalAdmission r d

def characterAnomalyReadout (r : recipe.Query) (d : recipe.Domain r) :=
  (r,d,currentZ (initial := initial) (realization := realization) q,V,recipe.priorProbe r d,
    currentCharacters (initial := initial) (realization := realization) q r d,
    (fun slot => currentCoordinateUse (initial := initial) (realization := realization) q r d slot),
    (currentZ (initial := initial) (realization := realization) q).output.contributions r d,
    (currentZ (initial := initial) (realization := realization) q).output.operation r d,
    currentEvaluation (initial := initial) (realization := realization) q r d)

theorem original_query_domain_and_operation_remain_active
    (r : recipe.Query) (d : recipe.Domain r) :
    (characterAnomalyReadout (initial := initial) (realization := realization) q r d).1 = r ∧
    (characterAnomalyReadout (initial := initial) (realization := realization) q r d).2.1 = d ∧
    (characterAnomalyReadout (initial := initial) (realization := realization) q r d).2.2.1 = V.sourceZ ∧
    (characterAnomalyReadout (initial := initial) (realization := realization) q r d).2.2.2.1 = V ∧
    (characterAnomalyReadout (initial := initial) (realization := realization) q r d).2.2.2.2.1 = recipe.priorProbe r d :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Current
end AASC.SMCharacterAnomaly
