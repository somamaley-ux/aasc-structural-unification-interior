import SSMOriginalSR3ActionQualification
import SSMOriginalProbeFactory

/-!
Original PSM3 full-source receiving.  This file is an unvalidated construction
in progress: no fresh SR3 qualification or complete comparison is claimed.

The original carrier owns its whole witness extractor.  A retained action has
its original licence, domain and actual operator; the old 680 operation's WV
is constructed from that SAME carrier extractor at its original context.
The original conditional domain/action laws remain source inputs.  The old
reader law is derived, rather than received as an equality between unrelated
readers.  Observer-context indices and all partiality are retained.

PSM3 Defs4.1-4.3, Eq3-5/Th6.1 and Th13.1; SR3 Defs6.1-6.2/8.1.
This is a component of the jointly scoped full-source/p2/p3 receiver, not a
standalone claim that the partial action slice constructs the whole package.
-/
namespace AASC.SMOriginalFullSR3Source
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMContextAlgebraicReader
  AASC.SMOriginalSR3CarrierIncidence AASC.SMOriginalSR3SourceExtraction
  AASC.SMOriginalSR3OperationObservation AASC.SMOriginalSR3NativeObservation
  AASC.SMOriginalSR3ActionQualification
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R)

/-- Original operator data before qualification.  Its codomain is the SAME
carrier, so its witness reader is not independently selectable. -/
structure OriginalActionOperation (c : CarrierData p) (a : c.AlgebraIndex)
    (input target : SourceSite (programme p)) where
  License : Type
  domain : License → c.V a input → Prop
  action : (licence : License) → (value : c.V a input) →
    domain licence value → c.V a target

/-- Every original context and invoked native use remains an index.  No
context-independence or total licence/domain is inferred. -/
structure OriginalActions (c : CarrierData p) where
  operation : (a : c.AlgebraIndex) → (input : SourceSite (programme p)) →
    (ctx : ClassifiedContext k input.val.1 input.val.2) →
    (target : SourceSite (programme p)) →
    AASC.SMOriginalPSM3ActionBinding.OriginalUse p input target →
    ClassifiedContext k target.val.1 target.val.2 →
    OriginalActionOperation p c a input target

def nativeActions (c : CarrierData p) (raw : OriginalActions p c) :
    AASC.SMOriginalPSM3ActionBinding.RawActions p (nativeFamily c) where
  operation := fun a input ctx target use outCtx =>
    { License := (raw.operation a input ctx target use outCtx).License
      domain := (raw.operation a input ctx target use outCtx).domain
      action := (raw.operation a input ctx target use outCtx).action
      WV := fun _ value r q => c.WV a target outCtx value r q }

theorem native_action_WV_is_same_carrier (c : CarrierData p)
    (raw : OriginalActions p c) (a : c.AlgebraIndex)
    (input : SourceSite (programme p))
    (ctx : ClassifiedContext k input.val.1 input.val.2)
    (target : SourceSite (programme p))
    (use : AASC.SMOriginalPSM3ActionBinding.OriginalUse p input target)
    (outCtx : ClassifiedContext k target.val.1 target.val.2)
    (licence : (raw.operation a input ctx target use outCtx).License) :
    ((nativeActions p c raw).operation a input ctx target use outCtx).WV licence =
      c.WV a target outCtx := rfl

/-- Original conditional domain and witness-square laws of the actual source
operator.  There is no separate reader-compatibility field, native Kact flag,
output-alpha lift, or successful-result selector. -/
structure OriginalActionLaws (c : CarrierData p) (raw : OriginalActions p c) : Prop where
  domain : ∀ a input ctx target use outCtx
    (licence : (raw.operation a input ctx target use outCtx).License) e value,
    c.alpha a input e value →
    ((raw.operation a input ctx target use outCtx).domain licence value ↔
      Nonempty (Σ result : R.E target.val.1 target.val.2,
        actionGraph R (AASC.SMOriginalPSM3ActionBinding.nativeCall p ctx use) e result))
  witness : ∀ a input ctx target use outCtx
    (licence : (raw.operation a input ctx target use outCtx).License) e value,
    c.alpha a input e value →
    ∀ available result,
      actionGraph R (AASC.SMOriginalPSM3ActionBinding.nativeCall p ctx use) e result →
      ∀ r q, (replyEq p r q).r
        (read p ⟨target.val.1,target.val.2,outCtx,result⟩ r q)
        (c.WV a target outCtx
          ((raw.operation a input ctx target use outCtx).action licence value available) r q)

def nativeAdmissible (c : CarrierData p) (raw : OriginalActions p c)
    (laws : OriginalActionLaws p c raw) :
    AASC.SMOriginalPSM3ActionBinding.Admissible p (nativeFamily c)
      (nativeActions p c raw) where
  reader := by
    intro a input ctx target use outCtx licence e value alpha r q
    exact c.witnessLaw a target outCtx e value alpha r q
  domain := laws.domain
  witness := laws.witness

/-- Source component uses have the same carrier-valued codomain as actions.
Their native receipt/PairingValue observers remain separate data. -/
structure OriginalComponents (c : CarrierData p)
    (o : AASC.SMOriginalComponentRefinement.OriginalOperands R) where
  operation : (a : c.AlgebraIndex) → (input : SourceSite (programme p)) →
    (ctx : ClassifiedContext k input.val.1 input.val.2) →
    (target : SourceSite (programme p)) →
    AASC.SMOriginalComponentRefinement.ComponentUse o
      input.val.1 input.val.2 ctx target.val.1 target.val.2 →
    ClassifiedContext k target.val.1 target.val.2 →
    OriginalActionOperation p c a input target

def nativeComponents (c : CarrierData p)
    (o : AASC.SMOriginalComponentRefinement.OriginalOperands R)
    (raw : OriginalComponents p c o) :
    AASC.SMOriginalComponentRefinement.RawComponents p (nativeFamily c) o where
  operation := fun a input ctx target use outCtx =>
    { License := (raw.operation a input ctx target use outCtx).License
      domain := (raw.operation a input ctx target use outCtx).domain
      action := (raw.operation a input ctx target use outCtx).action
      WV := fun _ value r q => c.WV a target outCtx value r q }

theorem native_component_WV_is_same_carrier (c : CarrierData p)
    (o : AASC.SMOriginalComponentRefinement.OriginalOperands R)
    (raw : OriginalComponents p c o) (a : c.AlgebraIndex)
    (input : SourceSite (programme p))
    (ctx : ClassifiedContext k input.val.1 input.val.2)
    (target : SourceSite (programme p))
    (use : AASC.SMOriginalComponentRefinement.ComponentUse o
      input.val.1 input.val.2 ctx target.val.1 target.val.2)
    (outCtx : ClassifiedContext k target.val.1 target.val.2)
    (licence : (raw.operation a input ctx target use outCtx).License) :
    ((nativeComponents p c o raw).operation a input ctx target use outCtx).WV licence =
      c.WV a target outCtx := rfl

/-- These are exactly the old component source witness obligations.  In
particular no native-result/domain-iff law is added to the original 696
component interface.  Actual invocation receipts retain their partiality. -/
structure OriginalComponentSourceLaws (c : CarrierData p)
    (o : AASC.SMOriginalComponentRefinement.OriginalOperands R)
    (raw : OriginalComponents p c o) : Prop where
  actionWitness : ∀ a input ctx target use outCtx
    (licence : (raw.operation a input ctx target use outCtx).License) e value,
    c.alpha a input e value →
    ∀ available result,
      actionGraph R (AASC.SMOriginalComponentRefinement.nativeCall o use) e result →
      ∀ r q, (replyEq p r q).r
        (read p ⟨target.val.1,target.val.2,outCtx,result⟩ r q)
        (c.WV a target outCtx
          ((raw.operation a input ctx target use outCtx).action licence value available) r q)

def nativeComponentLaws (c : CarrierData p)
    (o : AASC.SMOriginalComponentRefinement.OriginalOperands R)
    (raw : OriginalComponents p c o)
    (laws : OriginalComponentSourceLaws p c o raw) :
    AASC.SMOriginalComponentRefinement.OriginalComponentLaws p
      (nativeFamily c) o (nativeComponents p c o raw) where
  reader := by
    intro a input ctx target use outCtx licence e value alpha r q
    exact c.witnessLaw a target outCtx e value alpha r q
  actionWitness := laws.actionWitness

/-- The original module owns its carriers and operators.  Forgetting it forms
the old partial interface literally; it is not an arbitrary old x together
with a post hoc equality of readers or qualifications.  The remaining whole
source graphs are installed over this projection, before p2/p3 reception. -/
structure OriginalAlgRefCore where
  carriers : CarrierData p
  actions : OriginalActions p carriers
  actionLaws : OriginalActionLaws p carriers actions
  operands : AASC.SMOriginalComponentRefinement.OriginalOperands R
  components : OriginalComponents p carriers operands
  componentLaws : OriginalComponentSourceLaws p carriers operands components
  extra : OriginalComponents p carriers (allOriginalTests R)
  extraLaws : OriginalComponentSourceLaws p carriers (allOriginalTests R) extra

def forgottenAlgRef (source : OriginalAlgRefCore p) : AlgRefInput p where
  carriers := source.carriers
  actions := nativeActions p source.carriers source.actions
  actionLaws := nativeAdmissible p source.carriers source.actions source.actionLaws
  operands := source.operands
  components := nativeComponents p source.carriers source.operands source.components
  componentLaws := nativeComponentLaws p source.carriers source.operands
    source.components source.componentLaws
  extra := nativeComponents p source.carriers (allOriginalTests R) source.extra
  extraLaws := nativeComponentLaws p source.carriers (allOriginalTests R)
    source.extra source.extraLaws

theorem forgotten_carrier_is_original (source : OriginalAlgRefCore p) :
    (forgottenAlgRef p source).carriers = source.carriers := rfl

/-- One original pre-effect observer module owns the protocol used by the
algebraic source.  This rules out an independently selected old Protocol plus
a promised reader agreement.  The source authority of OriginalObservers is
still the original conditional input, not a consequence of its Lean type. -/
structure OriginalObservedCore where
  observers : AASC.SMOriginalProbeFactory.OriginalObservers (R := R)
  algebra : OriginalAlgRefCore (AASC.SMOriginalProbeFactory.protocol observers)

def originalProtocol (source : OriginalObservedCore (R := R)) : Protocol R :=
  AASC.SMOriginalProbeFactory.protocol source.observers

def originalAlgRef (source : OriginalObservedCore (R := R)) :
    AlgRefInput (originalProtocol source) :=
  forgottenAlgRef (originalProtocol source) source.algebra

/-- The WHOLE original before-result request family.  The actual observer,
effect, readout order, input, use and original domain receipt remain in it.
This is not a selected array of successful observations or native outcomes. -/
def OriginalRequestFamily (source : OriginalObservedCore (R := R)) : Type :=
  Σ role : LedgerRole, Σ observer : source.observers.Observer role,
    AASC.SMOriginalProbeFactory.Request source.observers role observer

/-- Original operation authority is attached before the result.  This family
is a literal fibre over all requests, not a new admission mask.  Unlicensed
requests and original status-only observations remain in the raw family and
the constructed original protocol; no failure classifier is created. -/
def OriginalLicensedRequestFamily (source : OriginalObservedCore (R := R)) : Type :=
  Σ request : OriginalRequestFamily source,
    AASC.SMOriginalProbeFactory.RawAuthority source.observers
      request.2.2.recipe request.2.2.value request.2.2.domain

def nativeOriginalRequest (source : OriginalObservedCore (R := R))
    (request : OriginalRequestFamily source) :
    AASC.SMOriginalProbeRequest.NativeRequest (originalProtocol source) :=
  AASC.SMOriginalProbeFactory.nativeRequest source.observers request.2.2

/-- A source question BEFORE observer selection and algebraic decomposition.
Its actual effect, order and physical input are fixed.  Different observers
of this programme do not get to choose another native operation. -/
structure OriginalProgramme where
  address : AASC.SMOriginalProbeFactory.Address k
  effect : AASC.SMOriginalProbeFactory.Effect (R := R) address
  order : AASC.SMOriginalProbeFactory.ReadoutOrder effect
  value : R.E address.region address.particle

def OriginalProgramme.frame (programme : OriginalProgramme (R := R)) : SourceFrame R :=
  programme.address.frame programme.value

/-- Exhaustive source-observer/use fibre at the SAME preselected programme.
It does not require an input domain, execution or final result.  Original
status-only and outside-domain observations are therefore retained. -/
structure ProgrammeObserver (source : OriginalObservedCore (R := R))
    (programme : OriginalProgramme (R := R)) (role : LedgerRole)
    (observer : source.observers.Observer role) where
  kind : AASC.SMOriginalProbeFactory.ProbeClass
  classIncidence : source.observers.hasClass observer kind
  admitted : source.observers.admitted observer
  use : source.observers.Use observer kind programme.address programme.effect programme.order

def programmeRecipe (source : OriginalObservedCore (R := R))
    (programme : OriginalProgramme (R := R)) {role : LedgerRole}
    {observer : source.observers.Observer role}
    (use : ProgrammeObserver source programme role observer) :
    AASC.SMOriginalProbeFactory.Recipe source.observers observer :=
  ⟨use.kind,use.classIncidence,use.admitted,programme.address,programme.effect,
    programme.order,use.use⟩

def programmeDomain (source : OriginalObservedCore (R := R))
    (programme : OriginalProgramme (R := R)) {role : LedgerRole}
    {observer : source.observers.Observer role}
    (use : ProgrammeObserver source programme role observer) : Type :=
  AASC.SMOriginalProbeFactory.RawDomain source.observers
    (programmeRecipe source programme use) programme.value

def programmeRequest (source : OriginalObservedCore (R := R))
    (programme : OriginalProgramme (R := R)) {role : LedgerRole}
    {observer : source.observers.Observer role}
    (use : ProgrammeObserver source programme role observer)
    (domain : programmeDomain source programme use) :
    AASC.SMOriginalProbeFactory.Request source.observers role observer :=
  ⟨programmeRecipe source programme use,programme.value,domain⟩

theorem programme_recipe_keeps_effect (source : OriginalObservedCore (R := R))
    (programme : OriginalProgramme (R := R)) {role : LedgerRole}
    {observer : source.observers.Observer role}
    (use : ProgrammeObserver source programme role observer) :
    (programmeRecipe source programme use).effect = programme.effect := rfl

theorem programme_request_keeps_input (source : OriginalObservedCore (R := R))
    (programme : OriginalProgramme (R := R)) {role : LedgerRole}
    {observer : source.observers.Observer role}
    (use : ProgrammeObserver source programme role observer)
    (domain : programmeDomain source programme use) :
    (programmeRequest source programme use domain).value = programme.value := rfl

/-- Complete original raw boundary output at this physical programme: every
original role, observer, class incidence and actual source use participates.
The source rawProfile retains domain, authority, action, extraction and
persistence receipts.  This union is constructed; no adequacy field occurs. -/
def programmeBoundary (source : OriginalObservedCore (R := R))
    (programme : OriginalProgramme (R := R)) (role : LedgerRole)
    (observer : source.observers.Observer role)
    (raw : source.observers.Boundary observer) : Prop :=
  ∃ use : ProgrammeObserver source programme role observer,
    AASC.SMOriginalProbeFactory.rawProfile source.observers programme.frame role
      ⟨observer,programmeRecipe source programme use⟩ raw

def programmeProfile (source : OriginalObservedCore (R := R))
    (programme : OriginalProgramme (R := R)) :
    AASC.SMOriginalProbeFactory.FullProfile source.observers.Observer
      (fun _ observer => Quotient (source.observers.boundaryEq observer)) :=
  fun role observer witness => Nonempty
    (Σ raw : source.observers.Boundary observer,
      PLift (programmeBoundary source programme role observer raw) ×
      PLift (Quotient.mk (source.observers.boundaryEq observer) raw = witness))

def programmeWitness (source : OriginalObservedCore (R := R))
    (programme : OriginalProgramme (R := R)) :
    AASC.SMOriginalProbeFactory.FullWitness source.observers.Observer
      (fun _ observer => Quotient (source.observers.boundaryEq observer)) :=
  Quotient.mk _ (programmeProfile source programme)

/-- The whole source union is EXACTLY the raw information reported by all
computed protocol queries at this SAME programme.  This establishes this
operational coverage equation, not complete SR3 Def7.1 equivalence. -/
theorem programme_boundary_is_all_original_reported_queries
    (source : OriginalObservedCore (R := R)) (programme : OriginalProgramme (R := R))
    (role : LedgerRole) (observer : source.observers.Observer role)
    (raw : source.observers.Boundary observer) :
    programmeBoundary source programme role observer raw ↔
      ∃ use : ProgrammeObserver source programme role observer,
        AASC.SMOriginalProbeFactory.reportsRaw source.observers programme.frame role
          ⟨observer,programmeRecipe source programme use⟩ raw := by
  constructor
  · rintro ⟨use,reported⟩
    exact ⟨use,(AASC.SMOriginalProbeFactory.complete_reader_reports_exact_raw_profile
      source.observers programme.frame role
      ⟨observer,programmeRecipe source programme use⟩ raw).mpr reported⟩
  · rintro ⟨use,reported⟩
    exact ⟨use,(AASC.SMOriginalProbeFactory.complete_reader_reports_exact_raw_profile
      source.observers programme.frame role
      ⟨observer,programmeRecipe source programme use⟩ raw).mp reported⟩

/-- Keep the full dependent original diagnostic sort for each pre-result use.
There is no scalar failure code, classifier, availability assumption or
conversion between unrelated programme status types. -/
def programmeStatusType (source : OriginalObservedCore (R := R))
    (programme : OriginalProgramme (R := R)) {role : LedgerRole}
    {observer : source.observers.Observer role}
    (use : ProgrammeObserver source programme role observer) : Type :=
  source.observers.Status observer use.kind programme.address
    programme.effect programme.order use.use

def programmeStatus (source : OriginalObservedCore (R := R))
    (programme : OriginalProgramme (R := R)) {role : LedgerRole}
    {observer : source.observers.Observer role}
    (use : ProgrammeObserver source programme role observer)
    (status : programmeStatusType source programme use) : Prop :=
  (read (originalProtocol source) programme.frame role
    ⟨observer,programmeRecipe source programme use⟩).status status

def sourceAddress (source : OriginalObservedCore (R := R))
    (input : SourceSite (programme (originalProtocol source)))
    (ctx : ClassifiedContext k input.val.1 input.val.2) :
    AASC.SMOriginalProbeFactory.Address k := ⟨input.val.1,input.val.2,ctx⟩

/-- Interpret actual source syntax, not an opaque AD code accompanied by a
promised matching equation.  Target used-site receipts stay in OriginalUse. -/
def originalActionEffect (source : OriginalObservedCore (R := R))
    {input target : SourceSite (programme (originalProtocol source))}
    (ctx : ClassifiedContext k input.val.1 input.val.2)
    (use : AASC.SMOriginalPSM3ActionBinding.OriginalUse
      (originalProtocol source) input target) :
    AASC.SMOriginalProbeFactory.Effect (R := R) (sourceAddress source input ctx) :=
  match use with
  | .transition (target := target) left right arrow =>
      .transition target.val.2 left right arrow
  | .transport call particle _ => .transport call particle
  | .loop residue => .loop residue

def originalComponentEffect (source : OriginalObservedCore (R := R))
    {input target : SourceSite (programme (originalProtocol source))}
    (ctx : ClassifiedContext k input.val.1 input.val.2)
    (use : AASC.SMOriginalComponentRefinement.ComponentUse
      (originalAlgRef source).operands input.val.1 input.val.2 ctx
      target.val.1 target.val.2) :
    AASC.SMOriginalProbeFactory.Effect (R := R) (sourceAddress source input ctx) :=
  match use with
  | .subcarrier operand => .sourceTest target.val.2
      ((originalAlgRef source).operands.subTest
        input.val.1 input.val.2 ctx target.val.1 target.val.2 operand)
  | .chiral operand => .sourceTest target.val.2
      ((originalAlgRef source).operands.chiralTest
        input.val.1 input.val.2 ctx target.val.1 target.val.2 operand)
  | .probe operand => .sourceTest target.val.2
      ((originalAlgRef source).operands.probeTest
        input.val.1 input.val.2 ctx target.val.1 target.val.2 operand)

def originalOwnedEffect (source : OriginalObservedCore (R := R))
    {input target : SourceSite (programme (originalProtocol source))}
    {ctx : ClassifiedContext k input.val.1 input.val.2}
    (use : OwnedUse (originalProtocol source) (originalAlgRef source) input ctx target) :
    AASC.SMOriginalProbeFactory.Effect (R := R) (sourceAddress source input ctx) :=
  match use with
  | .action use => originalActionEffect source ctx use
  | .component use => originalComponentEffect source ctx use
  | .originalTest test => .sourceTest target.val.2 test

theorem original_owned_effect_has_original_target
    (source : OriginalObservedCore (R := R))
    {input target : SourceSite (programme (originalProtocol source))}
    {ctx : ClassifiedContext k input.val.1 input.val.2}
    (use : OwnedUse (originalProtocol source) (originalAlgRef source) input ctx target) :
    (⟨(originalOwnedEffect source use).target,(originalOwnedEffect source use).particle⟩ :
      Σ U : y.roles.Domain, k.ParticleClass U) = target.val := by
  cases use with
  | action use => cases use <;> rfl
  | component use => cases use <;> rfl
  | originalTest test => rfl

/-- Heterogeneous equality retains dependent target typing; no new target
equality is assumed or produced by selecting a physical result. -/
theorem original_owned_effect_has_original_call
    (source : OriginalObservedCore (R := R))
    {input target : SourceSite (programme (originalProtocol source))}
    {ctx : ClassifiedContext k input.val.1 input.val.2}
    (use : OwnedUse (originalProtocol source) (originalAlgRef source) input ctx target) :
    HEq (originalOwnedEffect source use).call
      (ownedCall (originalProtocol source) (originalAlgRef source) use) := by
  cases use with
  | action use => cases use <;> rfl
  | component use => cases use <;> rfl
  | originalTest test => rfl

/-- A source operation on ACTUAL used carrier sites.  Both original site
receipts, the whole original use and its original algebraic licence precede
observer selection, domain tests and results.  This adds no global used-site
coverage assumption for arbitrary raw physical programmes. -/
structure OriginalCarrierProgramme (source : OriginalObservedCore (R := R))
    (a : source.algebra.carriers.AlgebraIndex) where
  input : SourceSite (programme (originalProtocol source))
  target : SourceSite (programme (originalProtocol source))
  inputContext : ClassifiedContext k input.val.1 input.val.2
  outputContext : ClassifiedContext k target.val.1 target.val.2
  use : OwnedUse (originalProtocol source) (originalAlgRef source)
    input inputContext target
  licence : (ownedOperation (originalProtocol source) (originalAlgRef source)
    a use outputContext).License
  order : AASC.SMOriginalProbeFactory.ReadoutOrder (originalOwnedEffect source use)
  value : R.E input.val.1 input.val.2

def carrierProgramme (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (original : OriginalCarrierProgramme source a) : OriginalProgramme (R := R) where
  address := sourceAddress source original.input original.inputContext
  effect := originalOwnedEffect source original.use
  order := original.order
  value := original.value

/-- The native declaration is CONSTRUCTED from the source opcode and the
actual source observer/use of its already fixed programme.  The entire
programme is used for source predicates; this selected query is only its
legacy receiving coordinate. -/
def carrierProgrammeDeclaration (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (original : OriginalCarrierProgramme source a) {role : LedgerRole}
    {observer : source.observers.Observer role}
    (use : ProgrammeObserver source (carrierProgramme source original) role observer) :
    OperationDeclaration (originalProtocol source) (originalAlgRef source) a where
  input := original.input
  target := original.target
  inputContext := original.inputContext
  outputContext := original.outputContext
  role := role
  query := ⟨observer,programmeRecipe source (carrierProgramme source original) use⟩
  use := original.use

def carrierProgrammeLicence (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (original : OriginalCarrierProgramme source a) {role : LedgerRole}
    {observer : source.observers.Observer role}
    (use : ProgrammeObserver source (carrierProgramme source original) role observer) :
    (OperationDeclaration.algebraic (originalProtocol source) (originalAlgRef source) a
      (carrierProgrammeDeclaration source original use)).License := original.licence

/-- The original SUBCARRIER operand, not an unrelated member predicate and
a later qualification flag.  Its source and algebraic subledgers share the
same carrier/alpha family.  They are raw and can fail the fixed source tests.
The actual source sub-test, contexts and original licence are retained before
an observer, an available input or an outcome is selected. -/
structure OriginalSourceSubledger (source : OriginalObservedCore (R := R))
    (a : source.algebra.carriers.AlgebraIndex) where
  input : SourceSite (programme (originalProtocol source))
  target : SourceSite (programme (originalProtocol source))
  inputContext : ClassifiedContext k input.val.1 input.val.2
  outputContext : ClassifiedContext k target.val.1 target.val.2
  operand : (originalAlgRef source).operands.Sub
    input.val.1 input.val.2 inputContext target.val.1 target.val.2
  licence : (ownedOperation (originalProtocol source) (originalAlgRef source) a
    (input := input) (target := target) (ctx := inputContext)
    (.component (.subcarrier operand)) outputContext).License
  order : AASC.SMOriginalProbeFactory.ReadoutOrder
    (originalOwnedEffect source (input := input) (target := target)
      (ctx := inputContext) (.component (.subcarrier operand)))
  value : R.E input.val.1 input.val.2
  sourceMember : (site : SourceSite (programme (originalProtocol source))) →
    R.E site.val.1 site.val.2 → Prop
  algebraicMember : (site : SourceSite (programme (originalProtocol source))) →
    source.algebra.carriers.V a site → Prop

def subledgerProgramme (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a) : OriginalCarrierProgramme source a where
  input := subledger.input
  target := subledger.target
  inputContext := subledger.inputContext
  outputContext := subledger.outputContext
  use := .component (.subcarrier subledger.operand)
  licence := subledger.licence
  order := subledger.order
  value := subledger.value

/-- Actual restricted comparison span, computed from the original alpha and
BOTH original membership receipts.  No inverse, surjectivity or raw-output
alpha attainment is assumed or selected. -/
def subledgerAlpha (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a)
    (site : SourceSite (programme (originalProtocol source)))
    (e : R.E site.val.1 site.val.2) (v : source.algebra.carriers.V a site) : Type :=
  source.algebra.carriers.alpha a site e v ×
    (PLift (subledger.sourceMember site e) × PLift (subledger.algebraicMember site v))

def nativeSubledgerDeclaration (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a) {role : LedgerRole}
    {observer : source.observers.Observer role}
    (use : ProgrammeObserver source
      (carrierProgramme source (subledgerProgramme source subledger)) role observer) :
    SubcarrierDeclaration (originalProtocol source) (originalAlgRef source) a where
  operation := carrierProgrammeDeclaration source (subledgerProgramme source subledger) use
  member := subledger.algebraicMember

theorem native_subledger_uses_same_source_membership
    (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a) {role : LedgerRole}
    {observer : source.observers.Observer role}
    (use : ProgrammeObserver source
      (carrierProgramme source (subledgerProgramme source subledger)) role observer) :
    (nativeSubledgerDeclaration source subledger use).member = subledger.algebraicMember := rfl

/-- These are FIXED source obligations on the original raw graphs, not raw
fields asserting a native Ksub flag.  The final Ksub predicate must ALSO
include source restriction/continuation, standing relevance and role duties;
the action slice here is not claimed as whole Ksub. -/
def sourceSubledgerAlphaCorresponds (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a) : Prop :=
  ∀ site e v, source.algebra.carriers.alpha a site e v →
    (subledger.sourceMember site e ↔ subledger.algebraicMember site v)

def sourceSubledgerActionInvariant (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a)
    (arguments : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a) :
    Prop :=
  ∀ code : ActionCode (originalProtocol source) (originalAlgRef source) a arguments,
    let slot := actionSlot (originalProtocol source) (originalAlgRef source) a arguments code
    let licence := countedLicence (originalProtocol source) (originalAlgRef source) a arguments code
    ∀ value, subledger.algebraicMember slot.input value →
      ∀ available : (originalOperator (originalProtocol source) (originalAlgRef source)
        a slot).domain licence value,
      subledger.algebraicMember slot.target
        ((originalOperator (originalProtocol source) (originalAlgRef source)
          a slot).action licence value available)

def sourceSubledgerNativeActionInvariant (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a)
    (arguments : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a) :
    Prop :=
  ∀ code : ActionCode (originalProtocol source) (originalAlgRef source) a arguments,
    let slot := actionSlot (originalProtocol source) (originalAlgRef source) a arguments code
    ∀ e result, subledger.sourceMember slot.input e →
      actionGraph R
        (AASC.SMOriginalPSM3ActionBinding.nativeCall (originalProtocol source)
          slot.inputContext slot.use) e result →
      subledger.sourceMember slot.target result

/-- The other source modules are received on the literal carrier/protocol
already constructed above.  Their original physical qualifications remain
explicit source inputs to the later fixed predicates; no old-point cast,
native S3 flag, finished SM table or comparison equation occurs here. -/
structure OriginalObservedSource where
  core : OriginalObservedCore (R := R)
  context : SourceContext core.algebra.carriers
  Z : Type
  C : AbelianRefinement (SourceChargeSite (originalProtocol core)
    (originalAlgRef core) context)
  F : OriginalResidualCarriers (sourcePreparation context) Z
  fullV : OriginalFullV (sourcePreparation context) Z F


/-- Actual restricted source and algebraic carriers. These are subtype
constructions on the SAME source members; neither adds a representative,
selector, output-alpha lift, nontriviality test or physical existence claim. -/
def subledgerSourceCarrier (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a)
    (site : SourceSite (programme (originalProtocol source))) :=
  { value : R.E site.val.1 site.val.2 // subledger.sourceMember site value }

def subledgerAlgebraicCarrier (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a)
    (site : SourceSite (programme (originalProtocol source))) :=
  { value : source.algebra.carriers.V a site // subledger.algebraicMember site value }

/-- Restriction of alpha to the actual two subcarriers. Inclusion is simply
Subtype.val. Original membership agreement/saturation is a distinct source
standing duty; no whole Ksub is inferred from this restricted relation. -/
def subledgerCarrierAlpha (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a)
    (site : SourceSite (programme (originalProtocol source)))
    (e : subledgerSourceCarrier source subledger site)
    (v : subledgerAlgebraicCarrier source subledger site) : Type :=
  source.algebra.carriers.alpha a site e.val v.val

/-- The restricted native graph is the ORIGINAL graph on included values.
It retains the full result and graph receipt, not merely reported support. -/
def subledgerNativeGraph (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a)
    (arguments : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a arguments)
    (e : subledgerSourceCarrier source subledger
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input)
    (out : subledgerSourceCarrier source subledger
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).target) : Type :=
  actionGraph R (AASC.SMOriginalPSM3ActionBinding.nativeCall (originalProtocol source)
    (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).inputContext
    (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).use)
    e.val out.val

/-- PSM3 Def7.1's ORIGINAL admitted invariance input produces an actual
restricted native result. The result is supplied by its original operation
receipt; no result is selected from a Nonempty proposition. -/
def restrictSubledgerNativeResult (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a)
    (arguments : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (invariant : sourceSubledgerNativeActionInvariant source subledger arguments)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a arguments)
    (e : subledgerSourceCarrier source subledger
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input)
    (out : R.E
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).target.val.1
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).target.val.2)
    (receipt : actionGraph R
      (AASC.SMOriginalPSM3ActionBinding.nativeCall (originalProtocol source)
        (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).inputContext
        (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).use)
      e.val out) : subledgerSourceCarrier source subledger
        (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).target :=
  ⟨out,invariant code e.val out e.property receipt⟩

/-- Algebraic restriction at the SAME retained original licence and domain.
Membership of the computed value is derived from original invariance. -/
def subledgerActionDomain (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a)
    (arguments : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a arguments)
    (v : subledgerAlgebraicCarrier source subledger
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input) : Prop :=
  (originalOperator (originalProtocol source) (originalAlgRef source) a
    (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code)).domain
    (countedLicence (originalProtocol source) (originalAlgRef source) a arguments code) v.val

def subledgerAction (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a)
    (arguments : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (invariant : sourceSubledgerActionInvariant source subledger arguments)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a arguments)
    (v : subledgerAlgebraicCarrier source subledger
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input)
    (available : subledgerActionDomain source subledger arguments code v) :
    subledgerAlgebraicCarrier source subledger
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).target :=
  ⟨(originalOperator (originalProtocol source) (originalAlgRef source) a
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code)).action
      (countedLicence (originalProtocol source) (originalAlgRef source) a arguments code)
      v.val available,
    invariant code v.val v.property available⟩

/-- Inclusion intertwines the actual partial operations, at every original
transition, first-order transport and holonomy argument. -/
theorem restricted_action_inclusion_commutes (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a)
    (arguments : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (invariant : sourceSubledgerActionInvariant source subledger arguments)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a arguments)
    (v : subledgerAlgebraicCarrier source subledger
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input)
    (available : subledgerActionDomain source subledger arguments code v) :
    (subledgerAction source subledger arguments invariant code v available).val =
      (originalOperator (originalProtocol source) (originalAlgRef source) a
        (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code)).action
        (countedLicence (originalProtocol source) (originalAlgRef source) a arguments code)
        v.val available := rfl

/-- The constructed restriction has EXACTLY the original partial native
availability on actual restricted alpha-related inputs. Original native
invariance is used only to construct the output membership proof. -/
theorem restricted_action_domain_iff_native (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a)
    (arguments : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (nativeInvariant : sourceSubledgerNativeActionInvariant source subledger arguments)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a arguments)
    (e : subledgerSourceCarrier source subledger
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input)
    (v : subledgerAlgebraicCarrier source subledger
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input)
    (alpha : subledgerCarrierAlpha source subledger _ e v) :
    subledgerActionDomain source subledger arguments code v ↔
      Nonempty (Σ out : subledgerSourceCarrier source subledger
        (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).target,
        subledgerNativeGraph source subledger arguments code e out) := by
  let slot := actionSlot (originalProtocol source) (originalAlgRef source) a arguments code
  let licence := countedLicence (originalProtocol source) (originalAlgRef source) a arguments code
  have domain := (originalAlgRef source).actionLaws.domain a slot.input slot.inputContext
    slot.target slot.use slot.outputContext licence e.val v.val alpha
  constructor
  · intro available
    rcases domain.mp available with ⟨out,receipt⟩
    exact ⟨⟨restrictSubledgerNativeResult source subledger arguments nativeInvariant
      code e out receipt,receipt⟩⟩
  · rintro ⟨out,receipt⟩
    exact domain.mpr ⟨⟨out.val,receipt⟩⟩

/-- Every original neutral query sees the same full reply after restriction.
No output alpha is needed: the ambient original source action law applies to
this exact input, licence, availability and supplied native result receipt. -/
theorem restricted_action_preserves_all_original_readouts
    (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (subledger : OriginalSourceSubledger source a)
    (arguments : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (invariant : sourceSubledgerActionInvariant source subledger arguments)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a arguments)
    (e : subledgerSourceCarrier source subledger
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input)
    (v : subledgerAlgebraicCarrier source subledger
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input)
    (alpha : subledgerCarrierAlpha source subledger _ e v)
    (available : subledgerActionDomain source subledger arguments code v)
    (out : subledgerSourceCarrier source subledger
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).target)
    (receipt : subledgerNativeGraph source subledger arguments code e out)
    (role : LedgerRole) (query : (originalProtocol source).AD role) :
    (replyEq (originalProtocol source) role query).r
      (read (originalProtocol source)
        ⟨(actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).target.val.1,
         (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).target.val.2,
         (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).outputContext,
         out.val⟩ role query)
      (source.algebra.carriers.WV a
        (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).target
        (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).outputContext
        (subledgerAction source subledger arguments invariant code v available).val role query) := by
  let slot := actionSlot (originalProtocol source) (originalAlgRef source) a arguments code
  let licence := countedLicence (originalProtocol source) (originalAlgRef source) a arguments code
  exact (originalAlgRef source).actionLaws.witness a slot.input slot.inputContext
    slot.target slot.use slot.outputContext licence e.val v.val alpha available out.val receipt role query


/-- The complete CURRENT original reply family at a site, including every
classified context, original role and typed source query. This is a concrete
observation quotient, not an asserted fullSR3/standing equivalence: separate
use/domain/authority and the higher15-column source maps remain distinct. -/
def SubledgerReplyProfile (source : OriginalObservedCore (R := R))
    (site : SourceSite (programme (originalProtocol source))) : Type :=
  (ctx : ClassifiedContext k site.val.1 site.val.2) → (role : LedgerRole) →
    (query : (originalProtocol source).AD role) → Reply (originalProtocol source) role query

def subledgerReplyEq (source : OriginalObservedCore (R := R))
    (site : SourceSite (programme (originalProtocol source))) :
    Setoid (SubledgerReplyProfile source site) where
  r := fun left right => ∀ ctx role query,
    (replyEq (originalProtocol source) role query).r
      (left ctx role query) (right ctx role query)
  iseqv := ⟨fun _ _ _ _ => (replyEq (originalProtocol source) _ _).iseqv.refl _,
    fun h ctx role query => (replyEq (originalProtocol source) role query).iseqv.symm
      (h ctx role query),
    fun h g ctx role query => (replyEq (originalProtocol source) role query).iseqv.trans
      (h ctx role query) (g ctx role query)⟩

def sourceSubledgerReplyClass (source : OriginalObservedCore (R := R))
    (site : SourceSite (programme (originalProtocol source)))
    (value : R.E site.val.1 site.val.2) : Quotient (subledgerReplyEq source site) :=
  Quotient.mk _ (fun ctx role query =>
    read (originalProtocol source) ⟨site.val.1,site.val.2,ctx,value⟩ role query)

def algebraicSubledgerReplyClass (source : OriginalObservedCore (R := R))
    (a : source.algebra.carriers.AlgebraIndex)
    (site : SourceSite (programme (originalProtocol source)))
    (value : source.algebra.carriers.V a site) : Quotient (subledgerReplyEq source site) :=
  Quotient.mk _ (source.algebra.carriers.WV a site · value)

/-- The common quotient class is DERIVED from the actual all-query source
witness law. It is not a received member-agreement or desired Ksub field. -/
theorem original_alpha_has_same_reply_class (source : OriginalObservedCore (R := R))
    (a : source.algebra.carriers.AlgebraIndex)
    (site : SourceSite (programme (originalProtocol source)))
    (e : R.E site.val.1 site.val.2) (v : source.algebra.carriers.V a site)
    (alpha : source.algebra.carriers.alpha a site e v) :
    sourceSubledgerReplyClass source site e =
      algebraicSubledgerReplyClass source a site v := by
  apply Quotient.sound
  intro ctx role query
  exact source.algebra.carriers.witnessLaw a site ctx e v alpha role query

/-- Bind both memberships to ONE source-owned subset of this actual reply
quotient. All physical opcode, context, original licence, order and input
fields are retained. The arbitrary predecessor memberships are not used.
This constructs quotient saturation and alpha agreement at the COVERED
reply scope. It does not certify standing, relevance, invariance, admission
or whole original source completeness by the existence of an arbitrary set. -/
def bindSubledgerToOriginalReplies (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (raw : OriginalSourceSubledger source a)
    (member : (site : SourceSite (programme (originalProtocol source))) →
      Quotient (subledgerReplyEq source site) → Prop) : OriginalSourceSubledger source a :=
  { raw with
    sourceMember := fun site value => member site (sourceSubledgerReplyClass source site value)
    algebraicMember := fun site value => member site (algebraicSubledgerReplyClass source a site value) }

theorem bound_subledger_members_agree_along_original_alpha
    (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (raw : OriginalSourceSubledger source a)
    (member : (site : SourceSite (programme (originalProtocol source))) →
      Quotient (subledgerReplyEq source site) → Prop) :
    sourceSubledgerAlphaCorresponds source (bindSubledgerToOriginalReplies source raw member) := by
  intro site e v alpha
  change member site (sourceSubledgerReplyClass source site e) ↔
    member site (algebraicSubledgerReplyClass source a site v)
  rw [original_alpha_has_same_reply_class source a site e v alpha]

/-- The constructed source membership descends under the concrete all-reply
comparison. This is the quotient-stability consequence, not identification
with any larger original source comparison family. -/
theorem bound_source_membership_descends
    (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex}
    (raw : OriginalSourceSubledger source a)
    (member : (site : SourceSite (programme (originalProtocol source))) →
      Quotient (subledgerReplyEq source site) → Prop)
    (site : SourceSite (programme (originalProtocol source)))
    (left right : R.E site.val.1 site.val.2)
    (comparison : ∀ ctx role query,
      (replyEq (originalProtocol source) role query).r
        (read (originalProtocol source) ⟨site.val.1,site.val.2,ctx,left⟩ role query)
        (read (originalProtocol source) ⟨site.val.1,site.val.2,ctx,right⟩ role query)) :
    (bindSubledgerToOriginalReplies source raw member).sourceMember site left ↔
      (bindSubledgerToOriginalReplies source raw member).sourceMember site right := by
  have classes : sourceSubledgerReplyClass source site left =
      sourceSubledgerReplyClass source site right := Quotient.sound comparison
  change member site (sourceSubledgerReplyClass source site left) ↔
    member site (sourceSubledgerReplyClass source site right)
  rw [classes]


/-- The ORIGINAL full PSM3 carrier realization, received from the earlier
source module under PSM3Defs4.1-4.3/Th5.2 and CSP-R2.4. This omitted source
interface is stronger than the partial protocol-reply law; it is NOT derived
from that law. The original admitted context fibre is retained explicitly,
without extending to every possible ClassifiedContext or assuming occupancy.
No native Ksub/S3/comparison flag or inverse/total alpha occurs. -/
structure OriginalCarrierWitnesses (source : OriginalObservedCore (R := R)) where
  Context : SourceSite (programme (originalProtocol source)) → Type
  context : {site : SourceSite (programme (originalProtocol source))} →
    Context site → ClassifiedContext k site.val.1 site.val.2
  WV : (a : source.algebra.carriers.AlgebraIndex) →
    (site : SourceSite (programme (originalProtocol source))) →
    Context site → source.algebra.carriers.V a site →
    AASC.SMOriginalProbeFactory.FullWitness source.observers.Observer
      (fun _ observer => Quotient (source.observers.boundaryEq observer))
  witnessLaw : ∀ a site (ctx : Context site) e v,
    source.algebra.carriers.alpha a site e v →
    AASC.SMOriginalProbeFactory.originalWitness source.observers
      ⟨site.val.1,site.val.2,context ctx,e⟩ = WV a site ctx v

/-- This profile uses the ACTUAL original A4 whole-witness quotient at each
admitted source context. It is not the existential programme-boundary union
or a new free quotient. A full-source completeness claim still requires that
these are the earlier module's original complete context fibres. -/
def OriginalWholeCarrierProfile (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source)
    (site : SourceSite (programme (originalProtocol source))) : Type :=
  original.Context site →
    AASC.SMOriginalProbeFactory.FullWitness source.observers.Observer
      (fun _ observer => Quotient (source.observers.boundaryEq observer))

def originalSourceCarrierProfile (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source)
    (site : SourceSite (programme (originalProtocol source)))
    (e : R.E site.val.1 site.val.2) : OriginalWholeCarrierProfile source original site :=
  fun ctx => AASC.SMOriginalProbeFactory.originalWitness source.observers
    ⟨site.val.1,site.val.2,original.context ctx,e⟩

def originalAlgebraicCarrierProfile (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source)
    (a : source.algebra.carriers.AlgebraIndex)
    (site : SourceSite (programme (originalProtocol source)))
    (v : source.algebra.carriers.V a site) : OriginalWholeCarrierProfile source original site :=
  fun ctx => original.WV a site ctx v

/-- Profile equality follows from the ORIGINAL full-source realization law
at each supplied context. It does not infer that law from p.read, or identify
unrelated source presentations or their raw histories/domains. -/
theorem original_alpha_preserves_whole_carrier_profile
    (source : OriginalObservedCore (R := R)) (original : OriginalCarrierWitnesses source)
    (a : source.algebra.carriers.AlgebraIndex)
    (site : SourceSite (programme (originalProtocol source)))
    (e : R.E site.val.1 site.val.2) (v : source.algebra.carriers.V a site)
    (alpha : source.algebra.carriers.alpha a site e v) :
    originalSourceCarrierProfile source original site e =
      originalAlgebraicCarrierProfile source original a site v := by
  funext ctx
  exact original.witnessLaw a site ctx e v alpha

/-- The actual source subledger subset acts on ONE whole original profile,
not on separately chosen E/V membership predicates. Contexts remain in that
profile; no new forall-context membership condition or uniform selector is
introduced. Existence of a subset does not certify its standing relevance. -/
def bindSubledgerToWholeOriginalSource (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex}
    (raw : OriginalSourceSubledger source a)
    (member : (site : SourceSite (programme (originalProtocol source))) →
      OriginalWholeCarrierProfile source original site → Prop) :
    OriginalSourceSubledger source a :=
  { raw with
    sourceMember := fun site e => member site (originalSourceCarrierProfile source original site e)
    algebraicMember := fun site v =>
      member site (originalAlgebraicCarrierProfile source original a site v) }

theorem whole_source_subledger_members_agree_along_alpha
    (source : OriginalObservedCore (R := R)) (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex}
    (raw : OriginalSourceSubledger source a)
    (member : (site : SourceSite (programme (originalProtocol source))) →
      OriginalWholeCarrierProfile source original site → Prop) :
    sourceSubledgerAlphaCorresponds source
      (bindSubledgerToWholeOriginalSource source original raw member) := by
  intro site e v alpha
  change member site (originalSourceCarrierProfile source original site e) ↔
    member site (originalAlgebraicCarrierProfile source original a site v)
  rw [original_alpha_preserves_whole_carrier_profile source original a site e v alpha]

theorem whole_source_subledger_membership_descends
    (source : OriginalObservedCore (R := R)) (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex}
    (raw : OriginalSourceSubledger source a)
    (member : (site : SourceSite (programme (originalProtocol source))) →
      OriginalWholeCarrierProfile source original site → Prop)
    (site : SourceSite (programme (originalProtocol source)))
    (left right : R.E site.val.1 site.val.2)
    (comparison : originalSourceCarrierProfile source original site left =
      originalSourceCarrierProfile source original site right) :
    (bindSubledgerToWholeOriginalSource source original raw member).sourceMember site left ↔
      (bindSubledgerToWholeOriginalSource source original raw member).sourceMember site right := by
  change member site (originalSourceCarrierProfile source original site left) ↔
    member site (originalSourceCarrierProfile source original site right)
  rw [comparison]

/-- Physical source opcode and its original operation licence are unchanged
by the binding. This is a projection proof, not opcode/subledger semantics
or proof of boundary relevance, full continuation or the remaining Ksub roles. -/
theorem whole_source_binding_retains_original_operand
    (source : OriginalObservedCore (R := R)) (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex}
    (raw : OriginalSourceSubledger source a)
    (member : (site : SourceSite (programme (originalProtocol source))) →
      OriginalWholeCarrierProfile source original site → Prop) :
    (bindSubledgerToWholeOriginalSource source original raw member).operand = raw.operand := rfl


/-- Original formed-subcarrier source carriers and their actual inclusion
spans, fixed before the five PSM3 tests. Native membership is computed as
these spans' images. We do not postulate an inclusion inverse or select a
source representative from an image-membership proposition. -/
structure OriginalSubcarrierSpan (source : OriginalObservedCore (R := R))
    (a : source.algebra.carriers.AlgebraIndex) where
  E : SourceSite (programme (originalProtocol source)) → Type
  V : SourceSite (programme (originalProtocol source)) → Type
  includeE : (site : SourceSite (programme (originalProtocol source))) →
    E site → R.E site.val.1 site.val.2
  includeV : (site : SourceSite (programme (originalProtocol source))) →
    V site → source.algebra.carriers.V a site
  alpha : (site : SourceSite (programme (originalProtocol source))) →
    E site → V site → Type

def originalSubSourceMember (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex} (span : OriginalSubcarrierSpan source a)
    (site : SourceSite (programme (originalProtocol source)))
    (e : R.E site.val.1 site.val.2) : Prop :=
  ∃ original : span.E site, span.includeE site original = e

def originalSubAlgebraicMember (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex} (span : OriginalSubcarrierSpan source a)
    (site : SourceSite (programme (originalProtocol source)))
    (v : source.algebra.carriers.V a site) : Prop :=
  ∃ original : span.V site, span.includeV site original = v

/-- The source-owned original Sub invocation has no independently selectable
member predicates. Its actual native operand, licence, contexts, order and
input are retained. Standing is NOT inferred from this raw record's type. -/
structure OriginalFormedSubcarrier (source : OriginalObservedCore (R := R))
    (a : source.algebra.carriers.AlgebraIndex) where
  span : OriginalSubcarrierSpan source a
  input : SourceSite (programme (originalProtocol source))
  target : SourceSite (programme (originalProtocol source))
  inputContext : ClassifiedContext k input.val.1 input.val.2
  outputContext : ClassifiedContext k target.val.1 target.val.2
  operand : (originalAlgRef source).operands.Sub
    input.val.1 input.val.2 inputContext target.val.1 target.val.2
  licence : (ownedOperation (originalProtocol source) (originalAlgRef source) a
    (input := input) (target := target) (ctx := inputContext)
    (.component (.subcarrier operand)) outputContext).License
  order : AASC.SMOriginalProbeFactory.ReadoutOrder
    (originalOwnedEffect source (input := input) (target := target)
      (ctx := inputContext) (.component (.subcarrier operand)))
  value : R.E input.val.1 input.val.2

/-- The old declaration is CONSTRUCTED from the original formed source
fibre. Both member predicates are its inclusion images; the raw fibre and
its own source witnesses remain the index of every counted receiving use. -/
def formedSubledger (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a) :
    OriginalSourceSubledger source a where
  input := sub.input
  target := sub.target
  inputContext := sub.inputContext
  outputContext := sub.outputContext
  operand := sub.operand
  licence := sub.licence
  order := sub.order
  value := sub.value
  sourceMember := originalSubSourceMember source sub.span
  algebraicMember := originalSubAlgebraicMember source sub.span

/-- Actual native formation graph on the SOURCE subcarrier states. It is
computed by the original Sub test at their inclusions, not a free new graph
label plus a premise saying it agrees with R.ActTest. Availability, authority,
extraction and original persistence are retained separately in the actual
observer execution below. -/
def formedSubNativeGraph (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (input : sub.span.E sub.input) (output : sub.span.E sub.target) : Type :=
  actionGraph R
    (AASC.SMOriginalComponentRefinement.nativeCall (originalAlgRef source).operands
      (.subcarrier sub.operand))
    (sub.span.includeE sub.input input) (sub.span.includeE sub.target output)

/-- Restriction/continuation uses are the actual admitted original counted
arguments. On each source-state fibre, the restricted relation is its actual
ambient operation on inclusions. No relation is turned into a selector. -/
def formedSubActionGraph (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (arguments : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a arguments)
    (input : sub.span.E
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input)
    (output : sub.span.E
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).target) : Type :=
  actionGraph R
    (AASC.SMOriginalPSM3ActionBinding.nativeCall (originalProtocol source)
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).inputContext
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).use)
    (sub.span.includeE
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input input)
    (sub.span.includeE
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).target output)

/-- This is an ACTUAL original observer-use on this source fibre's Sub
operation, before selecting a domain or outcome. It retains its dependent
source kind, original authority/extraction/persistence types. A bare observer
occurrence is not itself a relevance/standing proof. -/
abbrev FormedSubObserver (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (role : LedgerRole) (observer : source.observers.Observer role) :=
  ProgrammeObserver source (carrierProgramme source (subledgerProgramme source
    (formedSubledger source sub))) role observer

/-- Interpretation of the actual source Sub invocation on any ORIGINAL
subcarrier input. The test programme and source use stay fixed; only its
original input value changes. Native partial domain is still required. -/
def formedSubRequest (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    {role : LedgerRole} {observer : source.observers.Observer role}
    (use : FormedSubObserver source sub role observer) (input : sub.span.E sub.input)
    (domain : AASC.SMOriginalProbeFactory.RawDomain source.observers
      (programmeRecipe source (carrierProgramme source (subledgerProgramme source
        (formedSubledger source sub))) use) (sub.span.includeE sub.input input)) :
    AASC.SMOriginalProbeFactory.Request source.observers role observer :=
  ⟨programmeRecipe source (carrierProgramme source (subledgerProgramme source
    (formedSubledger source sub))) use,sub.span.includeE sub.input input,domain⟩

/-- Entire original source execution on this formed fibre: actual authority,
result/context, original native action, original extraction and persistence
remain together. The output's SOURCE subcarrier representative is retained;
its inclusion equation binds the actual native result, not only a coefficient
or a selected boundary support projection. -/
structure FormedSubExecution (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    {role : LedgerRole} {observer : source.observers.Observer role}
    (use : FormedSubObserver source sub role observer) (input : sub.span.E sub.input)
    (domain : AASC.SMOriginalProbeFactory.RawDomain source.observers
      (programmeRecipe source (carrierProgramme source (subledgerProgramme source
        (formedSubledger source sub))) use) (sub.span.includeE sub.input input)) where
  execution : AASC.SMOriginalProbeFactory.Execution source.observers
    (formedSubRequest source sub use input domain)
  output : sub.span.E sub.target
  outputIncidence : execution.result.response = sub.span.includeE sub.target output

/-- The full old native declaration is a literal forgetful image of the SAME
formed-source fibre and exact original observer/use. -/
def formedNativeSubDeclaration (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    {role : LedgerRole} {observer : source.observers.Observer role}
    (use : FormedSubObserver source sub role observer) :
    SubcarrierDeclaration (originalProtocol source) (originalAlgRef source) a :=
  nativeSubledgerDeclaration source (formedSubledger source sub) use

theorem formed_native_member_is_original_inclusion_image
    (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    {role : LedgerRole} {observer : source.observers.Observer role}
    (use : FormedSubObserver source sub role observer)
    (site : SourceSite (programme (originalProtocol source)))
    (v : source.algebra.carriers.V a site) :
    (formedNativeSubDeclaration source sub use).member site v ↔
      ∃ original : sub.span.V site, sub.span.includeV site original = v := Iff.rfl

theorem formed_native_opcode_is_original
    (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    {role : LedgerRole} {observer : source.observers.Observer role}
    (use : FormedSubObserver source sub role observer) :
    (formedNativeSubDeclaration source sub use).operation.use =
      .component (.subcarrier sub.operand) := rfl

/-- Source S and algebraic W restriction spans are retained at ACTUAL
included inputs; this is not an alpha preimage of every ambient value. -/
def FormedSubAlphaIncludes (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a) : Type :=
  ∀ site e v, sub.span.alpha site e v →
    source.algebra.carriers.alpha a site
      (sub.span.includeE site e) (sub.span.includeV site v)

theorem formed_subcarrier_inclusion_preserves_original_readouts
    (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (originalLaw : FormedSubAlphaIncludes source sub)
    (site : SourceSite (programme (originalProtocol source)))
    (ctx : ClassifiedContext k site.val.1 site.val.2)
    (e : sub.span.E site) (v : sub.span.V site) (alpha : sub.span.alpha site e v)
    (role : LedgerRole) (query : (originalProtocol source).AD role) :
    (replyEq (originalProtocol source) role query).r
      (read (originalProtocol source)
        ⟨site.val.1,site.val.2,ctx,sub.span.includeE site e⟩ role query)
      (source.algebra.carriers.WV a site ctx (sub.span.includeV site v) role query) :=
  source.algebra.carriers.witnessLaw a site ctx _ _
    (originalLaw site e v alpha) role query


/-- The actual source-subcarrier response kernel: extra raw S labels collapse
exactly when the supplied ORIGINAL source-context/observer profiles agree.
The kernel is computed from the included source states, not freely supplied.
Scope is that original supplied response target; activity/domain/graph/fullT
coverage is NOT inferred merely from the boundary-profile record type. -/
def formedSubResponseKernel (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (site : SourceSite (programme (originalProtocol source))) : Setoid (sub.span.E site) where
  r := fun left right =>
    originalSourceCarrierProfile source original site (sub.span.includeE site left) =
      originalSourceCarrierProfile source original site (sub.span.includeE site right)
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h g => h.trans g⟩

abbrev FormedSubResponseQuotient (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (site : SourceSite (programme (originalProtocol source))) :=
  Quotient (formedSubResponseKernel source original sub site)

/-- The actual image in the original response-profile quotient, not an
arbitrarily chosen ambient subset or equality with all raw representatives. -/
def FormedSubResponseImage (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (site : SourceSite (programme (originalProtocol source))) :=
  { profile : OriginalWholeCarrierProfile source original site //
    ∃ state : sub.span.E site,
      originalSourceCarrierProfile source original site (sub.span.includeE site state) = profile }

/-- Canonical source quotient comparison. Only a quotient representative is
eliminated by Quotient.lift; no raw representative is selected in the other
direction and no original operation is invented. -/
def formedSubQuotientToImage (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (site : SourceSite (programme (originalProtocol source))) :
    FormedSubResponseQuotient source original sub site →
      FormedSubResponseImage source original sub site :=
  Quotient.lift
    (fun state => ⟨originalSourceCarrierProfile source original site
      (sub.span.includeE site state),⟨state,rfl⟩⟩)
    (fun _ _ comparison => Subtype.ext comparison)

theorem formed_subquotient_identifies_exactly_same_responses
    (source : OriginalObservedCore (R := R)) (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (site : SourceSite (programme (originalProtocol source)))
    (left right : sub.span.E site) :
    Quotient.mk (formedSubResponseKernel source original sub site) left =
      Quotient.mk (formedSubResponseKernel source original sub site) right ↔
    originalSourceCarrierProfile source original site (sub.span.includeE site left) =
      originalSourceCarrierProfile source original site (sub.span.includeE site right) := by
  constructor
  · intro same
    exact Quotient.exact same
  · intro same
    exact Quotient.sound same

theorem formed_subquotient_comparison_is_injective
    (source : OriginalObservedCore (R := R)) (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (site : SourceSite (programme (originalProtocol source))) :
    ∀ left right : FormedSubResponseQuotient source original sub site,
      formedSubQuotientToImage source original sub site left =
        formedSubQuotientToImage source original sub site right → left = right := by
  intro left
  refine Quotient.inductionOn left ?_
  intro l right
  refine Quotient.inductionOn right ?_
  intro r same
  apply Quotient.sound
  exact congrArg Subtype.val same

/-- Exact attained-image coverage is a PROOF of a quotient preimage, not a
function selecting an S presentation. No existence outside this image or
nonempty source subcarrier is asserted. -/
theorem formed_subquotient_covers_its_actual_image
    (source : OriginalObservedCore (R := R)) (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (site : SourceSite (programme (originalProtocol source)))
    (image : FormedSubResponseImage source original sub site) :
    ∃ cls : FormedSubResponseQuotient source original sub site,
      formedSubQuotientToImage source original sub site cls = image := by
  rcases image with ⟨profile,⟨state,same⟩⟩
  refine ⟨Quotient.mk (formedSubResponseKernel source original sub site) state,?_⟩
  exact Subtype.ext same

/-- Original whole-observer readings descend through the constructed source
subcarrier quotient. Each context/role/observer/raw boundary remains an
individual coordinate, not a union over different uses or observers. -/
def formedSubQuotientRead (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (site : SourceSite (programme (originalProtocol source)))
    (ctx : original.Context site) (role : LedgerRole)
    (observer : source.observers.Observer role)
    (boundary : source.observers.Boundary observer)
    (cls : FormedSubResponseQuotient source original sub site) : Prop :=
  AASC.SMOriginalProbeFactory.fullWitnessRead role observer
    (Quotient.mk (source.observers.boundaryEq observer) boundary)
    ((formedSubQuotientToImage source original sub site cls).val ctx)

theorem formed_subquotient_keeps_each_original_readout
    (source : OriginalObservedCore (R := R)) (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (site : SourceSite (programme (originalProtocol source)))
    (state : sub.span.E site) (ctx : original.Context site) (role : LedgerRole)
    (observer : source.observers.Observer role) (boundary : source.observers.Boundary observer) :
    formedSubQuotientRead source original sub site ctx role observer boundary
      (Quotient.mk (formedSubResponseKernel source original sub site) state) =
    AASC.SMOriginalProbeFactory.fullWitnessRead role observer
      (Quotient.mk (source.observers.boundaryEq observer) boundary)
      (AASC.SMOriginalProbeFactory.originalWitness source.observers
        ⟨site.val.1,site.val.2,original.context ctx,sub.span.includeE site state⟩) := rfl

/-- The native standing membership is the canonical source response image.
It need not contain exactly the same raw presentations as the source S image;
no raw-representative saturation or single-opcode classifier is required. -/
def canonicalFormedSubledger (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a) :
    OriginalSourceSubledger source a :=
  bindSubledgerToWholeOriginalSource source original (formedSubledger source sub)
    (fun site profile => ∃ state : sub.span.E site,
      originalSourceCarrierProfile source original site (sub.span.includeE site state) = profile)

theorem canonical_formed_members_agree_along_original_alpha
    (source : OriginalObservedCore (R := R)) (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a) :
    sourceSubledgerAlphaCorresponds source (canonicalFormedSubledger source original sub) :=
  whole_source_subledger_members_agree_along_alpha source original (formedSubledger source sub) _

theorem canonical_formed_image_contains_each_original_source_state
    (source : OriginalObservedCore (R := R)) (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (site : SourceSite (programme (originalProtocol source))) (state : sub.span.E site) :
    (canonicalFormedSubledger source original sub).sourceMember site
      (sub.span.includeE site state) := ⟨state,rfl⟩

/-- Actual attained W presentations enter the SAME source response image
through their original restricted alpha. No claim about arbitrary/unattained
V values or a total alpha section is added. -/
theorem canonical_formed_image_receives_original_restricted_alpha
    (source : OriginalObservedCore (R := R)) (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (includes : FormedSubAlphaIncludes source sub)
    (site : SourceSite (programme (originalProtocol source)))
    (e : sub.span.E site) (v : sub.span.V site) (alpha : sub.span.alpha site e v) :
    (canonicalFormedSubledger source original sub).algebraicMember site
      (sub.span.includeV site v) :=
  ⟨e,original_alpha_preserves_whole_carrier_profile source original a site _ _
    (includes site e v alpha)⟩

/-- General Sub-probe observations do not require output to lie in S.
Source011 FormedSubExecution is only the optional closed-output fibre.
This alias retains ALL actual original outcomes and persistence receipts. -/
abbrev FormedSubObservation (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    {role : LedgerRole} {observer : source.observers.Observer role}
    (use : FormedSubObserver source sub role observer) (input : sub.span.E sub.input)
    (domain : AASC.SMOriginalProbeFactory.RawDomain source.observers
      (programmeRecipe source (carrierProgramme source (subledgerProgramme source
        (formedSubledger source sub))) use) (sub.span.includeE sub.input input)) :=
  AASC.SMOriginalProbeFactory.Execution source.observers
    (formedSubRequest source sub use input domain)


/-- Original FULL ambient PSM3 Eq3-5 action square at the actual admitted
source arguments/licences and original supplied response target. This is an
earlier full-source specialization law; the narrow p.read actionWitness does
not derive it. It is neither a native Ksub flag nor full-SR3 comparison, and
requires no output alpha or arbitrary-V attainment. -/
structure OriginalWholeActionLaw (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source) (a : source.algebra.carriers.AlgebraIndex)
    (arguments : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a) : Prop where
  witness : ∀ (code : ActionCode (originalProtocol source) (originalAlgRef source) a arguments)
    (e : R.E
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input.val.1
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input.val.2)
    (v : source.algebra.carriers.V a
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input),
    source.algebra.carriers.alpha a
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input e v →
    ∀ available out,
      actionGraph R
        (AASC.SMOriginalPSM3ActionBinding.nativeCall (originalProtocol source)
          (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).inputContext
          (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).use) e out →
      originalSourceCarrierProfile source original
        (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).target out =
      originalAlgebraicCarrierProfile source original a
        (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).target
        ((originalOperator (originalProtocol source) (originalAlgRef source) a
          (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code)).action
          (countedLicence (originalProtocol source) (originalAlgRef source) a arguments code)
          v available)

/-- ACTUAL represented original W input. We retain both original source
states and their restricted alpha receipt; no arbitrary ambient V value is
promoted into the source image or given an alpha preimage. -/
structure FormedRepresentedInput (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (arguments : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a arguments) where
  original : sub.span.E
    (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input
  realized : sub.span.V
    (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input
  alpha : sub.span.alpha
    (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input original realized

/-- The canonical native algebraic result belongs to the SAME source response
image. This is DERIVED from original source inclusion, source native closure,
the original ambient partial domain, and the original FULL action square.
No separate algebraic-invariance conclusion or output-alpha lift is assumed. -/
theorem formed_original_action_result_in_canonical_image
    (source : OriginalObservedCore (R := R)) (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (includes : FormedSubAlphaIncludes source sub)
    (arguments : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (fullLaw : OriginalWholeActionLaw source original a arguments)
    (nativeClosure : sourceSubledgerNativeActionInvariant source
      (canonicalFormedSubledger source original sub) arguments)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a arguments)
    (input : FormedRepresentedInput source sub arguments code)
    (available : (originalOperator (originalProtocol source) (originalAlgRef source) a
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code)).domain
      (countedLicence (originalProtocol source) (originalAlgRef source) a arguments code)
      (sub.span.includeV
        (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input
        input.realized)) :
    (canonicalFormedSubledger source original sub).algebraicMember
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).target
      ((originalOperator (originalProtocol source) (originalAlgRef source) a
        (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code)).action
        (countedLicence (originalProtocol source) (originalAlgRef source) a arguments code)
        (sub.span.includeV
          (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input
          input.realized) available) := by
  let slot := actionSlot (originalProtocol source) (originalAlgRef source) a arguments code
  let licence := countedLicence (originalProtocol source) (originalAlgRef source) a arguments code
  have alpha := includes slot.input input.original input.realized input.alpha
  have domain := (originalAlgRef source).actionLaws.domain a slot.input slot.inputContext
    slot.target slot.use slot.outputContext licence
    (sub.span.includeE slot.input input.original) (sub.span.includeV slot.input input.realized) alpha
  rcases domain.mp available with ⟨out,receipt⟩
  have member := nativeClosure code (sub.span.includeE slot.input input.original) out
    (canonical_formed_image_contains_each_original_source_state source original sub slot.input input.original)
    receipt
  rcases member with ⟨state,same⟩
  exact ⟨state,same.trans (fullLaw.witness code _ _ alpha available out receipt)⟩

/-- A real deterministic partial operator on attained original inputs and
canonical response-image outputs. Its VALUE is the original operator's
computed value; only the image-membership proof is newly constructed.
Nonempty native existence is eliminated only into that Prop proof. -/
def formedCanonicalAction (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (sub : OriginalFormedSubcarrier source a)
    (includes : FormedSubAlphaIncludes source sub)
    (arguments : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (fullLaw : OriginalWholeActionLaw source original a arguments)
    (nativeClosure : sourceSubledgerNativeActionInvariant source
      (canonicalFormedSubledger source original sub) arguments)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a arguments)
    (input : FormedRepresentedInput source sub arguments code)
    (available : (originalOperator (originalProtocol source) (originalAlgRef source) a
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code)).domain
      (countedLicence (originalProtocol source) (originalAlgRef source) a arguments code)
      (sub.span.includeV
        (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input
        input.realized)) :
    subledgerAlgebraicCarrier source (canonicalFormedSubledger source original sub)
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).target :=
  ⟨(originalOperator (originalProtocol source) (originalAlgRef source) a
      (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code)).action
      (countedLicence (originalProtocol source) (originalAlgRef source) a arguments code)
      (sub.span.includeV
        (actionSlot (originalProtocol source) (originalAlgRef source) a arguments code).input
        input.realized) available,
    formed_original_action_result_in_canonical_image source original sub includes arguments
      fullLaw nativeClosure code input available⟩


/-- The intrinsic original AlgRef.Sub fibre is the inclusion span itself,
prior to optional dedicated Sub probes. This kernel therefore takes NO
invocation, opcode, licence or successful outcome. -/
def intrinsicSubResponseKernel (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (span : OriginalSubcarrierSpan source a)
    (site : SourceSite (programme (originalProtocol source))) : Setoid (span.E site) where
  r := fun left right =>
    originalSourceCarrierProfile source original site (span.includeE site left) =
      originalSourceCarrierProfile source original site (span.includeE site right)
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h g => h.trans g⟩

abbrev IntrinsicSubResponseQuotient (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (span : OriginalSubcarrierSpan source a)
    (site : SourceSite (programme (originalProtocol source))) :=
  Quotient (intrinsicSubResponseKernel source original span site)

def IntrinsicSubResponseImage (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (span : OriginalSubcarrierSpan source a)
    (site : SourceSite (programme (originalProtocol source))) :=
  { profile : OriginalWholeCarrierProfile source original site //
    ∃ state : span.E site,
      originalSourceCarrierProfile source original site (span.includeE site state) = profile }

def intrinsicSubQuotientToImage (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (span : OriginalSubcarrierSpan source a)
    (site : SourceSite (programme (originalProtocol source))) :
    IntrinsicSubResponseQuotient source original span site →
      IntrinsicSubResponseImage source original span site :=
  Quotient.lift
    (fun state => ⟨originalSourceCarrierProfile source original site
      (span.includeE site state),⟨state,rfl⟩⟩)
    (fun _ _ comparison => Subtype.ext comparison)

theorem intrinsic_subquotient_comparison_is_injective
    (source : OriginalObservedCore (R := R)) (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (span : OriginalSubcarrierSpan source a)
    (site : SourceSite (programme (originalProtocol source))) :
    ∀ left right : IntrinsicSubResponseQuotient source original span site,
      intrinsicSubQuotientToImage source original span site left =
        intrinsicSubQuotientToImage source original span site right → left = right := by
  intro left
  refine Quotient.inductionOn left ?_
  intro l right
  refine Quotient.inductionOn right ?_
  intro r same
  apply Quotient.sound
  exact congrArg Subtype.val same

theorem intrinsic_subquotient_covers_its_actual_image
    (source : OriginalObservedCore (R := R)) (original : OriginalCarrierWitnesses source)
    {a : source.algebra.carriers.AlgebraIndex} (span : OriginalSubcarrierSpan source a)
    (site : SourceSite (programme (originalProtocol source)))
    (image : IntrinsicSubResponseImage source original span site) :
    ∃ cls : IntrinsicSubResponseQuotient source original span site,
      intrinsicSubQuotientToImage source original span site cls = image := by
  rcases image with ⟨profile,⟨state,same⟩⟩
  refine ⟨Quotient.mk (intrinsicSubResponseKernel source original span site) state,?_⟩
  exact Subtype.ext same

/-- A dedicated source invocation, IF supplied, is separate from the
intrinsic W. No source W is discarded because this optional fibre is empty. -/
structure OriginalSubcarrierInvocation (source : OriginalObservedCore (R := R))
    (a : source.algebra.carriers.AlgebraIndex) where
  input : SourceSite (programme (originalProtocol source))
  target : SourceSite (programme (originalProtocol source))
  inputContext : ClassifiedContext k input.val.1 input.val.2
  outputContext : ClassifiedContext k target.val.1 target.val.2
  operand : (originalAlgRef source).operands.Sub
    input.val.1 input.val.2 inputContext target.val.1 target.val.2
  licence : (ownedOperation (originalProtocol source) (originalAlgRef source) a
    (input := input) (target := target) (ctx := inputContext)
    (.component (.subcarrier operand)) outputContext).License
  order : AASC.SMOriginalProbeFactory.ReadoutOrder
    (originalOwnedEffect source (input := input) (target := target)
      (ctx := inputContext) (.component (.subcarrier operand)))
  value : R.E input.val.1 input.val.2

def attachOriginalSubInvocation (source : OriginalObservedCore (R := R))
    {a : source.algebra.carriers.AlgebraIndex} (span : OriginalSubcarrierSpan source a)
    (invocation : OriginalSubcarrierInvocation source a) : OriginalFormedSubcarrier source a where
  span := span
  input := invocation.input
  target := invocation.target
  inputContext := invocation.inputContext
  outputContext := invocation.outputContext
  operand := invocation.operand
  licence := invocation.licence
  order := invocation.order
  value := invocation.value

/-- Raw original incoming intrinsic inventory. Its Index is the source
AlgRef.Sub family fixed BEFORE filtering. ProbeUse is the original optional
use family, not the source-feature index and not a new admission classifier.
Source qualification and physical completeness do not follow from this type. -/
structure OriginalIntrinsicSubInventory (source : OriginalObservedCore (R := R)) where
  Index : Type
  algebra : Index → source.algebra.carriers.AlgebraIndex
  span : (index : Index) → OriginalSubcarrierSpan source (algebra index)
  ProbeUse : Index → Type
  invocation : (index : Index) → ProbeUse index →
    OriginalSubcarrierInvocation source (algebra index)

/-- Every INTRINSIC source index receives a quotient, including those with
no special Sub probe. Whole Ksub/Feature/Kprod must use Index, not SigmaProbeUse. -/
def intrinsicInventorySubQuotient (source : OriginalObservedCore (R := R))
    (original : OriginalCarrierWitnesses source)
    (inventory : OriginalIntrinsicSubInventory source) (index : inventory.Index)
    (site : SourceSite (programme (originalProtocol source))) :=
  IntrinsicSubResponseQuotient source original (inventory.span index) site

/-- Actual native invoked coordinates are derived only when an original
use is supplied, from the SAME intrinsic span. No span agreement premise or
arbitrary legacy point is received. -/
def intrinsicInventoryInvokedFibre (source : OriginalObservedCore (R := R))
    (inventory : OriginalIntrinsicSubInventory source) (index : inventory.Index)
    (use : inventory.ProbeUse index) : OriginalFormedSubcarrier source (inventory.algebra index) :=
  attachOriginalSubInvocation source (inventory.span index) (inventory.invocation index use)

theorem intrinsic_inventory_invocation_has_literal_original_span
    (source : OriginalObservedCore (R := R)) (inventory : OriginalIntrinsicSubInventory source)
    (index : inventory.Index) (use : inventory.ProbeUse index) :
    (intrinsicInventoryInvokedFibre source inventory index use).span = inventory.span index := rfl

/-- Forgetting the optional invocation does not change the actual response
quotient. This is a literal equality of the constructed types, not a claim
that all raw source/standing representatives or original whole targets agree. -/
theorem invoked_subquotient_is_intrinsic_source_quotient
    (source : OriginalObservedCore (R := R)) (original : OriginalCarrierWitnesses source)
    (inventory : OriginalIntrinsicSubInventory source) (index : inventory.Index)
    (use : inventory.ProbeUse index)
    (site : SourceSite (programme (originalProtocol source))) :
    FormedSubResponseQuotient source original
      (intrinsicInventoryInvokedFibre source inventory index use) site =
      intrinsicInventorySubQuotient source original inventory index site := rfl


/-- ORIGINAL partial endpoint role-extraction fibres at one ACTUAL source
step. They are source physical/interface data, not total functions selecting
presentations, seven native flags, or a completed role-preservation theorem.
The actual frames/step retain all classified context, state and history. -/
structure OriginalEndpointRoleGraphs (source : OriginalObservedCore (R := R))
    {x z : SourceFrame R} (step : SourceStep x z) (values : A1RoleValues) where
  sourceField : values.fieldCarrier → Type
  targetField : values.fieldCarrier → Type
  sourceParticle : values.particle → Type
  targetParticle : values.particle → Type

structure OriginalEndpointRoleReadback (source : OriginalObservedCore (R := R))
    {x z : SourceFrame R} {step : SourceStep x z} {values : A1RoleValues}
    (graphs : OriginalEndpointRoleGraphs source step values)
    (left right : A1Reading values) where
  sourceField : graphs.sourceField left.fieldCarrier
  targetField : graphs.targetField right.fieldCarrier
  sourceParticle : graphs.sourceParticle left.particle
  targetParticle : graphs.targetParticle right.particle

/-- Constructed native comparisons retain the actual partial extraction
values/receipts in the ORIGINAL common role codomains. They assert neither
raw field equality across domains nor equality of representation responses. -/
structure NativeStepRoleReceipts (source : OriginalObservedCore (R := R))
    {x z : SourceFrame R} (step : SourceStep x z) (values : A1RoleValues)
    (graphs : OriginalEndpointRoleGraphs source step values) where
  field : Σ left : values.fieldCarrier, Σ right : values.fieldCarrier,
    graphs.sourceField left × graphs.targetField right × PLift (values.fieldEq.r left right)
  particle : Σ left : values.particle, Σ right : values.particle,
    graphs.sourceParticle left × graphs.targetParticle right × PLift (values.particleEq.r left right)
  persistence : source.observers.persistence x z step

def receiveOriginalRoleComparison (source : OriginalObservedCore (R := R))
    {x z : SourceFrame R} (step : SourceStep x z) (values : A1RoleValues)
    (graphs : OriginalEndpointRoleGraphs source step values)
    (left right : A1Reading values)
    (incidence : OriginalEndpointRoleReadback source graphs left right)
    (originalComparison : A1Preserves values left right)
    (persistence : source.observers.persistence x z step) :
    NativeStepRoleReceipts source step values graphs where
  field := ⟨left.fieldCarrier,right.fieldCarrier,incidence.sourceField,
    incidence.targetField,⟨originalComparison.1⟩⟩
  particle := ⟨left.particle,right.particle,incidence.sourceParticle,
    incidence.targetParticle,⟨originalComparison.2.1⟩⟩
  persistence := persistence

def originalTransitionSourceStep {x z : SourceFrame R}
    (left : y.a1.Presentation x.region) (right : y.a1.Presentation z.region)
    (arrow : A1SourceArrow y.a1 x.region z.region left right)
    (action : R.ActG x.particle z.particle x.context left right arrow x.response z.response) :
    SourceStep x z := ⟨.transition left right arrow,action⟩

/-- Transition field/particle comparisons come from the ACTUAL source arrow's
kernel-governed preservation, with actual endpoint readback and persistence.
No new native preservation premise is introduced. -/
def receiveOriginalTransitionRoles (source : OriginalObservedCore (R := R))
    {x z : SourceFrame R}
    (left : y.a1.Presentation x.region) (right : y.a1.Presentation z.region)
    (arrow : A1SourceArrow y.a1 x.region z.region left right)
    (action : R.ActG x.particle z.particle x.context left right arrow x.response z.response)
    (graphs : OriginalEndpointRoleGraphs source
      (originalTransitionSourceStep left right arrow action) (y.a1.values arrow.interface))
    (incidence : OriginalEndpointRoleReadback source graphs
      (y.a1.sourceReading arrow.interface left) (y.a1.targetReading arrow.interface right))
    (persistence : source.observers.persistence x z
      (originalTransitionSourceStep left right arrow action)) :
    NativeStepRoleReceipts source (originalTransitionSourceStep left right arrow action)
      (y.a1.values arrow.interface) graphs :=
  receiveOriginalRoleComparison source _ _ graphs _ _ incidence arrow.preserves persistence

def originalTransportSourceStep (x : SourceFrame R)
    (call : TransportCall y x.region) (particle : k.ParticleClass call.target)
    (result : ClassifiedResult R call.target particle)
    (action : R.ActTransport x.particle x.context call particle x.response result.response) :
    SourceStep x ⟨call.target,particle,result.context,result.response⟩ :=
  ⟨.transport call particle,action⟩

/-- Transport receives the ONE original bounded role-comparison output at
its OWN interface and actual endpoints. The supported TransportCall alone
does not derive this upstream law, and no A1 arrow is manufactured. -/
def receiveOriginalTransportRoles (source : OriginalObservedCore (R := R))
    (x : SourceFrame R) (call : TransportCall y x.region)
    (particle : k.ParticleClass call.target) (result : ClassifiedResult R call.target particle)
    (action : R.ActTransport x.particle x.context call particle x.response result.response)
    (graphs : OriginalEndpointRoleGraphs source
      (originalTransportSourceStep x call particle result action) (y.a1.values call.interface))
    (left right : A1Reading (y.a1.values call.interface))
    (incidence : OriginalEndpointRoleReadback source graphs left right)
    (originalBoundedComparison : A1Preserves (y.a1.values call.interface) left right)
    (persistence : source.observers.persistence x
      ⟨call.target,particle,result.context,result.response⟩
      (originalTransportSourceStep x call particle result action)) :
    NativeStepRoleReceipts source (originalTransportSourceStep x call particle result action)
      (y.a1.values call.interface) graphs :=
  receiveOriginalRoleComparison source _ _ graphs left right incidence originalBoundedComparison persistence

/-- Source endpoint ledgers at an ACTUAL step, with original per-use physical
field/particle incidence. These are received original extraction data, never
a global ledger/presentation selector for arbitrary classified contexts. -/
structure OriginalStepEndpointLedgers {x z : SourceFrame R} (step : SourceStep x z) where
  left : SourceLedger y.roles x.region
  right : SourceLedger y.roles z.region
  leftCarrier : left.fieldCarrier = x.context.carrier
  rightCarrier : right.fieldCarrier = z.context.carrier
  leftParticle : left.particle = x.context.particle
  rightParticle : right.particle = z.context.particle

def originalEndpointRoleProfile (U : y.roles.Domain) (role : LedgerRole)
    (ledger : SourceLedger y.roles U) :=
  fun query : y.boundaryFamily.Query U role =>
    Quotient.mk (y.boundaryFamily.answerEq U role query)
      (y.boundaryFamily.read U ledger role query)

def originalLoopSourceStep (x : SourceFrame R) (residue : A3StandingResidue y x.region)
    (result : ClassifiedResult R x.region x.particle)
    (action : R.ActOmega x.particle x.context residue x.response result.response) :
    SourceStep x ⟨x.region,x.particle,result.context,result.response⟩ := ⟨.loop residue,action⟩

/-- Loop role receipt compares only the actual original field/particle
boundary quotients. A nontrivial loop/representation response is preserved;
there is no A1 arrow, raw-field equality, or Omega=0 condition. -/
structure NativeLoopRoleReceipts (source : OriginalObservedCore (R := R))
    (x : SourceFrame R) (residue : A3StandingResidue y x.region)
    (result : ClassifiedResult R x.region x.particle)
    (action : R.ActOmega x.particle x.context residue x.response result.response)
    (ledgers : OriginalStepEndpointLedgers (originalLoopSourceStep x residue result action)) where
  field : originalEndpointRoleProfile x.region .fieldCarrier ledgers.left =
    originalEndpointRoleProfile x.region .fieldCarrier ledgers.right
  particle : originalEndpointRoleProfile x.region .particle ledgers.left =
    originalEndpointRoleProfile x.region .particle ledgers.right
  persistence : source.observers.persistence x
    ⟨x.region,x.particle,result.context,result.response⟩ (originalLoopSourceStep x residue result action)

/-- Apply the ORIGINAL A3/PSM3 loop role-comparison output, at this SAME
residue/step and its actual endpoint extraction. Source comparison is an
upstream conditional law; it is not inferred from endpoint typing alone. -/
def receiveOriginalLoopRoles (source : OriginalObservedCore (R := R))
    (x : SourceFrame R) (residue : A3StandingResidue y x.region)
    (result : ClassifiedResult R x.region x.particle)
    (action : R.ActOmega x.particle x.context residue x.response result.response)
    (ledgers : OriginalStepEndpointLedgers (originalLoopSourceStep x residue result action))
    (originalFieldComparison : ∀ query : y.boundaryFamily.Query x.region .fieldCarrier,
      (y.boundaryFamily.answerEq x.region .fieldCarrier query).r
        (y.boundaryFamily.read x.region ledgers.left .fieldCarrier query)
        (y.boundaryFamily.read x.region ledgers.right .fieldCarrier query))
    (originalParticleComparison : ∀ query : y.boundaryFamily.Query x.region .particle,
      (y.boundaryFamily.answerEq x.region .particle query).r
        (y.boundaryFamily.read x.region ledgers.left .particle query)
        (y.boundaryFamily.read x.region ledgers.right .particle query))
    (persistence : source.observers.persistence x
      ⟨x.region,x.particle,result.context,result.response⟩ (originalLoopSourceStep x residue result action)) :
    NativeLoopRoleReceipts source x residue result action ledgers where
  field := by
    funext query
    exact Quotient.sound (originalFieldComparison query)
  particle := by
    funext query
    exact Quotient.sound (originalParticleComparison query)
  persistence := persistence

end AASC.SMOriginalFullSR3Source
