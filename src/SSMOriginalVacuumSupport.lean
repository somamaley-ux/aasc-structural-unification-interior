import SSMOriginalRatioSharedGuards

/-! Original A6 finite-frame vacuum support, before a new source qualification.
The full old thirteen-role probe family is retained. The added source branch
is exactly the original583 operation-frame family, with its actual test,
assembly, boundary query, answer and encoder; it is not a new physical probe
family. Its vacuum-supported boundary operation and original GVac context are
received at the original A6 boundary. Native/Q support is DERIVED below.
No qualification of an old opaque preparation is transferred. -/
namespace AASC.SMVacuumSupport
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMAbelianAction
  AASC.SMAuthoritativeRatio AASC.SMLatticeComparison AASC.SMResidualRatio
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {anchor : OriginalPreparation y} {R : ResponseGraphs anchor.particles}
  (p : Programme R anchor.formation) (s : OriginalStateFormation (d0 := anchor) R)
  (encoding : OriginalEncoding p s)

/-- Exact admitted source frame, with original source/query incidence. All
original p.AD queries are retained, including their whole answer/status type.
The finite test is computed by encoding, not selected after a successful read. -/
structure FrameRequest (t : OriginalFiniteTest y) (supportRole : VacuumRole) where
  index : ParticleIndex anchor.particles anchor.formation
  original : NativeE R index
  role : LedgerRole
  query : p.AD role
  sameTest : (encoding.frame index original role query).test = t
  chargeSupport : supportRole = .charge

/-- Original vacuum-supported boundary operation on the SAME operation frames.
There is no native/Q readback, support theorem or finished Kvac field here. -/
abbrev BoundaryOperation :=
  VacuumFamily y anchor.baselineTypes →
    (i : ParticleIndex anchor.particles anchor.formation) → (e : NativeE R i) →
    (r : LedgerRole) → (a : p.AD r) →
    y.boundaryFamily.RawAnswer y.target r (encoding.frame i e r a).beta

variable (operation : BoundaryOperation p s encoding)

/-- A6's complete original envelope with its source charge component made
explicit. This must denote the original same probe envelope, not new tests.
Compatibility is received for this SOURCE-DEFINED schema before preparation/q.
The original thirteen-role component, physical-vacuum arrows and null status
are retained without weakening or a successful-only domain filter. -/
def sourceSchema : VacuumSchema y anchor.baselineTypes where
  Query := fun t r => PSum (anchor.vacuumSchema.Query t r) (FrameRequest p s encoding t r)
  Answer := fun t r a => match a with
    | .inl q => anchor.vacuumSchema.Answer t r q
    | .inr f => y.boundaryFamily.RawAnswer y.target f.role
        (encoding.frame f.index f.original f.role f.query).beta
  answerEq := fun t r a => match a with
    | .inl q => anchor.vacuumSchema.answerEq t r q
    | .inr f => y.boundaryFamily.answerEq y.target f.role
        (encoding.frame f.index f.original f.role f.query).beta
  sourceRead := fun t r a => match a with
    | .inl q => anchor.vacuumSchema.sourceRead t r q
    | .inr f => frameObservation p s (encoding.frame f.index f.original f.role f.query)
  vacuumRead := fun profile t r a => match a with
    | .inl q => anchor.vacuumSchema.vacuumRead profile t r q
    | .inr f => operation profile f.index f.original f.role f.query
  VacuumRedescription := anchor.vacuumSchema.VacuumRedescription
  NonNull := anchor.vacuumSchema.NonNull
  LocalizedParticle := anchor.vacuumSchema.LocalizedParticle

def frameRequest (i : ParticleIndex anchor.particles anchor.formation)
    (e : NativeE R i) (r : LedgerRole) (a : p.AD r) :
    FrameRequest p s encoding (encoding.frame i e r a).test .charge :=
  ⟨i,e,r,a,rfl,rfl⟩

theorem source_branch_is_actual_assembled_boundary_read
    (i : ParticleIndex anchor.particles anchor.formation) (e : NativeE R i)
    (r : LedgerRole) (a : p.AD r) :
    (sourceSchema p s encoding operation).sourceRead (encoding.frame i e r a).test .charge
      (.inr (frameRequest p s encoding i e r a)) =
      y.boundaryFamily.read y.target
        (anchor.assemble (encoding.frame i e r a).test
          (frameAssembly p s (encoding.frame i e r a))) r (encoding.frame i e r a).beta := rfl

/-- Forget the explicit source branch only; keep the original full context.
No inference from old compatibility to the added source queries is made. -/
def originalContext (v : VacuumContext (sourceSchema p s encoding operation)) :
    VacuumContext anchor.vacuumSchema where
  profile := v.profile
  nonNull := v.nonNull
  noLocalizedParticle := v.noLocalizedParticle
  compatible := fun t r q => v.compatible t r (.inl q)

theorem original_probe_family_and_non_null_context_are_retained
    (v : VacuumContext (sourceSchema p s encoding operation)) :
    (originalContext p s encoding operation v).profile = v.profile ∧
    (∀ t r q, (anchor.vacuumSchema.answerEq t r q).r
      (anchor.vacuumSchema.vacuumRead (originalContext p s encoding operation v).profile t r q)
      (anchor.vacuumSchema.sourceRead t r q)) := ⟨rfl,(originalContext p s encoding operation v).compatible⟩

variable (v : VacuumContext (sourceSchema p s encoding operation))

/-- Receive original raw A6 reduction/refinement data on THIS source-bound
context. No normal form, native point, survivor or guard conclusion is input.
The exact original graph occurrence/branch and all Type-valued witnesses stay.
There is no automatic requalification of anchor or transfer of an old q. -/
def preparation
    (reduction : ReductionData y anchor.baselineTypes (sourceSchema p s encoding operation) v anchor.assemble)
    (schema : ResidualSchema reduction) (admitted : AdmissibleReduction reduction schema)
    (refinement : OriginalRefinementData reduction schema)
    (actual : ReductionAt reduction anchor.formation)
    (retained : refinement.Retained (presentResidual reduction actual.occurrence)) : OriginalPreparation y where
  formation := anchor.formation
  particles := anchor.particles
  responses := anchor.responses
  baselineTypes := anchor.baselineTypes
  vacuumSchema := sourceSchema p s encoding operation
  vacuum := v
  assemble := anchor.assemble
  reduction := reduction
  schema := schema
  admitted := admitted
  refinement := refinement
  actual := actual
  retained := retained

theorem every_original_presentation_supports_actual_encoded_frame
    (presentation : VacuumPresentation v)
    (i : ParticleIndex anchor.particles anchor.formation) (e : NativeE R i)
    (r : LedgerRole) (a : p.AD r) :
    (p.answerEq r a).r
      ((encoding.frame i e r a).encode (operation presentation.context.profile i e r a))
      (observe p s (encoding.frame i e r a)) :=
  (encoding.frame i e r a).respects _ _
    (presentation.context.compatible (encoding.frame i e r a).test .charge
      (.inr (frameRequest p s encoding i e r a)))

def supportedReply (presentation : VacuumPresentation v)
    (i : ParticleIndex anchor.particles anchor.formation) (e : NativeE R i)
    (r : LedgerRole) (a : p.AD r) : Quotient (p.answerEq r a) :=
  Quotient.mk _ ((encoding.frame i e r a).encode (operation presentation.context.profile i e r a))

theorem all_original_presentations_have_same_encoded_reply
    (left right : VacuumPresentation v)
    (i : ParticleIndex anchor.particles anchor.formation) (e : NativeE R i)
    (r : LedgerRole) (a : p.AD r) :
    supportedReply p s encoding operation v left i e r a =
      supportedReply p s encoding operation v right i e r a :=
  Quotient.sound ((p.answerEq r a).trans
    (every_original_presentation_supports_actual_encoded_frame p s encoding operation v left i e r a)
    ((p.answerEq r a).symm
      (every_original_presentation_supports_actual_encoded_frame p s encoding operation v right i e r a)))

section ActualSource
variable
  {reduction : ReductionData y anchor.baselineTypes (sourceSchema p s encoding operation) v anchor.assemble}
  {schema : ResidualSchema reduction} {admitted : AdmissibleReduction reduction schema}
  {refinement : OriginalRefinementData reduction schema}
  {actual : ReductionAt reduction anchor.formation}
  {retained : refinement.Retained (presentResidual reduction actual.occurrence)}

abbrev boundPreparation := preparation p s encoding operation v reduction schema admitted refinement actual retained
/-- OriginalStateFormation and FrameCode are nominally indexed by their
whole preparation. Reconstruct their fields at the new source-bound context;
do not cast/assume equality of the old and new preparations. -/
def boundStateFormation : OriginalStateFormation (d0 := boundPreparation p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained)) R where
  Supports := s.Supports
  assemble := s.assemble

def boundFrame (i : ParticleIndex anchor.particles anchor.formation)
    (e : NativeE R i) (r : LedgerRole) (a : p.AD r) :
    FrameCode (d0 := boundPreparation p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained)) p (boundStateFormation p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained)) i e r a where
  test := (encoding.frame i e r a).test
  support := (encoding.frame i e r a).support
  beta := (encoding.frame i e r a).beta
  encode := (encoding.frame i e r a).encode
  respects := (encoding.frame i e r a).respects

def boundEncoding : OriginalEncoding (d0 := boundPreparation p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained)) p (boundStateFormation p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained)) where
  frame := boundFrame p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained)
  boundaryFidelity := encoding.boundaryFidelity
  statusFidelity := encoding.statusFidelity

theorem source_bound_frame_preserves_entire_original_observation
    (i : ParticleIndex anchor.particles anchor.formation) (e : NativeE R i)
    (r : LedgerRole) (a : p.AD r) :
    observe (d0 := boundPreparation p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained)) p (boundStateFormation p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained)) (boundFrame p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained) i e r a) =
      observe p s (encoding.frame i e r a) := rfl

abbrev prepared := AASC.SMLatticeComparison.prepared (d0 := boundPreparation p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained)) p (boundStateFormation p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained)) (boundEncoding p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained))


variable {ratioP : OriginalProgramme (prepared p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained))} {Z : Type}
  {S : OriginalRedChSignature (prepared p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained)) ratioP}
  {other : OtherResidualCarriers (prepared p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained)) Z}
  {V : OriginalFullV (prepared p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained)) Z (sourceCarriers S other)}
  {inputs : OriginalModuleInputs (source (prepared p s encoding operation v (reduction := reduction) (schema := schema) (admitted := admitted) (refinement := refinement) (actual := actual) (retained := retained)))}
  {coreInputs : OriginalCoreInputs (modules V inputs)}
  {native : OriginalNativeProgramme V inputs coreInputs}
  {g : OriginalQualifications (modules V inputs)}
  {rest : OriginalChargeRest (modules V inputs).chargeSite}
  (q : OriginalSourceQualification g rest (AASC.SMResidualRatio.programme native))

/-- The full original raw source family, before selecting retained uses.
Actual ratio outputs are covered without requiring new output-retention. -/
theorem every_original_source_reply_is_vacuum_supported
    (presentation : VacuumPresentation v)
    (i : ParticleIndex anchor.particles anchor.formation) (e : NativeE R i)
    (r : LedgerRole) (a : p.AD r) :
    Quotient.mk (p.answerEq r a) (originalRead p (constructedOutput p s encoding) i e r a) =
      supportedReply p s encoding operation v presentation i e r a :=
  Quotient.sound ((p.answerEq r a).symm
    (every_original_presentation_supports_actual_encoded_frame p s encoding operation v presentation i e r a))

theorem every_current_raw_charge_reply_is_vacuum_supported
    (presentation : VacuumPresentation v)
    (i : ParticleIndex anchor.particles anchor.formation) (e : NativeE R i)
    (r : LedgerRole) (a : p.AD r) :
    (receivePoint q).parent.val.C.val.Q.read
      ((receivePoint q).parent.val.C.val.Q.Q (sourceCharge p (constructedOutput p s encoding) ⟨i,e⟩)) r a =
      supportedReply p s encoding operation v presentation i e r a :=
  (coordinate_reply_is_original_whole_answer p (constructedOutput p s encoding)
    (receivePoint q).parent.val.C.val.Q ⟨i,e⟩ r a).trans
    (every_original_source_reply_is_vacuum_supported p s encoding operation v presentation i e r a)

/-- Each GIVEN original PSM3 realization, not an existence/retention oracle.
The native read and vacuum response are derived from the SAME source frame. -/
theorem every_given_native_realization_reply_is_vacuum_supported
    (presentation : VacuumPresentation v)
    {i : ParticleIndex anchor.particles anchor.formation} {e : NativeE R i}
    {z : inputs.V (receivePoint q).parent.val.A.val i}
    (alpha : inputs.alpha (receivePoint q).parent.val.A.val i e z)
    (r : LedgerRole) (a : p.AD r) :
    Quotient.mk (p.answerEq r a) (inputs.algebraRead (receivePoint q).parent.val.A.val i z r a) =
      supportedReply p s encoding operation v presentation i e r a :=
  (Quotient.sound (inputs.alphaPreserves (receivePoint q).parent.val.A.val i e z alpha r a)).symm.trans
    (every_original_source_reply_is_vacuum_supported p s encoding operation v presentation i e r a)

theorem every_actual_joint_application_output_is_vacuum_supported
    (presentation : VacuumPresentation v) {k : (AASC.SMResidualRatio.programme native).Probe}
    (application : SourceApplication (AASC.SMResidualRatio.programme native) k)
    (r : LedgerRole) (a : p.AD r) :
    Quotient.mk (p.answerEq r a)
      (AASC.SMRelativePresentation.nativeReply (receiveApplication q application) r a) =
      supportedReply p s encoding operation v presentation
        ((AASC.SMResidualRatio.programme native).outputIndex k) (sourceOutput application) r a := by
  exact every_given_native_realization_reply_is_vacuum_supported p s encoding operation v q
    presentation application.original.outputRealization r a

def currentSupportedReply (presentation : VacuumPresentation v)
    (use : RepresentationUse (receivePoint q)) (r : LedgerRole) (a : p.AD r) :=
  supportedReply p s encoding operation v presentation use.response.index use.response.original r a

theorem actual_current_coordinate_reply_is_vacuum_supported
    (presentation : VacuumPresentation v) (use : RepresentationUse (receivePoint q))
    (r : LedgerRole) (a : p.AD r) :
    (receivePoint q).parent.val.C.val.Q.read
      ((receivePoint q).parent.val.C.val.Q.Q (responseChargeClass (receivePoint q) use.response)) r a =
      currentSupportedReply p s encoding operation v q presentation use r a :=
  every_current_raw_charge_reply_is_vacuum_supported p s encoding operation v q
    presentation use.response.index use.response.original r a

theorem actual_and_reference_vacuum_readers_preserve_every_current_source_query
    (use : RepresentationUse (receivePoint q)) (r : LedgerRole) (a : p.AD r) :
    currentSupportedReply p s encoding operation v q actual.vacuum use r a =
      currentSupportedReply p s encoding operation v q (referenceVacuumPresentation v) use r a :=
  all_original_presentations_have_same_encoded_reply p s encoding operation v
    actual.vacuum (referenceVacuumPresentation v) use.response.index use.response.original r a

theorem original_vacuum_presentations_cannot_create_or_erase_current_distinction
    (left right : VacuumPresentation v)
    (first second : RepresentationUse (receivePoint q)) (r : LedgerRole) (a : p.AD r) :
    currentSupportedReply p s encoding operation v q left first r a =
      currentSupportedReply p s encoding operation v q left second r a ↔
    currentSupportedReply p s encoding operation v q right first r a =
      currentSupportedReply p s encoding operation v q right second r a := by
  rw [← actual_current_coordinate_reply_is_vacuum_supported p s encoding operation v q left first r a,
    ← actual_current_coordinate_reply_is_vacuum_supported p s encoding operation v q left second r a,
    ← actual_current_coordinate_reply_is_vacuum_supported p s encoding operation v q right first r a,
    ← actual_current_coordinate_reply_is_vacuum_supported p s encoding operation v q right second r a]

/-- Conditional original support/no-representative-choice consumer for the
whole current source-charge query envelope. No scalar vacuum value, chosen
physical vacuum or finished Kvac/coordinate support equation is an input.
This does not establish the general Mraw/SR4/root quotient or old opaque flags. -/
def SameSourceVacuumGuard : Prop :=
  (∀ U, Nonempty ((sourceSchema p s encoding operation).NonNull U (v.profile U))) ∧
  (∀ U, ¬ (sourceSchema p s encoding operation).LocalizedParticle U (v.profile U)) ∧
  (∀ (presentation : VacuumPresentation v) i e r a,
    (receivePoint q).parent.val.C.val.Q.read
      ((receivePoint q).parent.val.C.val.Q.Q (sourceCharge p (constructedOutput p s encoding) ⟨i,e⟩)) r a =
      supportedReply p s encoding operation v presentation i e r a) ∧
  (∀ (presentation : VacuumPresentation v) i e
    (z : inputs.V (receivePoint q).parent.val.A.val i)
    (_alpha : inputs.alpha (receivePoint q).parent.val.A.val i e z) r a,
    Quotient.mk (p.answerEq r a) (inputs.algebraRead (receivePoint q).parent.val.A.val i z r a) =
      supportedReply p s encoding operation v presentation i e r a) ∧
  (∀ (presentation : VacuumPresentation v) k
    (application : SourceApplication (AASC.SMResidualRatio.programme native) k) r a,
    Quotient.mk (p.answerEq r a)
      (AASC.SMRelativePresentation.nativeReply (receiveApplication q application) r a) =
      supportedReply p s encoding operation v presentation
        ((AASC.SMResidualRatio.programme native).outputIndex k) (sourceOutput application) r a) ∧
  (∀ (left right : VacuumPresentation v) (first second : RepresentationUse (receivePoint q)) r a,
    currentSupportedReply p s encoding operation v q left first r a =
      currentSupportedReply p s encoding operation v q left second r a ↔
    currentSupportedReply p s encoding operation v q right first r a =
      currentSupportedReply p s encoding operation v q right second r a)

theorem original_source_bound_vacuum_support_and_no_choice_guard :
    SameSourceVacuumGuard p s encoding operation v q :=
  ⟨fun U => ⟨v.nonNull U⟩,v.noLocalizedParticle,
    every_current_raw_charge_reply_is_vacuum_supported p s encoding operation v q,
    fun presentation _i _e _z alpha =>
      every_given_native_realization_reply_is_vacuum_supported p s encoding operation v q presentation alpha,
    every_actual_joint_application_output_is_vacuum_supported p s encoding operation v q,
    original_vacuum_presentations_cannot_create_or_erase_current_distinction p s encoding operation v q⟩

def readout (presentation : VacuumPresentation v)
    (use : RepresentationUse (receivePoint q)) (r : LedgerRole) (a : p.AD r) :=
  (use,(receivePoint q).parent.val.V,actual,actual.vacuum,v,presentation,
    encoding.frame use.response.index use.response.original r a,
    currentSupportedReply p s encoding operation v q presentation use r a)

theorem readout_retains_same_full_source_actual_reduction_and_support_frame
    (presentation : VacuumPresentation v) (use : RepresentationUse (receivePoint q))
    (r : LedgerRole) (a : p.AD r) :
    (readout p s encoding operation v q presentation use r a).1 = use ∧
    (readout p s encoding operation v q presentation use r a).2.1 = V ∧
    (readout p s encoding operation v q presentation use r a).2.2.1 = actual ∧
    (readout p s encoding operation v q presentation use r a).2.2.2.1 = actual.vacuum := ⟨rfl,rfl,rfl,rfl⟩

end ActualSource
end AASC.SMVacuumSupport
