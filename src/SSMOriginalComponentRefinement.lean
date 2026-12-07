import SSMOriginalPSM3ActionBinding

/-! Original PSM3 Def4.2/7.1/10.1 source-component image.
The source-owned operands, original test binding, partial algebraic operations
and original per-operation witness laws are conditional upstream data. They
contain neither five finished field profiles nor a desired RSM comparison.
Operands and their physical target/context are indexed BEFORE the result.
The native representation, attained fibres and complete reply comparisons are
constructed from actual domain/action/extraction/alpha receipts. A raw Sub/Pchi
output is NOT assigned an alpha lift merely because its witnesses agree.
This keeps the original full AD unchanged, and claims its matching attained
image only: not all-use coverage, nonempty fibres, five-port RSM/OY or N2.
-/
namespace AASC.SMOriginalComponentRefinement
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage AASC.SMNativeA6Incidence
  AASC.SMWholeSourceReader AASC.SMContextAlgebraicReader
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}

/-- Original retained operands. Their source interpretation/authority is an
original hypothesis, not conferred by the names of these three fields. The
underlying tests precede any conventional field/chirality/component label. -/
structure OriginalOperands (R : ResponseGraphs k) where
  Sub : (U : y.roles.Domain) → (pi : k.ParticleClass U) →
    ClassifiedContext k U pi → (V : y.roles.Domain) → k.ParticleClass V → Type
  Chiral : (U : y.roles.Domain) → (pi : k.ParticleClass U) →
    ClassifiedContext k U pi → (V : y.roles.Domain) → k.ParticleClass V → Type
  Probe : (U : y.roles.Domain) → (pi : k.ParticleClass U) →
    ClassifiedContext k U pi → (V : y.roles.Domain) → k.ParticleClass V → Type
  subTest : ∀ U pi ctx V pj, Sub U pi ctx V pj → R.OriginalTest U pi ctx V pj
  chiralTest : ∀ U pi ctx V pj, Chiral U pi ctx V pj → R.OriginalTest U pi ctx V pj
  probeTest : ∀ U pi ctx V pj, Probe U pi ctx V pj → R.OriginalTest U pi ctx V pj

inductive ComponentUse (o : OriginalOperands R)
    (U : y.roles.Domain) (pi : k.ParticleClass U) (ctx : ClassifiedContext k U pi)
    (V : y.roles.Domain) (pj : k.ParticleClass V) where
  | subcarrier : o.Sub U pi ctx V pj → ComponentUse o U pi ctx V pj
  | chiral : o.Chiral U pi ctx V pj → ComponentUse o U pi ctx V pj
  | probe : o.Probe U pi ctx V pj → ComponentUse o U pi ctx V pj

def nativeCall (o : OriginalOperands R) {U V : y.roles.Domain}
    {pi : k.ParticleClass U} {pj : k.ParticleClass V} {ctx : ClassifiedContext k U pi}
    (use : ComponentUse o U pi ctx V pj) : Call R.OriginalTest U pi ctx V pj :=
  match use with
  | .subcarrier operand => .sourceTest (o.subTest U pi ctx V pj operand)
  | .chiral operand => .sourceTest (o.chiralTest U pi ctx V pj operand)
  | .probe operand => .sourceTest (o.probeTest U pi ctx V pj operand)

variable (p : Protocol R)

structure RawComponents (G : NativeFamily (programme p)) (o : OriginalOperands R) where
  operation : (a : G.Algebra) → (input : SourceSite (programme p)) →
    (ctx : ClassifiedContext k input.val.1 input.val.2) →
    (target : SourceSite (programme p)) →
    ComponentUse o input.val.1 input.val.2 ctx target.val.1 target.val.2 →
    (outCtx : ClassifiedContext k target.val.1 target.val.2) →
    AASC.SMOriginalPSM3ActionBinding.RawOperation p G a input target

/-- Original PSM3 witness laws, on each actual declared source operation.
No domain-totality/alpha-surjectivity/final-profile equivalence is received. -/
structure OriginalComponentLaws (G : NativeFamily (programme p))
    (o : OriginalOperands R) (raw : RawComponents p G o) : Prop where
  reader : ∀ a input ctx target use outCtx
    (license : (raw.operation a input ctx target use outCtx).License) e value,
    G.alpha a target e value → ∀ r q,
      (replyEq p r q).r (read p ⟨target.val.1,target.val.2,outCtx,e⟩ r q)
        ((raw.operation a input ctx target use outCtx).WV license value r q)
  actionWitness : ∀ a input ctx target use outCtx
    (license : (raw.operation a input ctx target use outCtx).License) e value,
    G.alpha a input e value →
    ∀ available result, actionGraph R (nativeCall o use) e result → ∀ r q,
      (replyEq p r q).r (read p ⟨target.val.1,target.val.2,outCtx,result⟩ r q)
        ((raw.operation a input ctx target use outCtx).WV license
          ((raw.operation a input ctx target use outCtx).action license value available) r q)

/-- The same actual680 module owns the carrier and original three actions.
Only its consumed original component payload is added; no field is RSM/OY,
theta, a source-survival certificate or a completed comparison square. -/
structure Refinement where
  actions : AASC.SMOriginalPSM3ActionBinding.ReceivedModule p
  operands : OriginalOperands R
  components : RawComponents p actions.carrier operands
  originalLaws : OriginalComponentLaws p actions.carrier operands components

variable (m : Refinement p)

/-- Native invocation PREFIX before a result. The target is determined by
the original domain/AD declaration, not a selected decomposition outcome.
Used-target incidence is an original scope witness, not output existence. -/
structure Prefix (formation : Formation y) (algebra : m.actions.carrier.Algebra) where
  index : ParticleIndex k formation
  source : NativeE R index
  role : LedgerRole
  query : p.AD role
  domain : (programme p formation).Domain index source role query
  targetUsed : ∃ f : Formation y, UsedSite (programme p f)
    ⟨(programme p formation).target index source role query domain,
      (programme p formation).targetParticle index source role query domain⟩
  outContext : ClassifiedContext k
    ((programme p formation).target index source role query domain)
    ((programme p formation).targetParticle index source role query domain)

variable {f : Formation y} {a : m.actions.carrier.Algebra}

def Prefix.formation (_z : Prefix p m f a) : Formation y := f

def Prefix.algebra (_z : Prefix p m f a) : m.actions.carrier.Algebra := a

def inputSite (z : Prefix p m f a) : SourceSite (programme p) :=
  embedSite (programme p) z.formation
    (AASC.SMOriginalAlgebraImage.inputSite (programme p z.formation) z.index)

def targetSite (z : Prefix p m f a) : SourceSite (programme p) :=
  ⟨⟨(programme p z.formation).target z.index z.source z.role z.query z.domain,
    (programme p z.formation).targetParticle z.index z.source z.role z.query z.domain⟩,z.targetUsed⟩

abbrev Use (z : Prefix p m f a) := ComponentUse m.operands
  (localDomain z.index) (localParticle z.index) (actualOrigin z.index)
  (targetSite p m z).val.1 (targetSite p m z).val.2

abbrev Operation (z : Prefix p m f a) (use : Use p m z) :=
  m.components.operation z.algebra (inputSite p m z) (actualOrigin z.index)
    (targetSite p m z) use z.outContext

/-- All entries are original raw native receipts; NativeRep is an OUTPUT.
The two actual alpha receipts are distinct from the raw operator action. -/
structure Occurrence (z : Prefix p m f a) (use : Use p m z) where
  originalCall : (programme p z.formation).call z.index z.source z.role z.query z.domain =
    nativeCall m.operands use
  license : (Operation p m z use).License
  inputValue : m.actions.carrier.V z.algebra (inputSite p m z)
  inputAlpha : m.actions.carrier.alpha z.algebra (inputSite p m z) z.source inputValue
  available : (Operation p m z use).domain license inputValue
  result : R.E (targetSite p m z).val.1 (targetSite p m z).val.2
  action : actionGraph R
    ((programme p z.formation).call z.index z.source z.role z.query z.domain) z.source result
  boundary : p.BoundaryAnswer z.role z.query
  extraction : (programme p z.formation).boundaryExtraction z.index z.source z.role z.query
    z.domain ⟨result,z.outContext⟩ boundary
  outputValue : m.actions.carrier.V z.algebra (targetSite p m z)
  outputAlpha : m.actions.carrier.alpha z.algebra (targetSite p m z) result outputValue

variable {p m} {z : Prefix p m f a} {use : Use p m z}

def application (x : Occurrence p m z use) :
    ApplicationEntry (programme p z.formation) z.index z.source z.role z.query :=
  ⟨z.domain,⟨x.result,z.outContext⟩,x.action,x.boundary,x.extraction⟩

def native (x : Occurrence p m z use) : NativeRep m.actions.carrier where
  formation := z.formation
  algebra := z.algebra
  index := z.index
  source := z.source
  role := z.role
  query := z.query
  inputRealized := x.inputValue
  entry := application x
  outputRealized := x.outputValue
  inputRealization := x.inputAlpha
  outputRealization := x.outputAlpha

def projectedValue (x : Occurrence p m z use) :=
  (Operation p m z use).action x.license x.inputValue x.available

def originalReader (x : Occurrence p m z use) :
    OriginalReader p m.actions.carrier z.algebra (targetSite p m z) z.outContext where
  read := (Operation p m z use).WV x.license
  preserves := m.originalLaws.reader z.algebra (inputSite p m z) (actualOrigin z.index)
    (targetSite p m z) use z.outContext x.license

theorem projected_reply_is_original_complete_response
    (x : Occurrence p m z use) (r : LedgerRole) (q : p.AD r) :
    Quotient.mk (replyEq p r q)
      ((Operation p m z use).WV x.license (projectedValue x) r q) =
      Quotient.mk (replyEq p r q) (outputRead p m.actions.carrier (native x) r q) := by
  apply Quotient.sound
  apply (replyEq p r q).symm
  apply m.originalLaws.actionWitness z.algebra _ _ _ use _ x.license
    z.source x.inputValue x.inputAlpha x.available x.result
  rw [← x.originalCall]
  exact x.action

theorem actual_attainment_has_same_complete_reply
    (x : Occurrence p m z use) (r : LedgerRole) (q : p.AD r) :
    Quotient.mk (replyEq p r q)
      ((originalReader x).read x.outputValue r q) =
      Quotient.mk (replyEq p r q)
        ((Operation p m z use).WV x.license (projectedValue x) r q) := by
  exact (Quotient.sound ((originalReader x).preserves x.result x.outputValue x.outputAlpha r q)).symm.trans
    (projected_reply_is_original_complete_response x r q).symm

/-- An actually attained output, with its original alpha receipt. In particular
this construction does not insert projectedValue into Attainment. -/
def attainedOutput (x : Occurrence p m z use) :
    Attainment p m.actions.carrier z.algebra (targetSite p m z) z.outContext :=
  ⟨x.result,x.outputValue,x.outputAlpha⟩

def attainedOutputComparison (x : Occurrence p m z use) :=
  attainedEquiv (originalReader x)

theorem attained_output_comparison_uses_actual_receipt (x : Occurrence p m z use) :
    attainedOutputComparison x (Quotient.mk _ (attainedOutput x)) =
      Quotient.mk _ (attainedOutput x) := rfl

/-- Computed image fibre, retaining every native occurrence/receipt. It is not
a supplied five-field table, a selected representative, or a positive witness. -/
def Fibre (z : Prefix p m f a) (use : Use p m z)
    (value : m.actions.carrier.V z.algebra (targetSite p m z)) :=
  {x : Occurrence p m z use // projectedValue x = value}

def enterFibre (x : Occurrence p m z use) : Fibre z use (projectedValue x) := ⟨x,rfl⟩

theorem fibre_nonempty_iff_actual_projection
    (value : m.actions.carrier.V z.algebra (targetSite p m z)) :
    Nonempty (Fibre z use value) ↔ ∃ x : Occurrence p m z use, projectedValue x = value := by
  constructor
  · rintro ⟨⟨x,h⟩⟩; exact ⟨x,h⟩
  · rintro ⟨x,h⟩; exact ⟨⟨x,h⟩⟩

theorem native_keeps_original_production_and_alpha (x : Occurrence p m z use) :
    (native x).entry = application x ∧
    (native x).inputRealized = x.inputValue ∧
    (native x).outputRealized = x.outputValue := ⟨rfl,rfl,rfl⟩

theorem actual_component_boundary_is_reported (x : Occurrence p m z use) :
    (read p (inputFrame R z.index z.source) z.role z.query).boundary x.boundary :=
  actual_source_boundary_is_reported p _ _ _ (toApplication p (application x))

theorem original_status_needs_no_component_occurrence
    (status : StatusReceipt p (inputFrame R z.index z.source) z.role z.query) :
    (read p (inputFrame R z.index z.source) z.role z.query).status status.status :=
  actual_source_status_is_reported p _ _ _ status

section ActualSourceModule
variable {d : OriginalPreparation y} {R0 : ResponseGraphs d.particles}
  (p0 : Protocol R0) (m0 : Refinement p0)
  (readers : (a : m0.actions.carrier.Algebra) → (i : ParticleIndex d.particles d.formation) →
    OriginalReader p0 m0.actions.carrier a
      (embedSite (programme p0) d.formation
        (AASC.SMOriginalAlgebraImage.inputSite (programme p0 d.formation) i)) (actualOrigin i))

/-- The original refinement's actual carrier/alpha/independent input reader,
installed BEFORE any new representation qualification. -/
def localRefinement : LocalAlgRef (programme p0 d.formation) (output p0 d.formation) :=
  localView m0.actions.carrier d.formation (output p0 d.formation)
    (readerAt p0 m0.actions.carrier d.formation readers)

variable (other : OtherInputs (localRefinement p0 m0 readers))
  {Z : Type}
  {F : OriginalResidualCarriers
    (sourcePreparation d (programme p0 d.formation) (output p0 d.formation)) Z}
  (full : OriginalFullV
    (sourcePreparation d (programme p0 d.formation) (output p0 d.formation)) Z F)

def sourceModules : SourceModules y :=
  modules full (moduleInputs (localRefinement p0 m0 readers) other)

variable {g : OriginalQualifications (sourceModules p0 m0 readers other full)}
  (point : RepresentationPoint (sourceModules p0 m0 readers other full) g)

/-- Actual input response constructed from its original E/alpha receipt on
THIS freshly qualified source point. No old point is equated or transferred. -/
def inputResponse (i : ParticleIndex d.particles d.formation) (e : NativeE R0 i)
    (value : m0.actions.carrier.V point.parent.val.A.val
      (embedSite (programme p0) d.formation
        (AASC.SMOriginalAlgebraImage.inputSite (programme p0 d.formation) i)))
    (alpha : m0.actions.carrier.alpha point.parent.val.A.val
      (embedSite (programme p0) d.formation
        (AASC.SMOriginalAlgebraImage.inputSite (programme p0 d.formation) i)) e value) :
    (sourceModules p0 m0 readers other full).Response point.parent.val.A.val :=
  ⟨i,e,value,alpha⟩

def inputCharge (i : ParticleIndex d.particles d.formation) (e : NativeE R0 i)
    (value : m0.actions.carrier.V point.parent.val.A.val
      (embedSite (programme p0) d.formation
        (AASC.SMOriginalAlgebraImage.inputSite (programme p0 d.formation) i)))
    (alpha : m0.actions.carrier.alpha point.parent.val.A.val
      (embedSite (programme p0) d.formation
        (AASC.SMOriginalAlgebraImage.inputSite (programme p0 d.formation) i)) e value) :=
  responseChargeClass point (inputResponse p0 m0 readers other full point i e value alpha)

theorem computed_input_charge_retains_full_native_reply
    (i : ParticleIndex d.particles d.formation) (e : NativeE R0 i)
    (value : m0.actions.carrier.V point.parent.val.A.val
      (embedSite (programme p0) d.formation
        (AASC.SMOriginalAlgebraImage.inputSite (programme p0 d.formation) i)))
    (alpha : m0.actions.carrier.alpha point.parent.val.A.val
      (embedSite (programme p0) d.formation
        (AASC.SMOriginalAlgebraImage.inputSite (programme p0 d.formation) i)) e value)
    (r : LedgerRole) (q : p0.AD r) :
    chargeRead (sourceModules p0 m0 readers other full).chargeSite r q
      (inputCharge p0 m0 readers other full point i e value alpha) =
      Quotient.mk (replyEq p0 r q) (read p0 (inputFrame R0 i e) r q) := rfl

/-- Feed the newly CONSTRUCTED component occurrence's input receipt directly
into the same source-module charge receiver. The native production prefix is
indexed by the actual formation and this point's A before its result. -/
def occurrenceInputCharge
    {z : Prefix p0 m0 d.formation point.parent.val.A.val}
    {use : Use p0 m0 z} (x : Occurrence p0 m0 z use) :=
  inputCharge p0 m0 readers other full point z.index z.source x.inputValue x.inputAlpha

theorem component_input_independent_WV_is_original_reply
    {z : Prefix p0 m0 d.formation point.parent.val.A.val}
    {use : Use p0 m0 z} (x : Occurrence p0 m0 z use)
    (r : LedgerRole) (q : p0.AD r) :
    Quotient.mk (replyEq p0 r q)
      ((sourceModules p0 m0 readers other full).responseChargeRead point.parent.val.A.val
        (inputResponse p0 m0 readers other full point z.index z.source x.inputValue x.inputAlpha) r q) =
      chargeRead (sourceModules p0 m0 readers other full).chargeSite r q
        (occurrenceInputCharge p0 m0 readers other full point x) := by
  exact (Quotient.sound
    ((sourceModules p0 m0 readers other full).responseChargeReadback point.parent.val.A.val
      (inputResponse p0 m0 readers other full point z.index z.source x.inputValue x.inputAlpha) r q)).symm

/-- Original retained input standing and product-role incidence are supplied
as their actual per-use receipts, never inferred from alpha/charge equality.
The native component occurrence and all its witnesses remain present. -/
structure SourceUse
    (z : Prefix p0 m0 d.formation point.parent.val.A.val) (use : Use p0 m0 z) where
  occurrence : Occurrence p0 m0 z use
  retained : (sourceModules p0 m0 readers other full).retainedResponse point.parent.val.A.val
    (inputResponse p0 m0 readers other full point z.index z.source
      occurrence.inputValue occurrence.inputAlpha)
  productRole : (sourceModules p0 m0 readers other full).ProductRole
    point.parent.val.sectors point.parent.val.product point.parent.val.coupled
  productWitness : (sourceModules p0 m0 readers other full).productIncidence
    point.parent.val.sectors point.parent.val.product point.parent.val.coupled
    point.parent.val.A.val
    (inputResponse p0 m0 readers other full point z.index z.source
      occurrence.inputValue occurrence.inputAlpha) productRole

def representationUse
    {z : Prefix p0 m0 d.formation point.parent.val.A.val} {use : Use p0 m0 z}
    (x : SourceUse p0 m0 readers other full point z use) : RepresentationUse point where
  response := inputResponse p0 m0 readers other full point z.index z.source
    x.occurrence.inputValue x.occurrence.inputAlpha
  retained := x.retained
  productRole := x.productRole
  productWitness := x.productWitness

theorem retained_use_charge_is_original_component_input
    {z : Prefix p0 m0 d.formation point.parent.val.A.val} {use : Use p0 m0 z}
    (x : SourceUse p0 m0 readers other full point z use) :
    responseChargeClass point (representationUse p0 m0 readers other full point x).response =
      occurrenceInputCharge p0 m0 readers other full point x.occurrence := rfl

/-- The source-retained fibre is ALSO constructed, with actual product-role
and standing receipts. There is no automatic positive occupancy or selector. -/
def RetainedFibre
    {z : Prefix p0 m0 d.formation point.parent.val.A.val} {use : Use p0 m0 z}
    (value : m0.actions.carrier.V point.parent.val.A.val (targetSite p0 m0 z)) :=
  {x : SourceUse p0 m0 readers other full point z use // projectedValue x.occurrence = value}

def enterRetainedFibre
    {z : Prefix p0 m0 d.formation point.parent.val.A.val} {use : Use p0 m0 z}
    (x : SourceUse p0 m0 readers other full point z use) :
    RetainedFibre p0 m0 readers other full point (z := z) (use := use)
      (projectedValue x.occurrence) := ⟨x,rfl⟩

theorem retained_component_full_charge_readback
    {z : Prefix p0 m0 d.formation point.parent.val.A.val} {use : Use p0 m0 z}
    (x : SourceUse p0 m0 readers other full point z use)
    (r : LedgerRole) (q : p0.AD r) :
    chargeRead (sourceModules p0 m0 readers other full).chargeSite r q
      (responseChargeClass point (representationUse p0 m0 readers other full point x).response) =
      Quotient.mk (replyEq p0 r q) (read p0 (inputFrame R0 z.index z.source) r q) :=
  computed_input_charge_retains_full_native_reply p0 m0 readers other full point
    z.index z.source x.occurrence.inputValue x.occurrence.inputAlpha r q

end ActualSourceModule

end AASC.SMOriginalComponentRefinement
