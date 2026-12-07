import SSMOriginalFullSR3Source

/-!
Original PSM3 Def7.1 receiving on the SAME intrinsic W family.
The earlier p3 qualification and original physical interpretation are conditional
inputs (R0 telescope §§2.2-2.3), not conclusions manufactured by this receiver.
The values below are the original partial operators. Only their literal-W
membership proofs and faithful quotient/readback are newly constructed.
No alpha section, selected output W representative, or NativeKsub input occurs.
-/
namespace AASC.SMOriginalSubcarrierQualification
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMContextAlgebraicReader
  AASC.SMOriginalSR3CarrierIncidence AASC.SMOriginalSR3SourceExtraction
  AASC.SMOriginalSR3OperationObservation AASC.SMOriginalSR3NativeObservation
  AASC.SMOriginalSR3ActionQualification AASC.SMOriginalFullSR3Source
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (source : OriginalObservedCore (R := R))
  (original : OriginalCarrierWitnesses source)
  {a : source.algebra.carriers.AlgebraIndex}

/-- The original local restriction is not a fabricated native Call. Its
original continuation/interface, contexts, partial map and source graph are
fixed before qualification. Authority/completeness remain original inputs. -/
structure OriginalLocalRestriction (a : source.algebra.carriers.AlgebraIndex) where
  input : SourceSite (programme (originalProtocol source))
  target : SourceSite (programme (originalProtocol source))
  inputContext : ClassifiedContext k input.val.1 input.val.2
  outputContext : ClassifiedContext k target.val.1 target.val.2
  interface : y.a1.Interface input.val.1 target.val.1
  continuation : y.roles.continuation input.val.1 target.val.1
  interfaceSupported : y.a1.supports interface continuation
  operation : PartialMap (source.algebra.carriers.V a input)
    (source.algebra.carriers.V a target)
  SourceGraph : R.E input.val.1 input.val.2 → R.E target.val.1 target.val.2 → Type

/-- Actual source restriction availability is computed from its whole graph. -/
def OriginalLocalRestriction.SourceDomain (r : OriginalLocalRestriction source a)
    (e : R.E r.input.val.1 r.input.val.2) : Prop :=
  Nonempty (Σ out : R.E r.target.val.1 r.target.val.2, r.SourceGraph e out)

/-- Original ambient restriction law, not a subcarrier conclusion. -/
structure OriginalRestrictionLaw (r : OriginalLocalRestriction source a) : Prop where
  domain : ∀ e v, source.algebra.carriers.alpha a r.input e v →
    (r.operation.Domain v ↔ OriginalLocalRestriction.SourceDomain source r e)
  witness : ∀ e v, source.algebra.carriers.alpha a r.input e v →
    ∀ available out, r.SourceGraph e out →
      originalSourceCarrierProfile source original r.target out =
        originalAlgebraicCarrierProfile source original a r.target
          (r.operation.value v available)

abbrev NativeW (span : OriginalSubcarrierSpan source a)
    (site : SourceSite (programme (originalProtocol source))) :=
  {v : source.algebra.carriers.V a site // originalSubAlgebraicMember source span site v}

/-- Literal original Def7.1 closure, supplied by the earlier p3 on W itself.
The existential is in Prop: no output representative is selected. -/
def OriginalWActionClosed (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a args) : Prop :=
  let slot := actionSlot (originalProtocol source) (originalAlgRef source) a args code
  let op := originalOperator (originalProtocol source) (originalAlgRef source) a slot
  let licence := countedLicence (originalProtocol source) (originalAlgRef source) a args code
  ∀ w : span.V slot.input, ∀ h : op.domain licence (span.includeV slot.input w),
    ∃ w' : span.V slot.target,
      span.includeV slot.target w' = op.action licence (span.includeV slot.input w) h

def NativeWActionClosed (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a args) : Prop :=
  let slot := actionSlot (originalProtocol source) (originalAlgRef source) a args code
  let op := originalOperator (originalProtocol source) (originalAlgRef source) a slot
  let licence := countedLicence (originalProtocol source) (originalAlgRef source) a args code
  ∀ v : NativeW source span slot.input, ∀ h : op.domain licence v.val,
    originalSubAlgebraicMember source span slot.target (op.action licence v.val h)

theorem original_action_closure_derives_native_image_closure
    (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a args)
    (p3 : OriginalWActionClosed source span args code) :
    NativeWActionClosed source span args code := by
  intro v h
  rcases v with ⟨v,⟨w,same⟩⟩
  cases same
  exact p3 w h

/-- An actual deterministic partial operator. Its output value is computed by
the ambient operator; the proof never chooses w' from an existential. -/
def nativeWAction (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a args)
    (p3 : OriginalWActionClosed source span args code) :
    PartialMap (NativeW source span
      (actionSlot (originalProtocol source) (originalAlgRef source) a args code).input)
      (NativeW source span
        (actionSlot (originalProtocol source) (originalAlgRef source) a args code).target) where
  Domain := fun v => (originalOperator (originalProtocol source) (originalAlgRef source) a
    (actionSlot (originalProtocol source) (originalAlgRef source) a args code)).domain
      (countedLicence (originalProtocol source) (originalAlgRef source) a args code) v.val
  value := fun v h => ⟨_,original_action_closure_derives_native_image_closure
    source span args code p3 v h⟩

def OriginalWRestrictionClosed (span : OriginalSubcarrierSpan source a)
    (r : OriginalLocalRestriction source a) : Prop :=
  ∀ w : span.V r.input, ∀ h : r.operation.Domain (span.includeV r.input w),
    ∃ w' : span.V r.target,
      span.includeV r.target w' = r.operation.value (span.includeV r.input w) h

theorem original_restriction_closure_derives_native_image_closure
    (span : OriginalSubcarrierSpan source a) (r : OriginalLocalRestriction source a)
    (p3 : OriginalWRestrictionClosed source span r)
    (v : NativeW source span r.input) (h : r.operation.Domain v.val) :
    originalSubAlgebraicMember source span r.target (r.operation.value v.val h) := by
  rcases v with ⟨v,⟨w,same⟩⟩
  cases same
  exact p3 w h

def nativeWRestriction (span : OriginalSubcarrierSpan source a)
    (r : OriginalLocalRestriction source a)
    (p3 : OriginalWRestrictionClosed source span r) :
    PartialMap (NativeW source span r.input) (NativeW source span r.target) where
  Domain := fun v => r.operation.Domain v.val
  value := fun v h => ⟨r.operation.value v.val h,
    original_restriction_closure_derives_native_image_closure source span r p3 v h⟩

theorem native_restriction_has_exact_original_value
    (span : OriginalSubcarrierSpan source a) (r : OriginalLocalRestriction source a)
    (p3 : OriginalWRestrictionClosed source span r)
    (v : NativeW source span r.input) (h : r.operation.Domain v.val) :
    ((nativeWRestriction source span r p3).value v h).val = r.operation.value v.val h := rfl

theorem native_restriction_has_exact_original_domain
    (span : OriginalSubcarrierSpan source a) (r : OriginalLocalRestriction source a)
    (p3 : OriginalWRestrictionClosed source span r) (v : NativeW source span r.input) :
    (nativeWRestriction source span r p3).Domain v ↔ r.operation.Domain v.val := Iff.rfl

/-- Quotient of the whole literal W image by its COMPLETE original algebraic
response profile. Unattained V values are not given source preimages. -/
def nativeWKernel (span : OriginalSubcarrierSpan source a)
    (site : SourceSite (programme (originalProtocol source))) : Setoid (NativeW source span site) where
  r := fun l r => originalAlgebraicCarrierProfile source original a site l.val =
    originalAlgebraicCarrierProfile source original a site r.val
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h g => h.trans g⟩

abbrev NativeWQuotient (span : OriginalSubcarrierSpan source a)
    (site : SourceSite (programme (originalProtocol source))) :=
  Quotient (nativeWKernel source original span site)

def NativeWProfileImage (span : OriginalSubcarrierSpan source a)
    (site : SourceSite (programme (originalProtocol source))) :=
  {p : OriginalWholeCarrierProfile source original site //
    ∃ v : NativeW source span site,
      originalAlgebraicCarrierProfile source original a site v.val = p}

def nativeWQuotientToImage (span : OriginalSubcarrierSpan source a)
    (site : SourceSite (programme (originalProtocol source))) :
    NativeWQuotient source original span site → NativeWProfileImage source original span site :=
  Quotient.lift (fun v => ⟨originalAlgebraicCarrierProfile source original a site v.val,⟨v,rfl⟩⟩)
    (fun _ _ h => Subtype.ext h)

theorem native_W_quotient_comparison_is_injective (span : OriginalSubcarrierSpan source a)
    (site : SourceSite (programme (originalProtocol source))) :
    ∀ l r : NativeWQuotient source original span site,
      nativeWQuotientToImage source original span site l =
        nativeWQuotientToImage source original span site r → l = r := by
  intro l
  refine Quotient.inductionOn l ?_
  intro l r
  refine Quotient.inductionOn r ?_
  intro r h
  exact Quotient.sound (congrArg Subtype.val h)

theorem native_W_quotient_covers_exact_original_profile_image
    (span : OriginalSubcarrierSpan source a)
    (site : SourceSite (programme (originalProtocol source)))
    (image : NativeWProfileImage source original span site) :
    ∃ q : NativeWQuotient source original span site,
      nativeWQuotientToImage source original span site q = image := by
  rcases image with ⟨profile,⟨v,same⟩⟩
  refine ⟨Quotient.mk (nativeWKernel source original span site) v,?_⟩
  exact Subtype.ext same

/-- The two actual profiles agree on original alpha-related inputs. This is
relational, and does not define a map on every source state or formal value. -/
theorem original_alpha_receives_literal_W_profile
    (span : OriginalSubcarrierSpan source a)
    (includes : ∀ site e v, span.alpha site e v →
      source.algebra.carriers.alpha a site (span.includeE site e) (span.includeV site v))
    (site : SourceSite (programme (originalProtocol source)))
    (e : span.E site) (v : span.V site) (alpha : span.alpha site e v) :
    originalSourceCarrierProfile source original site (span.includeE site e) =
      (nativeWQuotientToImage source original span site
        (Quotient.mk (nativeWKernel source original span site)
          ⟨span.includeV site v,⟨v,rfl⟩⟩)).val :=
  original_alpha_preserves_whole_carrier_profile source original a site _ _ (includes site e v alpha)

/-- Original quotient/domain congruence of a partial action on literal W.
Domain congruence is explicit; it does not follow from profile equality. -/
def OriginalWActionQuotientLaw (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a args) : Prop :=
  let slot := actionSlot (originalProtocol source) (originalAlgRef source) a args code
  let op := originalOperator (originalProtocol source) (originalAlgRef source) a slot
  let licence := countedLicence (originalProtocol source) (originalAlgRef source) a args code
  ∀ l r : span.V slot.input,
    originalAlgebraicCarrierProfile source original a slot.input (span.includeV slot.input l) =
      originalAlgebraicCarrierProfile source original a slot.input (span.includeV slot.input r) →
    (op.domain licence (span.includeV slot.input l) ↔ op.domain licence (span.includeV slot.input r)) ∧
    (∀ hl hr, originalAlgebraicCarrierProfile source original a slot.target
      (op.action licence (span.includeV slot.input l) hl) =
        originalAlgebraicCarrierProfile source original a slot.target
          (op.action licence (span.includeV slot.input r) hr))

def NativeWActionQuotientLaw (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a args)
    (closed : OriginalWActionClosed source span args code) : Prop :=
  let slot := actionSlot (originalProtocol source) (originalAlgRef source) a args code
  let op := nativeWAction source span args code closed
  ∀ l r : NativeW source span slot.input,
    (nativeWKernel source original span slot.input).r l r →
    (op.Domain l ↔ op.Domain r) ∧
      (∀ hl hr, (nativeWKernel source original span slot.target).r
        (op.value l hl) (op.value r hr))

theorem original_action_quotient_law_derives_native_partial_congruence
    (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a args)
    (closed : OriginalWActionClosed source span args code)
    (law : OriginalWActionQuotientLaw source original span args code) :
    NativeWActionQuotientLaw source original span args code closed := by
  intro l r same
  rcases l with ⟨l,⟨wl,el⟩⟩
  rcases r with ⟨r,⟨wr,er⟩⟩
  cases el
  cases er
  exact law wl wr same

/-- The quotient operation remains a partial relation. Every edge retains an
actual admitted input and its original domain receipt; no selector is added. -/
def nativeWActionQuotientGraph (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a args)
    (closed : OriginalWActionClosed source span args code)
    (left : NativeWQuotient source original span
      (actionSlot (originalProtocol source) (originalAlgRef source) a args code).input)
    (right : NativeWQuotient source original span
      (actionSlot (originalProtocol source) (originalAlgRef source) a args code).target) : Prop :=
  ∃ v : NativeW source span
      (actionSlot (originalProtocol source) (originalAlgRef source) a args code).input,
    ∃ h : (nativeWAction source span args code closed).Domain v,
      Quotient.mk (nativeWKernel source original span
        (actionSlot (originalProtocol source) (originalAlgRef source) a args code).input) v = left ∧
      Quotient.mk (nativeWKernel source original span
        (actionSlot (originalProtocol source) (originalAlgRef source) a args code).target)
        ((nativeWAction source span args code closed).value v h) = right

theorem original_action_quotient_law_makes_native_relation_functional
    (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a args)
    (closed : OriginalWActionClosed source span args code)
    (law : OriginalWActionQuotientLaw source original span args code)
    (left : NativeWQuotient source original span
      (actionSlot (originalProtocol source) (originalAlgRef source) a args code).input)
    (r s : NativeWQuotient source original span
      (actionSlot (originalProtocol source) (originalAlgRef source) a args code).target)
    (first : nativeWActionQuotientGraph source original span args code closed left r)
    (second : nativeWActionQuotientGraph source original span args code closed left s) : r = s := by
  rcases first with ⟨v,h,vl,vr⟩
  rcases second with ⟨w,g,wl,ws⟩
  have same := Quotient.exact (vl.trans wl.symm)
  have congruence := original_action_quotient_law_derives_native_partial_congruence
    source original span args code closed law v w same
  exact vr.symm.trans ((Quotient.sound (congruence.2 h g)).trans ws)

def OriginalWRestrictionQuotientLaw (span : OriginalSubcarrierSpan source a)
    (r : OriginalLocalRestriction source a) : Prop :=
  ∀ l v : span.V r.input,
    originalAlgebraicCarrierProfile source original a r.input (span.includeV r.input l) =
      originalAlgebraicCarrierProfile source original a r.input (span.includeV r.input v) →
    (r.operation.Domain (span.includeV r.input l) ↔ r.operation.Domain (span.includeV r.input v)) ∧
    (∀ hl hv, originalAlgebraicCarrierProfile source original a r.target
      (r.operation.value (span.includeV r.input l) hl) =
        originalAlgebraicCarrierProfile source original a r.target
          (r.operation.value (span.includeV r.input v) hv))

def NativeWRestrictionQuotientLaw (span : OriginalSubcarrierSpan source a)
    (r : OriginalLocalRestriction source a)
    (closed : OriginalWRestrictionClosed source span r) : Prop :=
  ∀ l v : NativeW source span r.input,
    (nativeWKernel source original span r.input).r l v →
    ((nativeWRestriction source span r closed).Domain l ↔
      (nativeWRestriction source span r closed).Domain v) ∧
    (∀ hl hv, (nativeWKernel source original span r.target).r
      ((nativeWRestriction source span r closed).value l hl)
      ((nativeWRestriction source span r closed).value v hv))

theorem original_restriction_quotient_law_derives_native_partial_congruence
    (span : OriginalSubcarrierSpan source a) (r : OriginalLocalRestriction source a)
    (closed : OriginalWRestrictionClosed source span r)
    (law : OriginalWRestrictionQuotientLaw source original span r) :
    NativeWRestrictionQuotientLaw source original span r closed := by
  intro l v same
  rcases l with ⟨l,⟨wl,el⟩⟩
  rcases v with ⟨v,⟨wv,ev⟩⟩
  cases el
  cases ev
  exact law wl wv same

theorem native_restriction_readback_is_original_whole_witness_square
    (span : OriginalSubcarrierSpan source a) (r : OriginalLocalRestriction source a)
    (closed : OriginalWRestrictionClosed source span r)
    (law : OriginalRestrictionLaw source original r)
    (e : R.E r.input.val.1 r.input.val.2) (v : NativeW source span r.input)
    (alpha : source.algebra.carriers.alpha a r.input e v.val)
    (available : (nativeWRestriction source span r closed).Domain v)
    (out : R.E r.target.val.1 r.target.val.2) (edge : r.SourceGraph e out) :
    originalSourceCarrierProfile source original r.target out =
      originalAlgebraicCarrierProfile source original a r.target
        ((nativeWRestriction source span r closed).value v available).val :=
  law.witness e v.val alpha available out edge

/-- The interface predicate uses the call's dependent target in its return
motive. This is the original call interface, not a new comparison law. -/
def OriginalCallInterface {U : y.roles.Domain} {pi : k.ParticleClass U}
    {ctx : ClassifiedContext k U pi} {V : y.roles.Domain} {pj : k.ParticleClass V}
    (call : Call R.OriginalTest U pi ctx V pj) : y.a1.Interface U V → Prop :=
  match call with
  | .transition _ _ arrow => fun interface => HEq interface arrow.interface
  | .transport transport _ => fun interface => HEq interface transport.interface
  | .loop _ => fun _ => False
  | .sourceTest _ => fun _ => False

/-- Per-use partial extraction at an ACTUAL native step and its original
interface. These are data before the original role-comparison qualification. -/
structure OriginalInterfaceRoleUse
    (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a) where
  code : ActionCode (originalProtocol source) (originalAlgRef source) a args
  sourceState : span.E (actionSlot (originalProtocol source) (originalAlgRef source) a args code).input
  input : SourceFrame R
  target : SourceFrame R
  step : SourceStep input target
  inputIncidence : input = ⟨
    (actionSlot (originalProtocol source) (originalAlgRef source) a args code).input.val.1,
    (actionSlot (originalProtocol source) (originalAlgRef source) a args code).input.val.2,
    (actionSlot (originalProtocol source) (originalAlgRef source) a args code).inputContext,
    span.includeE (actionSlot (originalProtocol source) (originalAlgRef source) a args code).input sourceState⟩
  targetRegion : target.region = (actionSlot (originalProtocol source) (originalAlgRef source) a args code).target.val.1
  callIncidence : HEq step.call (AASC.SMOriginalPSM3ActionBinding.nativeCall (originalProtocol source)
    (actionSlot (originalProtocol source) (originalAlgRef source) a args code).inputContext
    (actionSlot (originalProtocol source) (originalAlgRef source) a args code).use)
  interface : y.a1.Interface input.region target.region
  interfaceIncidence : OriginalCallInterface step.call interface
  graphs : OriginalEndpointRoleGraphs source step (y.a1.values interface)
  left : A1Reading (y.a1.values interface)
  right : A1Reading (y.a1.values interface)
  incidence : OriginalEndpointRoleReadback source graphs left right
  persistence : source.observers.persistence input target step

structure OriginalLoopRoleUse
    (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a) where
  code : args.HolonomyArgument
  sourceState : span.E
    (actionSlot (originalProtocol source) (originalAlgRef source) a args (.inr (.inr code))).input
  input : SourceFrame R
  residue : A3StandingResidue y input.region
  result : ClassifiedResult R input.region input.particle
  action : R.ActOmega input.particle input.context residue input.response result.response
  inputIncidence : input = ⟨
    (actionSlot (originalProtocol source) (originalAlgRef source) a args (.inr (.inr code))).input.val.1,
    (actionSlot (originalProtocol source) (originalAlgRef source) a args (.inr (.inr code))).input.val.2,
    (actionSlot (originalProtocol source) (originalAlgRef source) a args (.inr (.inr code))).inputContext,
    span.includeE (actionSlot (originalProtocol source) (originalAlgRef source) a args (.inr (.inr code))).input sourceState⟩
  callIncidence : HEq (originalLoopSourceStep input residue result action).call
    (AASC.SMOriginalPSM3ActionBinding.nativeCall (originalProtocol source)
      (actionSlot (originalProtocol source) (originalAlgRef source) a args (.inr (.inr code))).inputContext
      (actionSlot (originalProtocol source) (originalAlgRef source) a args (.inr (.inr code))).use)
  ledgers : OriginalStepEndpointLedgers (originalLoopSourceStep input residue result action)
  persistence : source.observers.persistence input
    ⟨input.region,input.particle,result.context,result.response⟩
    (originalLoopSourceStep input residue result action)

/-- A genuine local restriction need not be a575.SourceStep. Its receipt is
instead tied to its OWN source graph, endpoints, interface and extraction. -/
structure OriginalRestrictionRoleUse (span : OriginalSubcarrierSpan source a)
    (r : OriginalLocalRestriction source a) where
  sourceState : span.E r.input
  input : R.E r.input.val.1 r.input.val.2
  target : R.E r.target.val.1 r.target.val.2
  sourceIncidence : span.includeE r.input sourceState = input
  admitted : OriginalLocalRestriction.SourceDomain source r input
  graph : r.SourceGraph input target
  sourceField : (y.a1.values r.interface).fieldCarrier → Type
  targetField : (y.a1.values r.interface).fieldCarrier → Type
  sourceParticle : (y.a1.values r.interface).particle → Type
  targetParticle : (y.a1.values r.interface).particle → Type
  left : A1Reading (y.a1.values r.interface)
  right : A1Reading (y.a1.values r.interface)
  sourceFieldReceipt : sourceField left.fieldCarrier
  targetFieldReceipt : targetField right.fieldCarrier
  sourceParticleReceipt : sourceParticle left.particle
  targetParticleReceipt : targetParticle right.particle

structure NativeRestrictionRoleReceipts (span : OriginalSubcarrierSpan source a) (r : OriginalLocalRestriction source a)
    (use : OriginalRestrictionRoleUse source span r) where
  field : Σ l : (y.a1.values r.interface).fieldCarrier,
    Σ t : (y.a1.values r.interface).fieldCarrier,
      use.sourceField l × use.targetField t × PLift ((y.a1.values r.interface).fieldEq.r l t)
  particle : Σ l : (y.a1.values r.interface).particle,
    Σ t : (y.a1.values r.interface).particle,
      use.sourceParticle l × use.targetParticle t × PLift ((y.a1.values r.interface).particleEq.r l t)

def receiveOriginalRestrictionRoles (span : OriginalSubcarrierSpan source a) (r : OriginalLocalRestriction source a)
    (use : OriginalRestrictionRoleUse source span r)
    (p3 : A1Preserves (y.a1.values r.interface) use.left use.right) :
    NativeRestrictionRoleReceipts source span r use where
  field := ⟨use.left.fieldCarrier,use.right.fieldCarrier,
    use.sourceFieldReceipt,use.targetFieldReceipt,⟨p3.1⟩⟩
  particle := ⟨use.left.particle,use.right.particle,
    use.sourceParticleReceipt,use.targetParticleReceipt,⟨p3.2.1⟩⟩

/-- The whole ORIGINAL families are fixed before filtering. Completeness and
physical meaning are the earlier module's source assumptions, not certified
by this record. Optional ProbeUse never replaces the intrinsic Index. -/
structure OriginalP3SubcarrierFamily
    (arguments : (a : source.algebra.carriers.AlgebraIndex) →
      OriginalActionArguments (originalProtocol source) (originalAlgRef source) a) where
  inventory : OriginalIntrinsicSubInventory source
  alphaIncludes : ∀ i site e v, (inventory.span i).alpha site e v →
    source.algebra.carriers.alpha (inventory.algebra i) site
      ((inventory.span i).includeE site e) ((inventory.span i).includeV site v)
  Restriction : inventory.Index → Type
  restriction : (i : inventory.Index) → Restriction i →
    OriginalLocalRestriction source (inventory.algebra i)
  InterfaceRole : inventory.Index → Type
  interfaceRole : (i : inventory.Index) → InterfaceRole i → OriginalInterfaceRoleUse source (inventory.span i) (arguments (inventory.algebra i))
  LoopRole : inventory.Index → Type
  loopRole : (i : inventory.Index) → LoopRole i → OriginalLoopRoleUse source (inventory.span i) (arguments (inventory.algebra i))
  RestrictionRole : (i : inventory.Index) → Restriction i → Type
  restrictionRole : (i : inventory.Index) → (r : Restriction i) → RestrictionRole i r →
    OriginalRestrictionRoleUse source (inventory.span i) (restriction i r)

variable {arguments : (a : source.algebra.carriers.AlgebraIndex) →
  OriginalActionArguments (originalProtocol source) (originalAlgRef source) a}

def OriginalP3SubcarrierFamily.actionArguments
    (_family : OriginalP3SubcarrierFamily source arguments) := arguments

def OriginalLoopRoleComparison (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (use : OriginalLoopRoleUse source span args) : Prop :=
  (∀ q : y.boundaryFamily.Query use.input.region .fieldCarrier,
    (y.boundaryFamily.answerEq use.input.region .fieldCarrier q).r
      (y.boundaryFamily.read use.input.region use.ledgers.left .fieldCarrier q)
      (y.boundaryFamily.read use.input.region use.ledgers.right .fieldCarrier q)) ∧
  (∀ q : y.boundaryFamily.Query use.input.region .particle,
    (y.boundaryFamily.answerEq use.input.region .particle q).r
      (y.boundaryFamily.read use.input.region use.ledgers.left .particle q)
      (y.boundaryFamily.read use.input.region use.ledgers.right .particle q))

/-- The original earlier p3 qualification at its exact source formulas. The
role comparisons are original A1/A2/A3 outputs, not native flags. Domain and
whole-witness laws are ambient original AlgRef conditions. -/
structure OriginalP3SubcarrierQualified (family : OriginalP3SubcarrierFamily source arguments) : Prop where
  actions : ∀ i code, OriginalWActionClosed source (family.inventory.span i)
    (OriginalP3SubcarrierFamily.actionArguments source family (family.inventory.algebra i)) code
  actionQuotient : ∀ i code, OriginalWActionQuotientLaw source original
    (family.inventory.span i) (OriginalP3SubcarrierFamily.actionArguments source family (family.inventory.algebra i)) code
  wholeAction : ∀ i, OriginalWholeActionLaw source original (family.inventory.algebra i)
    (OriginalP3SubcarrierFamily.actionArguments source family (family.inventory.algebra i))
  restrictions : ∀ i r, OriginalWRestrictionClosed source (family.inventory.span i) (family.restriction i r)
  restrictionQuotient : ∀ i r, OriginalWRestrictionQuotientLaw source original
    (family.inventory.span i) (family.restriction i r)
  restrictionLaw : ∀ i r, OriginalRestrictionLaw source original (family.restriction i r)
  interfaceRoles : ∀ i u,
    let use := family.interfaceRole i u
    A1Preserves (y.a1.values use.interface) use.left use.right
  loopRoles : ∀ i u, OriginalLoopRoleComparison source (family.inventory.span i)
    (OriginalP3SubcarrierFamily.actionArguments source family (family.inventory.algebra i)) (family.loopRole i u)
  restrictionRoles : ∀ i r u,
    let use := family.restrictionRole i r u
    A1Preserves (y.a1.values (family.restriction i r).interface) use.left use.right

/-- Native partial-domain congruence, stated independently of any chosen
original closure proof. It applies to EVERY member of the literal W image. -/
def NativeImageActionCongruence (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a args) : Prop :=
  let slot := actionSlot (originalProtocol source) (originalAlgRef source) a args code
  let op := originalOperator (originalProtocol source) (originalAlgRef source) a slot
  let licence := countedLicence (originalProtocol source) (originalAlgRef source) a args code
  ∀ l r : NativeW source span slot.input,
    (nativeWKernel source original span slot.input).r l r →
    (op.domain licence l.val ↔ op.domain licence r.val) ∧
    (∀ hl hr, originalAlgebraicCarrierProfile source original a slot.target (op.action licence l.val hl) =
      originalAlgebraicCarrierProfile source original a slot.target (op.action licence r.val hr))

theorem original_action_law_derives_native_image_congruence
    (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a args)
    (law : OriginalWActionQuotientLaw source original span args code) :
    NativeImageActionCongruence source original span args code := by
  intro l r same
  rcases l with ⟨l,⟨wl,el⟩⟩
  rcases r with ⟨r,⟨wr,er⟩⟩
  cases el
  cases er
  exact law wl wr same

def NativeActionWitnessSquare (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a args) : Prop :=
  let slot := actionSlot (originalProtocol source) (originalAlgRef source) a args code
  let op := originalOperator (originalProtocol source) (originalAlgRef source) a slot
  let licence := countedLicence (originalProtocol source) (originalAlgRef source) a args code
  ∀ e (v : NativeW source span slot.input), source.algebra.carriers.alpha a slot.input e v.val →
    ∀ h out, actionGraph R (AASC.SMOriginalPSM3ActionBinding.nativeCall
      (originalProtocol source) slot.inputContext slot.use) e out →
    originalSourceCarrierProfile source original slot.target out =
      originalAlgebraicCarrierProfile source original a slot.target (op.action licence v.val h)

def NativeActionDomainExact (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a args) : Prop :=
  let slot := actionSlot (originalProtocol source) (originalAlgRef source) a args code
  let op := originalOperator (originalProtocol source) (originalAlgRef source) a slot
  let licence := countedLicence (originalProtocol source) (originalAlgRef source) a args code
  ∀ e (v : NativeW source span slot.input), source.algebra.carriers.alpha a slot.input e v.val →
    (op.domain licence v.val ↔ Nonempty (Σ out : R.E slot.target.val.1 slot.target.val.2,
      actionGraph R (AASC.SMOriginalPSM3ActionBinding.nativeCall
        (originalProtocol source) slot.inputContext slot.use) e out))

def NativeAdmittedActionCondition (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a args) : Prop :=
  NativeWActionClosed source span args code ∧
  NativeImageActionCongruence source original span args code ∧
  NativeActionWitnessSquare source original span args code ∧
  NativeActionDomainExact source span args code

theorem original_qualified_action_derives_native_condition
    (span : OriginalSubcarrierSpan source a)
    (args : OriginalActionArguments (originalProtocol source) (originalAlgRef source) a)
    (code : ActionCode (originalProtocol source) (originalAlgRef source) a args)
    (closed : OriginalWActionClosed source span args code)
    (quotient : OriginalWActionQuotientLaw source original span args code)
    (whole : OriginalWholeActionLaw source original a args) :
    NativeAdmittedActionCondition source original span args code := by
  refine ⟨original_action_closure_derives_native_image_closure source span args code closed,
    original_action_law_derives_native_image_congruence source original span args code quotient,?_,?_⟩
  · intro e v alpha h out edge
    exact whole.witness code e v.val alpha h out edge
  · intro e v alpha
    exact (originalAlgRef source).actionLaws.domain a _ _ _ _ _ _ e v.val alpha

def NativeImageRestrictionCongruence (span : OriginalSubcarrierSpan source a)
    (r : OriginalLocalRestriction source a) : Prop :=
  ∀ l v : NativeW source span r.input,
    (nativeWKernel source original span r.input).r l v →
    (r.operation.Domain l.val ↔ r.operation.Domain v.val) ∧
    (∀ hl hv, originalAlgebraicCarrierProfile source original a r.target (r.operation.value l.val hl) =
      originalAlgebraicCarrierProfile source original a r.target (r.operation.value v.val hv))

def NativeRestrictionCondition (span : OriginalSubcarrierSpan source a)
    (r : OriginalLocalRestriction source a) : Prop :=
  (∀ v : NativeW source span r.input, ∀ h : r.operation.Domain v.val,
    originalSubAlgebraicMember source span r.target (r.operation.value v.val h)) ∧
  NativeImageRestrictionCongruence source original span r ∧
  (∀ e (v : NativeW source span r.input), source.algebra.carriers.alpha a r.input e v.val →
    (r.operation.Domain v.val ↔ OriginalLocalRestriction.SourceDomain source r e)) ∧
  (∀ e (v : NativeW source span r.input), source.algebra.carriers.alpha a r.input e v.val →
    ∀ available out, r.SourceGraph e out →
      originalSourceCarrierProfile source original r.target out =
        originalAlgebraicCarrierProfile source original a r.target (r.operation.value v.val available))

theorem original_qualified_restriction_derives_native_condition
    (span : OriginalSubcarrierSpan source a) (r : OriginalLocalRestriction source a)
    (closed : OriginalWRestrictionClosed source span r)
    (quotient : OriginalWRestrictionQuotientLaw source original span r)
    (law : OriginalRestrictionLaw source original r) :
    NativeRestrictionCondition source original span r := by
  refine ⟨original_restriction_closure_derives_native_image_closure source span r closed,?_,?_,?_⟩
  · intro l v same
    rcases l with ⟨l,⟨wl,el⟩⟩
    rcases v with ⟨v,⟨wv,ev⟩⟩
    cases el
    cases ev
    exact quotient wl wv same
  · intro e v alpha
    exact law.domain e v.val alpha
  · intro e v alpha available out edge
    exact law.witness e v.val alpha available out edge

/-- Exactly five source-indexed consumer groups. All original action and
restriction families remain complete as received; no ProbeUse filtering.
The input p3 proof is not a field of this native consumer. -/
structure NativeFiveConditions (family : OriginalP3SubcarrierFamily source arguments)
    (i : family.inventory.Index) : Prop where
  transition : ∀ t, NativeAdmittedActionCondition source original (family.inventory.span i)
    (OriginalP3SubcarrierFamily.actionArguments source family (family.inventory.algebra i)) (.inl t)
  continuation : (∀ t, NativeAdmittedActionCondition source original (family.inventory.span i)
      (OriginalP3SubcarrierFamily.actionArguments source family (family.inventory.algebra i)) (.inr (.inl t))) ∧
    (∀ r, NativeRestrictionCondition source original (family.inventory.span i) (family.restriction i r))
  loop : ∀ t, NativeAdmittedActionCondition source original (family.inventory.span i)
    (OriginalP3SubcarrierFamily.actionArguments source family (family.inventory.algebra i)) (.inr (.inr t))
  quotient : (∀ site, ∀ l r : NativeWQuotient source original (family.inventory.span i) site,
      nativeWQuotientToImage source original (family.inventory.span i) site l =
        nativeWQuotientToImage source original (family.inventory.span i) site r → l = r) ∧
    (∀ site, ∀ image : NativeWProfileImage source original (family.inventory.span i) site,
      ∃ q, nativeWQuotientToImage source original (family.inventory.span i) site q = image) ∧
    (∀ site e v, (family.inventory.span i).alpha site e v →
      originalSourceCarrierProfile source original site ((family.inventory.span i).includeE site e) =
        originalAlgebraicCarrierProfile source original (family.inventory.algebra i) site
          ((family.inventory.span i).includeV site v))
  roles : (∀ u, let use := family.interfaceRole i u
      Nonempty (NativeStepRoleReceipts source use.step (y.a1.values use.interface) use.graphs)) ∧
    (∀ u, let use := family.loopRole i u
      Nonempty (NativeLoopRoleReceipts source use.input use.residue use.result use.action use.ledgers)) ∧
    (∀ r u, Nonempty (NativeRestrictionRoleReceipts source (family.inventory.span i)
      (family.restriction i r) (family.restrictionRole i r u)))

theorem original_qualified_p3_derives_native_five_conditions
    (family : OriginalP3SubcarrierFamily source arguments)
    (p3 : OriginalP3SubcarrierQualified source original family)
    (i : family.inventory.Index) : NativeFiveConditions source original family i where
  transition := fun t => original_qualified_action_derives_native_condition source original _ _ _
    (p3.actions i (.inl t)) (p3.actionQuotient i (.inl t)) (p3.wholeAction i)
  continuation := ⟨fun t => original_qualified_action_derives_native_condition source original _ _ _
    (p3.actions i (.inr (.inl t))) (p3.actionQuotient i (.inr (.inl t))) (p3.wholeAction i),
    fun r => original_qualified_restriction_derives_native_condition source original _ _
      (p3.restrictions i r) (p3.restrictionQuotient i r) (p3.restrictionLaw i r)⟩
  loop := fun t => original_qualified_action_derives_native_condition source original _ _ _
    (p3.actions i (.inr (.inr t))) (p3.actionQuotient i (.inr (.inr t))) (p3.wholeAction i)
  quotient := ⟨fun site => native_W_quotient_comparison_is_injective source original _ site,
    fun site image => native_W_quotient_covers_exact_original_profile_image source original _ site image,
    fun site e v alpha => original_alpha_preserves_whole_carrier_profile source original _ site _ _
      (family.alphaIncludes i site e v alpha)⟩
  roles := ⟨fun u =>
    let use := family.interfaceRole i u
    ⟨receiveOriginalRoleComparison source use.step (y.a1.values use.interface) use.graphs
      use.left use.right use.incidence (p3.interfaceRoles i u) use.persistence⟩,
    fun u =>
    let use := family.loopRole i u
    ⟨receiveOriginalLoopRoles source use.input use.residue use.result use.action use.ledgers
      (p3.loopRoles i u).1 (p3.loopRoles i u).2 use.persistence⟩,
    fun r u => ⟨receiveOriginalRestrictionRoles source _ _ (family.restrictionRole i r u)
      (p3.restrictionRoles i r u)⟩⟩

/-- Every declared native Sub use comes from one intrinsic index, one original
optional invocation and one ACTUAL original observer/use. Intrinsic Ksub still
quantifies all Index, including when this optional fibre is empty. -/
def OriginalNativeSubUseCode (family : OriginalP3SubcarrierFamily source arguments)
    (a : source.algebra.carriers.AlgebraIndex) :=
  Σ i : {i : family.inventory.Index // family.inventory.algebra i = a},
    Σ invocation : family.inventory.ProbeUse i.val,
      Σ role : LedgerRole, Σ observer : source.observers.Observer role,
        FormedSubObserver source (intrinsicInventoryInvokedFibre source family.inventory i.val invocation)
          role observer

def nativeIntrinsicSubDeclaration (family : OriginalP3SubcarrierFamily source arguments)
    (a : source.algebra.carriers.AlgebraIndex) (code : OriginalNativeSubUseCode source family a) :
    SubcarrierDeclaration (originalProtocol source) (originalAlgRef source) a := by
  rcases code with ⟨⟨i,same⟩,invocation,role,observer,use⟩
  cases same
  exact formedNativeSubDeclaration source
    (intrinsicInventoryInvokedFibre source family.inventory i invocation) use

theorem native_sub_invocation_uses_literal_intrinsic_members
    (family : OriginalP3SubcarrierFamily source arguments) (i : family.inventory.Index)
    (invocation : family.inventory.ProbeUse i) (role : LedgerRole)
    (observer : source.observers.Observer role)
    (use : FormedSubObserver source (intrinsicInventoryInvokedFibre source family.inventory i invocation)
      role observer)
    (site : SourceSite (programme (originalProtocol source)))
    (v : source.algebra.carriers.V (family.inventory.algebra i) site) :
    (nativeIntrinsicSubDeclaration source family (family.inventory.algebra i)
      ⟨⟨i,rfl⟩,invocation,role,observer,use⟩).member site v ↔
      ∃ w : (family.inventory.span i).V site, (family.inventory.span i).includeV site w = v := Iff.rfl

section SameOriginalSourceProjection
variable (g : SourceContext source.algebra.carriers)
  {Z : Type} {C : AbelianRefinement (SourceChargeSite (originalProtocol source) (originalAlgRef source) g)}
  {F : OriginalResidualCarriers (sourcePreparation g) Z}
  {full : OriginalFullV (sourcePreparation g) Z F}
  (base : OriginalSourceInventory (originalProtocol source) (originalAlgRef source) g (C := C) (full := full))
  (family : OriginalP3SubcarrierFamily source base.arguments)

/-- Receive the unchanged original OTHER feature operands; construct the Sub
family from the same intrinsic W inventory. Independent legacy Sub fields are
not used or identified by an agreement assumption. -/
def joinedNonActionInventory (a : source.algebra.carriers.AlgebraIndex) :
    NonActionInventory (originalProtocol source) (originalAlgRef source) g
      (full := full) a base.anomalySchema :=
  { base.remaining a with
    Sub := OriginalNativeSubUseCode source family a
    sub := nativeIntrinsicSubDeclaration source family a }

def joinedDeclarations (a : source.algebra.carriers.AlgebraIndex) :=
  sourceDeclarations (originalProtocol source) (originalAlgRef source) g a (base.arguments a)
    (joinedNonActionInventory source g base family a)

/-- ORIGINAL raw product-role incidence at the newly constructed complete
declaration family. This is a relation, not Kprod coverage, a selector, or a
finished target result. It is intentionally not copied from unrelated old
Sub declarations in base.ProductIncident. -/
def JoinedProductIncidence :=
  (sector : base.earlier.SectorLedger) → (product : base.earlier.ProductStatus sector) →
    (coupled : base.earlier.CoupledLedger sector) → (a : source.algebra.carriers.AlgebraIndex) →
      Feature (originalProtocol source) (originalAlgRef source) a g
        (joinedDeclarations source g base family a) →
      base.earlier.ProductRole sector product coupled → Type

def joinedNativeFullSource (incident : JoinedProductIncidence source g base family) :
    FullSource (originalProtocol source) (originalAlgRef source) g C full where
  earlier := base.earlier
  anomalySchema := base.anomalySchema
  declarations := joinedDeclarations source g base family
  ProductIncident := incident

variable (incident : JoinedProductIncidence source g base family)

abbrev nativeSourceModules := sourceModules (joinedNativeFullSource source g base family incident)

theorem declared_Sub_family_is_exact_original_use_fibre (a : source.algebra.carriers.AlgebraIndex) :
    ((joinedNativeFullSource source g base family incident).declarations a).Sub =
      OriginalNativeSubUseCode source family a := rfl

theorem every_declared_Sub_receives_same_intrinsic_five
    (p3 : OriginalP3SubcarrierQualified source original family)
    (a : source.algebra.carriers.AlgebraIndex)
    (code : ((joinedNativeFullSource source g base family incident).declarations a).Sub) :
    NativeFiveConditions source original family code.1.val :=
  original_qualified_p3_derives_native_five_conditions source original family p3 code.1.val

def imageKsub (b : ProductData (nativeSourceModules source g base family incident))
    (r : RepresentationData (nativeSourceModules source g base family incident)) : Prop :=
  r = projectRepresentation (nativeSourceModules source g base family incident) b ∧
    ∀ i : family.inventory.Index, family.inventory.algebra i = b.A.val →
      NativeFiveConditions source original family i

/-- The source-exact subcarrier receiving clause on its actual projection.
All other SR3 clauses and Kprod coverage remain separate obligations. -/
theorem original_subcarrier_clause_holds_on_same_source_image
    (p3 : OriginalP3SubcarrierQualified source original family)
    (b : ProductData (nativeSourceModules source g base family incident)) :
    imageKsub source original g base family incident b
      (projectRepresentation (nativeSourceModules source g base family incident) b) :=
  ⟨rfl,fun i _ => original_qualified_p3_derives_native_five_conditions source original family p3 i⟩

def bindOriginalSubcarrierQualification
    (other : OriginalQualifications (nativeSourceModules source g base family incident)) :
    OriginalQualifications (nativeSourceModules source g base family incident) where
  SR2 := other.SR2
  SR3 := fun clause r => match clause with
    | .subcarrier => imageKsub source original g base family incident r.parentProduct r
    | clause => other.SR3 clause r

theorem original_subcarrier_alias_receives_same_p3
    (other : OriginalQualifications (nativeSourceModules source g base family incident))
    (p3 : OriginalP3SubcarrierQualified source original family)
    (b : ProductData (nativeSourceModules source g base family incident)) :
    (bindOriginalSubcarrierQualification source original g base family incident other).SR3 .subcarrier
      (projectRepresentation (nativeSourceModules source g base family incident) b) :=
  original_subcarrier_clause_holds_on_same_source_image source original g base family incident p3 b

theorem subcarrier_receiving_does_not_admit_off_image
    (b : ProductData (nativeSourceModules source g base family incident))
    (r : RepresentationData (nativeSourceModules source g base family incident))
    (h : imageKsub source original g base family incident b r) :
    r = projectRepresentation (nativeSourceModules source g base family incident) b := h.1

end SameOriginalSourceProjection
end AASC.SMOriginalSubcarrierQualification

