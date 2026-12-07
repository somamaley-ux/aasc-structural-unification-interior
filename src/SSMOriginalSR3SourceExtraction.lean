import SSMOriginalSR3CarrierIncidence

/-! PSM6 Def4.3, Props4.5-4.6, sections5/10, Th15.1 and original SR3
Defs6.1/7.1/8.1: first source-extraction repair of held698/source001.

All queries are the EXISTING original source/refinement families; none is
supplied as a new per-column Query or a standing/separation certificate.
Per-feature assembly incidence retains the actual original A6 graph witness.
The canonical RedRep value is CONSTRUCTED by the original ResRef.normalizeRep.
The full RedRep view retains its original refinement and therefore supports
separate attained-feature readbacks through the same original methods.

The old opaque F.RedRep payload is preserved separately and is NOT identified
with this new canonical specialization. This file does not prove complete SR3
Def7.1 coverage, the remaining fifteen predicates, S3 qualification, Book/Sol,
RSM/OY, N2 or Stage5A. Original source authority/completeness/admission and
PSM6 refinement interpretation remain the original conditional inputs.
-/
namespace AASC.SMOriginalSR3SourceExtraction
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMContextAlgebraicReader
  AASC.SMOriginalSR3CarrierIncidence
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R) (x : AlgRefInput p) (g : SourceContext x.carriers)
  {Z : Type} {C : AbelianRefinement (SourceChargeSite p x g)}
  {F : OriginalResidualCarriers (sourcePreparation g) Z}
  {full : OriginalFullV (sourcePreparation g) Z F}
  (s : FullSource p x g C full) (a : x.carriers.AlgebraIndex)

/-- Actual state/carrier receipt, at the declared site and context. Pure carrier
and status uses do not need a successful application. -/
structure At (site : SourceSite (programme p))
    (ctx : ClassifiedContext k site.val.1 site.val.2) where
  original : R.E site.val.1 site.val.2
  value : x.carriers.V a site
  alpha : x.carriers.alpha a site original value
  carrier : x.carriers.CarrierAt a site
  receipt : x.carriers.carrierUse a site ctx original value alpha carrier

def At.subject {site : SourceSite (programme p)}
    {ctx : ClassifiedContext k site.val.1 site.val.2} (u : At p x a site ctx) :
    RepresentedUse x.carriers :=
  ⟨a,site,ctx,u.original,u.value,u.alpha,u.carrier,u.receipt⟩

structure CarrierOccurrence (site : SourceSite (programme p))
    (code : x.carriers.CarrierAt a site) where
  context : ClassifiedContext k site.val.1 site.val.2
  state : At p x a site context
  sameCarrier : state.carrier = code

structure OperationOccurrence (o : OperationDeclaration p x a) where
  input : At p x a o.input o.inputContext
  output : At p x a o.target o.outputContext
  native : OperationDeclaration.nativeGraph p x a o input.original output.original
  license : (OperationDeclaration.algebraic p x a o).License
  available : (OperationDeclaration.algebraic p x a o).domain license input.value

structure StatusOccurrence (o : OperationDeclaration p x a) where
  input : At p x a o.input o.inputContext
  status : p.Status o.role o.query
  native : OperationDeclaration.nativeStatus p x a o input.original status

inductive OperationUse (o : OperationDeclaration p x a) where
  | success : OperationOccurrence p x a o -> OperationUse o
  | status : StatusOccurrence p x a o -> OperationUse o

def OperationUse.Subject {o : OperationDeclaration p x a}
    (u : OperationUse p x a o) : Type :=
  match u with
  | .success _ => Bool
  | .status _ => Unit

def OperationUse.subject {o : OperationDeclaration p x a}
    (u : OperationUse p x a o) : OperationUse.Subject p x a u -> RepresentedUse x.carriers :=
  match u with
  | .success z => fun b =>
      match (b : Bool) with
      | true => At.subject p x a z.output
      | false => At.subject p x a z.input
  | .status z => fun _ => At.subject p x a z.input

structure JointOccurrence (j : JointDeclaration p x a) where
  factor : (i : j.Part) -> At p x a (j.factorSite i) (j.factorContext i)
  operation : OperationOccurrence p x a j.operation
  assembly : j.nativeAssembly (fun i => (factor i).original) operation.input.original
  assembled : j.algebraicAssembly.Domain (fun i => (factor i).value)

def JointOccurrence.Subject {j : JointDeclaration p x a}
    (_u : JointOccurrence p x a j) : Type := Sum j.Part Bool

def JointOccurrence.subject {j : JointDeclaration p x a}
    (u : JointOccurrence p x a j) : JointOccurrence.Subject p x a u -> RepresentedUse x.carriers
  | .inl i => At.subject p x a (u.factor i)
  | .inr b =>
      match (b : Bool) with
      | true => At.subject p x a u.operation.output
      | false => At.subject p x a u.operation.input

structure DualOccurrence (d : DualDeclaration p x a) where
  leftContext : ClassifiedContext k d.left.val.1 d.left.val.2
  rightContext : ClassifiedContext k d.right.val.1 d.right.val.2
  left : At p x a d.left leftContext
  right : At p x a d.right rightContext
  available : d.pairing.Domain (left.value,right.value)
  native : d.nativePairing left.original right.original
    (d.pairing.value (left.value,right.value) available)

structure BranchOccurrence (d : AsymmetricDeclaration p x a) where
  branch : d.Branch
  context : ClassifiedContext k d.parent.val.1 d.parent.val.2
  parent : At p x a d.parent context
  available : (d.sourceRestriction branch).Domain parent.value
  operation : OperationOccurrence p x a (d.branchOperation branch)
  restriction : operation.input.value = (d.sourceRestriction branch).value parent.value available

structure DirectionOccurrence (d : DimensionDeclaration p x a) where
  direction : d.Direction
  state : At p x a d.site (d.direction direction).context
  original : state.original = (d.direction direction).original
  value : state.value = (d.direction direction).realized

structure CopyOccurrence (d : MultiplicityDeclaration p (x.carriers.CarrierAt a)) where
  copy : d.Copy
  context : ClassifiedContext k (d.carrier copy).1.val.1 (d.carrier copy).1.val.2
  state : At p x a (d.carrier copy).1 context
  carrier : state.carrier = (d.carrier copy).2

structure ChargeOccurrence (d : ChargeDeclaration p x g a C) where
  operation : OperationOccurrence p x a (ChargeDeclaration.operation p x a g d)
  originalInput : operation.input.original = (ChargeOperand.primary p x g d.operand).2

variable {p x g s a}

/-- The occurrence fibre is dispatched from the actual feature constructor.
Nothing here asserts that every syntactic declaration has an occurrence. -/
def FeatureOccurrence (f : Feature p x a g (s.declarations a)) : Type :=
  match f with
  | .carrier site code => CarrierOccurrence p x a site code
  | .action n => OperationUse p x a ((s.declarations a).action n)
  | .subcarrier n => OperationOccurrence p x a ((s.declarations a).sub n).operation
  | .directSum n => JointOccurrence p x a ((s.declarations a).sum n).joint
  | .tensor n => JointOccurrence p x a ((s.declarations a).tensor n).joint
  | .dual n => DualOccurrence p x a ((s.declarations a).dual n)
  | .asymmetric n => BranchOccurrence p x a ((s.declarations a).asymmetric n)
  | .dimension n => DirectionOccurrence p x a ((s.declarations a).dimension n)
  | .multiplicity n => CopyOccurrence p x a ((s.declarations a).multiplicity n)
  | .charge n => ChargeOccurrence p x g a ((s.declarations a).charge n)
  | .anomaly n => (s.anomalySchema.Slot full.sourceZ ((s.declarations a).anomaly n).channel)
  | .residual _ => Unit
  | .vacuum _ => Unit
  | .deformation _ => Unit
  | .parameter _ => Unit

def SubjectIndex (f : Feature p x a g (s.declarations a)) (u : FeatureOccurrence f) : Type :=
  match f,u with
  | .carrier _ _,_ => Unit
  | .action _,z => OperationUse.Subject p x a z
  | .subcarrier _,_ => Bool
  | .directSum _,z => JointOccurrence.Subject p x a z
  | .tensor _,z => JointOccurrence.Subject p x a z
  | .dual _,_ => Bool
  | .asymmetric _,_ => Sum Unit Bool
  | .dimension _,_ => Unit
  | .multiplicity _,_ => Unit
  | .charge _,_ => Bool
  | .anomaly _,_ => Unit
  | .residual _,_ => Unit
  | .vacuum _,_ => Bool
  | .deformation _,_ => Bool
  | .parameter _,_ => Bool

def literalSubject (f : Feature p x a g (s.declarations a))
    (u : FeatureOccurrence f) : SubjectIndex f u -> RepresentedUse x.carriers :=
  match f,u with
  | .carrier _ _,z => fun _ => At.subject p x a z.state
  | .action _,z => OperationUse.subject p x a z
  | .subcarrier _,z => fun b =>
      match (b : Bool) with
      | true => At.subject p x a z.output
      | false => At.subject p x a z.input
  | .directSum _,z => JointOccurrence.subject p x a z
  | .tensor _,z => JointOccurrence.subject p x a z
  | .dual _,z => fun b =>
      match (b : Bool) with
      | true => At.subject p x a z.right
      | false => At.subject p x a z.left
  | .asymmetric _,z => fun i => match i with
      | .inl _ => At.subject p x a z.parent
      | .inr b =>
          match (b : Bool) with
          | true => At.subject p x a z.operation.output
          | false => At.subject p x a z.operation.input
  | .dimension _,z => fun _ => At.subject p x a z.state
  | .multiplicity _,z => fun _ => At.subject p x a z.state
  | .charge _,z => fun b =>
      match (b : Bool) with
      | true => At.subject p x a z.operation.output
      | false => At.subject p x a z.operation.input
  | .anomaly n,slot => fun _ =>
      (s.anomalySchema.contribution full.sourceZ ((s.declarations a).anomaly n).channel slot).represented
  | .residual n,_ => fun _ => ((s.declarations a).residual n).occurrence.representation
  | .vacuum n,_ => fun b =>
      match (b : Bool) with
      | true => ((s.declarations a).vacuum n).change.rightRepresentation
      | false => ((s.declarations a).vacuum n).change.leftRepresentation
  | .deformation n,_ => fun b =>
      match (b : Bool) with
      | true => ((s.declarations a).deformation n).comparison.right
      | false => ((s.declarations a).deformation n).comparison.left
  | .parameter n,_ => fun b =>
      match (b : Bool) with
      | true => ((s.declarations a).parameter n).change.rightRepresentation
      | false => ((s.declarations a).parameter n).change.leftRepresentation

structure Subject (s : FullSource p x g C full) (a : x.carriers.AlgebraIndex) where
  feature : Feature p x a g (s.declarations a)
  occurrence : FeatureOccurrence feature
  operand : SubjectIndex feature occurrence

def Subject.represented (u : Subject s a) : RepresentedUse x.carriers :=
  literalSubject u.feature u.occurrence u.operand

/-- Original per-feature assembly/extraction incidence. The actual A6 response
and its source Formation are retained, without choosing a total preimage.
No preservation equation, NF equality, or clause truth value occurs here. -/
structure FeatureAssembly (u : Subject s a) where
  occurrence : AASC.SMA6.Occurrence (nativeReduction g.raw)
  endpoint : occurrence.representation = u.represented

def featureSourceLedger {u : Subject s a} (z : FeatureAssembly u) :
    SourceLedger y.roles y.target := g.assemble z.occurrence.input.1 z.occurrence.input.2

def featureAssemblyRead {u : Subject s a} (z : FeatureAssembly u)
    (r : LedgerRole) (q : y.boundaryFamily.Query y.target r) :=
  y.boundaryFamily.read y.target (featureSourceLedger z) r q

/-- The representation component is extracted from the ACTUAL reduced source
datum, whose original representation is the literal source-use operand. -/
def featureRepresentation {u : Subject s a} (z : FeatureAssembly u) :
    RepresentedUse x.carriers := (reducedDatum (nativeReduction g.raw) z.occurrence).representation

theorem feature_assembly_representation_is_literal {u : Subject s a}
    (z : FeatureAssembly u) : featureRepresentation z = u.represented := z.endpoint

def nativeFeatureRead (u : Subject s a) (r : LedgerRole) (q : p.AD r) :=
  Quotient.mk (replyEq p r q) (read p u.represented.frame r q)

def algebraicFeatureRead (u : Subject s a) (r : LedgerRole) (q : p.AD r) :=
  Quotient.mk (replyEq p r q)
    (x.carriers.WV u.represented.algebra u.represented.site u.represented.context
      u.represented.realized r q)

theorem native_feature_reply_is_actual_original_read (u : Subject s a)
    (r : LedgerRole) (q : p.AD r) : nativeFeatureRead u r q = algebraicFeatureRead u r q := by
  apply Quotient.sound
  exact x.carriers.witnessLaw u.represented.algebra u.represented.site
    u.represented.context u.represented.original u.represented.realized
    u.represented.realization r q

/-- PSM6's original source-level RepNormal, not RefinedNormalForm and not a
selected charge/normal-form coordinate. Other original whole carriers remain
unchanged. This is a new explicit source specialization, not an equality with
the independently supplied opaque old F.RedRep. -/
def canonicalResidualCarriers : OriginalResidualCarriers (sourcePreparation g) Z where
  Unbr := F.Unbr
  RedRep := fun ref _ _ => ref.RepNormal
  RedCh := F.RedCh
  ResAnom := F.ResAnom

def canonicalFullV (old : OriginalFullV (sourcePreparation g) Z F) :
    OriginalFullV (sourcePreparation g) Z (canonicalResidualCarriers (g := g) (F := F)) where
  sourceZ := old.sourceZ
  unbr := old.unbr
  redRep := g.refinement.normalizeRep (candidate (sourcePreparation g)).val
    (candidate (sourcePreparation g)).property
  redCh := old.redCh
  resAnom := old.resAnom

def retainOldAndCanonical (old : OriginalFullV (sourcePreparation g) Z F) :=
  (old,canonicalFullV old)

def canonicalWholeRedRepView (old : OriginalFullV (sourcePreparation g) Z F) :=
  RedRep (canonicalFullV old)

theorem canonical_constructor_uses_original_normalizer
    (old : OriginalFullV (sourcePreparation g) Z F) :
    (canonicalFullV old).redRep =
      g.refinement.normalizeRep (candidate (sourcePreparation g)).val
        (candidate (sourcePreparation g)).property := rfl

theorem whole_view_retains_original_refinement
    (old : OriginalFullV (sourcePreparation g) Z F) :
    (canonicalWholeRedRepView old).2.2 = g.refinement := rfl

/-- The feature read is computed through the SAME whole view's original
normalization method at this actual attained/retained feature occurrence.
It does not equate the single global actual value with every feature value. -/
def wholeFeatureValue (old : OriginalFullV (sourcePreparation g) Z F)
    {u : Subject s a} (z : FeatureAssembly u)
    (retained : g.refinement.Retained (presentResidual (nativeReduction g.raw) z.occurrence)) :
    g.refinement.RepNormal :=
  (canonicalWholeRedRepView old).2.2.normalizeRep
    (presentResidual (nativeReduction g.raw) z.occurrence) retained

def wholeFeatureRead (old : OriginalFullV (sourcePreparation g) Z F)
    {u : Subject s a} (z : FeatureAssembly u)
    (retained : g.refinement.Retained (presentResidual (nativeReduction g.raw) z.occurrence))
    (q : g.refinement.RepProbe) :=
  Quotient.mk (g.refinement.repEq q)
    ((canonicalWholeRedRepView old).2.2.normalRepRead (wholeFeatureValue old z retained) q)

def originalFeatureRepRead (u : Subject s a) (q : g.refinement.RepProbe) :=
  Quotient.mk (g.refinement.repEq q) (g.refinement.sourceRepRead u.represented q)

theorem whole_RedRep_feature_readback
    (old : OriginalFullV (sourcePreparation g) Z F)
    {u : Subject s a} (z : FeatureAssembly u)
    (retained : g.refinement.Retained (presentResidual (nativeReduction g.raw) z.occurrence))
    (q : g.refinement.RepProbe) :
    wholeFeatureRead old z retained q = originalFeatureRepRead u q := by
  apply Quotient.sound
  change (g.refinement.repEq q).r
    (g.refinement.normalRepRead
      (g.refinement.normalizeRep (presentResidual (nativeReduction g.raw) z.occurrence) retained) q)
    (g.refinement.sourceRepRead u.represented q)
  rw [← z.endpoint]
  exact g.refinement.repReadback (presentResidual (nativeReduction g.raw) z.occurrence) retained q

def wholeFeatureClass (old : OriginalFullV (sourcePreparation g) Z F)
    {u : Subject s a} (z : FeatureAssembly u)
    (retained : g.refinement.Retained (presentResidual (nativeReduction g.raw) z.occurrence)) :=
  Quotient.mk g.refinement.repNormalEq (wholeFeatureValue old z retained)

theorem whole_RedRep_feature_exact
    (old : OriginalFullV (sourcePreparation g) Z F)
    {u v : Subject s a} (l : FeatureAssembly u) (r : FeatureAssembly v)
    (hl : g.refinement.Retained (presentResidual (nativeReduction g.raw) l.occurrence))
    (hr : g.refinement.Retained (presentResidual (nativeReduction g.raw) r.occurrence)) :
    wholeFeatureClass old l hl = wholeFeatureClass old r hr ↔
      ∀ q, (g.refinement.repEq q).r
        (g.refinement.sourceRepRead u.represented q)
        (g.refinement.sourceRepRead v.represented q) := by
  constructor
  · intro h
    have hnorm := @Quotient.exact _ g.refinement.repNormalEq _ _ h
    have hsource := (g.refinement.repExact
      (presentResidual (nativeReduction g.raw) l.occurrence)
      (presentResidual (nativeReduction g.raw) r.occurrence) hl hr).mp hnorm
    simpa only [presentResidual, reducedDatum, l.endpoint, r.endpoint] using hsource
  · intro h
    apply Quotient.sound
    apply (g.refinement.repExact
      (presentResidual (nativeReduction g.raw) l.occurrence)
      (presentResidual (nativeReduction g.raw) r.occurrence) hl hr).mpr
    simpa only [presentResidual, reducedDatum, l.endpoint, r.endpoint] using h

/-- Faithful vacuity regression: arbitrary labels/Unit tokens cannot create
standing when the FIXED original complete representation readings agree. -/
theorem indistinguishable_features_cannot_gain_standing
    (old : OriginalFullV (sourcePreparation g) Z F)
    {u v : Subject s a} (l : FeatureAssembly u) (r : FeatureAssembly v)
    (hl : g.refinement.Retained (presentResidual (nativeReduction g.raw) l.occurrence))
    (hr : g.refinement.Retained (presentResidual (nativeReduction g.raw) r.occurrence))
    (same : ∀ q, (g.refinement.repEq q).r
      (g.refinement.sourceRepRead u.represented q)
      (g.refinement.sourceRepRead v.represented q)) :
    wholeFeatureClass old l hl = wholeFeatureClass old r hr :=
  (whole_RedRep_feature_exact old l r hl hr).mpr same

/-- A real original query cannot be hidden by replacing it with a newly empty
query mask. No assertion that the original family is nonempty is added. -/
theorem original_probe_difference_cannot_be_erased
    (old : OriginalFullV (sourcePreparation g) Z F)
    {u v : Subject s a} (l : FeatureAssembly u) (r : FeatureAssembly v)
    (hl : g.refinement.Retained (presentResidual (nativeReduction g.raw) l.occurrence))
    (hr : g.refinement.Retained (presentResidual (nativeReduction g.raw) r.occurrence))
    (q : g.refinement.RepProbe)
    (different : ¬ (g.refinement.repEq q).r
      (g.refinement.sourceRepRead u.represented q)
      (g.refinement.sourceRepRead v.represented q)) :
    wholeFeatureClass old l hl ≠ wholeFeatureClass old r hr := by
  intro same
  exact different ((whole_RedRep_feature_exact old l r hl hr).mp same q)

/-- All actual original choice receipts are retained. There is no newly chosen
Domain mask. Original A5 admission and the actual retention remain explicit. -/
theorem every_original_choice_preserves_canonical_representation
    (old : OriginalFullV (sourcePreparation g) Z F)
    (sourceAdmission : OriginalAssemblyStanding y g.assemble)
    (c : SourceChoiceChange (nativeReduction g.raw))
    (hl : g.refinement.Retained
      (presentResidual (nativeReduction g.raw) (leftOccurrence c.probe))) :
    Quotient.mk g.refinement.repNormalEq
      ((canonicalWholeRedRepView old).2.2.normalizeRep
        (presentResidual (nativeReduction g.raw) (leftOccurrence c.probe)) hl) =
    Quotient.mk g.refinement.repNormalEq
      ((canonicalWholeRedRepView old).2.2.normalizeRep
        (presentResidual (nativeReduction g.raw) (rightOccurrence c.probe))
        ((g.refinement.retainedChoiceInvariant c).mp hl)) := by
  apply Quotient.sound
  apply normalized_representation_respects_original
    (nativeReduction g.raw) g.schema g.refinement
    ⟨presentResidual (nativeReduction g.raw) (leftOccurrence c.probe),hl⟩
    ⟨presentResidual (nativeReduction g.raw) (rightOccurrence c.probe),
      (g.refinement.retainedChoiceInvariant c).mp hl⟩
  exact (residual_normal_form_exact (nativeReduction g.raw) g.schema _ _).mp
    (original_source_choices_add_no_residual_standing (nativeReduction g.raw) g.schema
      (constructAdmissibleReduction (nativeReduction g.raw) g.schema g.laws) sourceAdmission c)

/-- Rebind the source's literal inventory to the CONSTRUCTED canonical V.
No separately qualified point is identified or its qualification transferred. -/
def canonicalSource (s : FullSource p x g C full) :
    FullSource p x g C (canonicalFullV full) where
  earlier := s.earlier
  anomalySchema := s.anomalySchema
  declarations := s.declarations
  ProductIncident := s.ProductIncident

theorem canonical_source_keeps_original_Z
    (old : OriginalFullV (sourcePreparation g) Z F) :
    (canonicalFullV old).sourceZ = old.sourceZ := rfl

theorem canonical_source_keeps_actual_feature_inventory
    (s : FullSource p x g C full) (a : x.carriers.AlgebraIndex) :
    (canonicalSource s).declarations a = s.declarations a := rfl

theorem original_opaque_payload_is_preserved
    (old : OriginalFullV (sourcePreparation g) Z F) :
    (retainOldAndCanonical old).1.redRep = old.redRep := rfl

end AASC.SMOriginalSR3SourceExtraction

