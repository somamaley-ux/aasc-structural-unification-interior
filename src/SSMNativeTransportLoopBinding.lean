import SSMNativeTransitionBinding

/-! Actual original PSM3 transport/loop receiving,Eq4/Eq5.
Only these two source-use constructors occur. The transport target carrier is
present only with its original used-site incidence; no all-target existence is
postulated. Loop retains the actual original Omega witness and fixes U/pi,but
its original target reader context is NOT forced equal to its input context.
Original licensed algebraic operation/domain/witness laws remain conditional
inputs. Whole native replies and attained target normal forms are derived.
No native selector,alpha inverse,bare-NF action,universal residual occupancy,
new physical authority or full PSM3/PSM6/Mraw/root conclusion is constructed. -/
namespace AASC.SMNativeTransportLoopBinding
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMContextAlgebraicReader
  AASC.SMNativeTransitionBinding
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R) (G : NativeFamily (programme p))
  {b : BaselineTypes y} {s : VacuumSchema y b} {v : VacuumContext s}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  (n : SourceInputs G b s v assemble) (x : Source p G n)

/-- Actual original operands,not an arbitrary action callback or grammar.
Transport retains every original interface/continuation/comparison support
field of c. Loop retains loop,residue and isOriginalOmega of w. -/
inductive OriginalUse {I : Type} {D : I} {y : OriginalYD I D}
    {k : OriginalParticleInputs y} {R : ResponseGraphs k}
    (p : Protocol R) (G : NativeFamily (programme p))
    {b : BaselineTypes y} {s : VacuumSchema y b} {v : VacuumContext s}
    {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
    (n : SourceInputs G b s v assemble) (x : Source p G n) : Type where
  | transport (c : TransportCall y (outputSite p G n x).val.1)
      (pj : k.ParticleClass c.target)
      (used : ∃ f : Formation y, UsedSite (programme p f) ⟨c.target,pj⟩) : OriginalUse p G n x
  | loop (w : A3StandingResidue y (outputSite p G n x).val.1) : OriginalUse p G n x

def targetSite (use : OriginalUse p G n x) : SourceSite (programme p) :=
  match use with
  | .transport c pj used => ⟨⟨c.target,pj⟩,used⟩
  | .loop _ => outputSite p G n x

def nativeCall (use : OriginalUse p G n x) :
    Call R.OriginalTest (outputSite p G n x).val.1 (outputSite p G n x).val.2
      x.1.representation.entry.result.context (targetSite p G n x use).val.1
      (targetSite p G n x use).val.2 :=
  match use with
  | .transport c pj _ => .transport c pj
  | .loop w => .loop w

theorem transport_graph_is_original
    (c : TransportCall y (outputSite p G n x).val.1) (pj : k.ParticleClass c.target)
    (used : ∃ f : Formation y, UsedSite (programme p f) ⟨c.target,pj⟩)
    (eout : R.E c.target pj) :
    actionGraph R (nativeCall p G n x (.transport c pj used))
      x.1.representation.entry.result.response eout =
    R.ActTransport (outputSite p G n x).val.2 x.1.representation.entry.result.context
      c pj x.1.representation.entry.result.response eout := rfl

theorem loop_graph_is_original (w : A3StandingResidue y (outputSite p G n x).val.1)
    (eout : R.E (outputSite p G n x).val.1 (outputSite p G n x).val.2) :
    actionGraph R (nativeCall p G n x (.loop w))
      x.1.representation.entry.result.response eout =
    R.ActOmega (outputSite p G n x).val.2 x.1.representation.entry.result.context
      w x.1.representation.entry.result.response eout := rfl

variable (use : OriginalUse p G n x)
  (ctx : ClassifiedContext k (targetSite p G n x use).val.1 (targetSite p G n x use).val.2)
  (reader : OriginalReader p G x.1.representation.algebra (targetSite p G n x use) ctx)

/-- Original D-rho or holonomy-rho and the corresponding original Eq4/Eq5
witness/domain law. No finished normal-form matching field occurs. Physical
licensing/full-family source interpretation is received,not certified by Type. -/
structure OperationData where
  algebraicDomain : G.V x.1.representation.algebra (outputSite p G n x) → Prop
  algebraicAction : (u : G.V x.1.representation.algebra (outputSite p G n x)) →
    algebraicDomain u → G.V x.1.representation.algebra (targetSite p G n x use)
  domainComparison : ∀ e u, G.alpha x.1.representation.algebra (outputSite p G n x) e u →
    (algebraicDomain u ↔ Nonempty (Σ eout : R.E (targetSite p G n x use).val.1
      (targetSite p G n x use).val.2, actionGraph R (nativeCall p G n x use) e eout))
  postWitness : ∀ e u, G.alpha x.1.representation.algebra (outputSite p G n x) e u →
    ∀ hu eout, actionGraph R (nativeCall p G n x use) e eout → ∀ r q,
      (replyEq p r q).r (read p (targetFrame p (targetSite p G n x use) ctx eout) r q)
        (reader.read (algebraicAction u hu) r q)

variable {p G n x use ctx reader} (op : OperationData p G n x use ctx reader)

abbrev NativeReceipt (eout : R.E (targetSite p G n x use).val.1
    (targetSite p G n x use).val.2) :=
  actionGraph R (nativeCall p G n x use) x.1.representation.entry.result.response eout

def postResponse : AASC.SMContextActionDescent.PartialReply
    (AASC.SMContextActionDescent.ResponseRecord p) where
  domain := op.algebraicDomain x.1.representation.outputRealized
  value := fun h r q => Quotient.mk (replyEq p r q)
    (reader.read (op.algebraicAction x.1.representation.outputRealized h) r q)

theorem original_native_readback
    (h : op.algebraicDomain x.1.representation.outputRealized)
    (eout : R.E (targetSite p G n x use).val.1 (targetSite p G n x use).val.2)
    (w : NativeReceipt (p := p) (G := G) (n := n) (x := x) (use := use) eout) :
    AASC.SMContextActionDescent.sourceRecord p (targetFrame p (targetSite p G n x use) ctx eout) =
      (postResponse op).value h :=
  funext (fun r => funext (fun q => Quotient.sound
    (op.postWitness _ _ x.1.representation.outputRealization h eout w r q)))

theorem original_domain_is_exact :
    (postResponse op).domain ↔ Nonempty (Σ eout : R.E (targetSite p G n x use).val.1
      (targetSite p G n x use).val.2,
      NativeReceipt (p := p) (G := G) (n := n) (x := x) (use := use) eout) :=
  op.domainComparison _ _ x.1.representation.outputRealization

theorem response_graph_is_exact_native_image
    (record : AASC.SMContextActionDescent.ResponseRecord p) :
    (∃ h : (postResponse op).domain, (postResponse op).value h = record) ↔
    Nonempty (Σ eout : R.E (targetSite p G n x use).val.1 (targetSite p G n x use).val.2,
      NativeReceipt (p := p) (G := G) (n := n) (x := x) (use := use) eout ×
      PLift (AASC.SMContextActionDescent.sourceRecord p
        (targetFrame p (targetSite p G n x use) ctx eout) = record)) := by
  constructor
  · rintro ⟨h,heq⟩
    obtain ⟨eout,w⟩ := (original_domain_is_exact op).mp h
    exact ⟨eout,w,⟨(original_native_readback op h eout w).trans heq⟩⟩
  · rintro ⟨eout,w,heq⟩
    have h := (original_domain_is_exact op).mpr ⟨eout,w⟩
    exact ⟨h,(original_native_readback op h eout w).symm.trans heq.down⟩

/-- Only the attained residual subimage. All original native outputs still
occur in the domain law above,not only these retained source targets. -/
structure TargetReceipt where
  source : Source p G n
  response : R.E (targetSite p G n x use).val.1 (targetSite p G n x use).val.2
  incidence : outputFrame p G source.1.representation =
    targetFrame p (targetSite p G n x use) ctx response
  action : NativeReceipt (p := p) (G := G) (n := n) (x := x) (use := use) response

variable (t : TargetReceipt (p := p) (G := G) (n := n) (x := x) (use := use) (ctx := ctx))

def targetFibre : AASC.SMNativeRepresentationBinding.SourceFibre p G n
    ⟨(targetSite p G n x use).val.1,(targetSite p G n x use).val.2,ctx⟩ :=
  ⟨t.source,congrArg (fun f : SourceFrame R => frameKey f) t.incidence⟩

theorem target_fibre_keeps_whole_occurrence :
    (targetFibre t).val.2.val = t.source.2.val := rfl

theorem target_normal_reader_is_original_action
    (h : op.algebraicDomain x.1.representation.outputRealized) (r : LedgerRole) (q : p.AD r) :
    AASC.SMNativeRepresentationBinding.normalRepRead p G n _ r q
      (AASC.SMNativeRepresentationBinding.normalizeRep p G n _ (targetFibre t)) =
        (postResponse op).value h r q := by
  change Quotient.mk (replyEq p r q) (read p (outputFrame p G t.source.1.representation) r q) = _
  have hf := congrArg (fun f : SourceFrame R =>
    Quotient.mk (replyEq p r q) (read p f r q)) t.incidence
  exact hf.trans (congrArg (fun z : AASC.SMContextActionDescent.ResponseRecord p => z r q)
    (original_native_readback op h t.response t.action))

include t in
theorem actual_target_in_original_domain : (postResponse op).domain :=
  (original_domain_is_exact op).mpr ⟨t.response,t.action⟩

include op in
theorem same_call_targets_have_same_representation
    (u : TargetReceipt (p := p) (G := G) (n := n) (x := x) (use := use) (ctx := ctx)) :
    AASC.SMNativeRepresentationBinding.normalizeRep p G n _ (targetFibre t) =
      AASC.SMNativeRepresentationBinding.normalizeRep p G n _ (targetFibre u) := by
  apply (AASC.SMNativeRepresentationBinding.representation_normal_form_exact p G n _ _ _).mpr
  intro r q
  have h := actual_target_in_original_domain op t
  exact (target_normal_reader_is_original_action op t h r q).trans
    (target_normal_reader_is_original_action op u h r q).symm

section Transport
variable {c : TransportCall y (outputSite p G n x).val.1}
  {pj : k.ParticleClass c.target}
  {used : ∃ f : Formation y, UsedSite (programme p f) ⟨c.target,pj⟩}
  {transportCtx : ClassifiedContext k c.target pj}
  {transportReader : OriginalReader p G x.1.representation.algebra
    (targetSite p G n x (.transport c pj used)) transportCtx}
  (transportOp : OperationData p G n x (.transport c pj used) transportCtx transportReader)

theorem transport_original_readback
    (h : transportOp.algebraicDomain x.1.representation.outputRealized)
    (eout : R.E c.target pj)
    (w : R.ActTransport (outputSite p G n x).val.2 x.1.representation.entry.result.context
      c pj x.1.representation.entry.result.response eout) :
    AASC.SMContextActionDescent.sourceRecord p
      (targetFrame p (targetSite p G n x (.transport c pj used)) transportCtx eout) =
      (postResponse transportOp).value h := original_native_readback transportOp h eout w

theorem transport_target_reader
    (receipt : TargetReceipt (p := p) (G := G) (n := n) (x := x)
      (use := .transport c pj used) (ctx := transportCtx))
    (h : transportOp.algebraicDomain x.1.representation.outputRealized) (r : LedgerRole) (q : p.AD r) :
    AASC.SMNativeRepresentationBinding.normalRepRead p G n _ r q
      (AASC.SMNativeRepresentationBinding.normalizeRep p G n _ (targetFibre receipt)) =
        (postResponse transportOp).value h r q :=
  target_normal_reader_is_original_action transportOp receipt h r q
end Transport

section Loop
variable {omega : A3StandingResidue y (outputSite p G n x).val.1}
  {loopCtx : ClassifiedContext k (outputSite p G n x).val.1 (outputSite p G n x).val.2}
  {loopReader : OriginalReader p G x.1.representation.algebra
    (targetSite p G n x (.loop omega)) loopCtx}
  (loopOp : OperationData p G n x (.loop omega) loopCtx loopReader)

theorem loop_original_readback
    (h : loopOp.algebraicDomain x.1.representation.outputRealized)
    (eout : R.E (outputSite p G n x).val.1 (outputSite p G n x).val.2)
    (w : R.ActOmega (outputSite p G n x).val.2 x.1.representation.entry.result.context
      omega x.1.representation.entry.result.response eout) :
    AASC.SMContextActionDescent.sourceRecord p
      (targetFrame p (targetSite p G n x (.loop omega)) loopCtx eout) =
      (postResponse loopOp).value h := original_native_readback loopOp h eout w

theorem loop_target_reader
    (receipt : TargetReceipt (p := p) (G := G) (n := n) (x := x)
      (use := .loop omega) (ctx := loopCtx))
    (h : loopOp.algebraicDomain x.1.representation.outputRealized) (r : LedgerRole) (q : p.AD r) :
    AASC.SMNativeRepresentationBinding.normalRepRead p G n _ r q
      (AASC.SMNativeRepresentationBinding.normalizeRep p G n _ (targetFibre receipt)) =
        (postResponse loopOp).value h r q :=
  target_normal_reader_is_original_action loopOp receipt h r q
end Loop

end AASC.SMNativeTransportLoopBinding
