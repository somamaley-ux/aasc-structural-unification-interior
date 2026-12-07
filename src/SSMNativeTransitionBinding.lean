import SSMNativeRepresentationBinding

/-! Original licensed PSM3 transition receiving at an ACTUAL residual output.
619's formation-input sites are not assumed to cover these output contexts.
The original partial rho, same-call domain comparison and pointwise Eq3 witness
law remain explicit conditional source inputs. We calculate their response value
on the actual output alpha, then bind its full original reply to an attained629
representation target. Native outputs remain relational. No output selector,
alpha inverse, unconditional residual occupancy or action on bare reply NF is
constructed. Target NativeRep algebra need not equal the source rho algebra.
This is the licensed transition slice, not full PSM3/PSM6 authority or Mraw. -/
namespace AASC.SMNativeTransitionBinding
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMContextAlgebraicReader
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R) (G : NativeFamily (programme p))
  {b : BaselineTypes y} {s : VacuumSchema y b} {v : VacuumContext s}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  (n : SourceInputs G b s v assemble)

abbrev Source := ResidualImage (reduction G n)

def outputSite (x : Source p G n) : SourceSite (programme p) :=
  embedSite (programme p) x.1.representation.formation (resultSite x.1.representation.entry)

def outputUse (x : Source p G n) := outputAttainment p G x.1.representation

theorem output_use_keeps_original_alpha (x : Source p G n) :
    (outputUse p G n x).witness = x.1.representation.outputRealization := rfl

def frameKey (f : SourceFrame R) : AASC.SMNativeRepresentationBinding.ContextKey k :=
  ⟨f.region,f.particle,f.context⟩

variable (x : Source p G n) (target : SourceSite (programme p))
  (ctx : ClassifiedContext k target.val.1 target.val.2)

def targetFrame (e : R.E target.val.1 target.val.2) : SourceFrame R :=
  ⟨target.val.1,target.val.2,ctx,e⟩

variable (p0 : y.a1.Presentation (outputSite p G n x).val.1)
  (q0 : y.a1.Presentation target.val.1)
  (g : A1SourceArrow y.a1 (outputSite p G n x).val.1 target.val.1 p0 q0)

def nativeCall : Call R.OriginalTest (outputSite p G n x).val.1
    (outputSite p G n x).val.2 x.1.representation.entry.result.context
    target.val.1 target.val.2 := .transition p0 q0 g

variable (reader : OriginalReader p G x.1.representation.algebra target ctx)

/-- ORIGINAL licensed operation data,not a desired NF equality or selected
native output. Its physical licensing/full-family interpretation is conditional.
The domain law ranges over the original native graph,not the residual subimage. -/
structure TransitionData where
  rhoDomain : G.V x.1.representation.algebra (outputSite p G n x) → Prop
  rho : (u : G.V x.1.representation.algebra (outputSite p G n x)) →
    rhoDomain u → G.V x.1.representation.algebra target
  domainComparison : ∀ e u, G.alpha x.1.representation.algebra (outputSite p G n x) e u →
    (rhoDomain u ↔ Nonempty (Σ eout : R.E target.val.1 target.val.2,
      actionGraph R (nativeCall p G n x target p0 q0 g) e eout))
  postWitness : ∀ e u, G.alpha x.1.representation.algebra (outputSite p G n x) e u →
    ∀ hu eout, actionGraph R (nativeCall p G n x target p0 q0 g) e eout → ∀ r q,
      (replyEq p r q).r (read p (targetFrame p target ctx eout) r q)
        (reader.read (rho u hu) r q)

variable {p G n x target ctx p0 q0 g reader}
  (op : TransitionData p G n x target ctx p0 q0 g reader)

abbrev NativeReceipt (eout : R.E target.val.1 target.val.2) :=
  actionGraph R (nativeCall p G n x target p0 q0 g) x.1.representation.entry.result.response eout

/-- Partial response computed from the original rho at the actual output alpha.
Request absence is not a failure classifier or a zero value. -/
def postResponse : AASC.SMContextActionDescent.PartialReply
    (AASC.SMContextActionDescent.ResponseRecord p) where
  domain := op.rhoDomain x.1.representation.outputRealized
  value := fun h r q => Quotient.mk (replyEq p r q)
    (reader.read (op.rho x.1.representation.outputRealized h) r q)

theorem original_native_readback
    (h : op.rhoDomain x.1.representation.outputRealized)
    (eout : R.E target.val.1 target.val.2)
    (w : NativeReceipt (p := p) (G := G) (n := n) (x := x) (target := target)
      (p0 := p0) (q0 := q0) (g := g) eout) :
    AASC.SMContextActionDescent.sourceRecord p (targetFrame p target ctx eout) =
      (postResponse op).value h :=
  funext (fun r => funext (fun q => Quotient.sound
    (op.postWitness _ _ x.1.representation.outputRealization h eout w r q)))

theorem original_domain_is_exact :
    (postResponse op).domain ↔ Nonempty (Σ eout : R.E target.val.1 target.val.2,
      NativeReceipt (p := p) (G := G) (n := n) (x := x) (target := target)
        (p0 := p0) (q0 := q0) (g := g) eout) :=
  op.domainComparison _ _ x.1.representation.outputRealization

theorem response_graph_is_exact_native_image
    (record : AASC.SMContextActionDescent.ResponseRecord p) :
    (∃ h : (postResponse op).domain, (postResponse op).value h = record) ↔
    Nonempty (Σ eout : R.E target.val.1 target.val.2,
      NativeReceipt (p := p) (G := G) (n := n) (x := x) (target := target)
        (p0 := p0) (q0 := q0) (g := g) eout ×
      PLift (AASC.SMContextActionDescent.sourceRecord p (targetFrame p target ctx eout) = record)) := by
  constructor
  · rintro ⟨h,heq⟩
    obtain ⟨eout,w⟩ := (original_domain_is_exact op).mp h
    exact ⟨eout,w,⟨(original_native_readback op h eout w).trans heq⟩⟩
  · rintro ⟨eout,w,heq⟩
    have h := (original_domain_is_exact op).mpr ⟨eout,w⟩
    exact ⟨h,(original_native_readback op h eout w).symm.trans heq.down⟩

/-- Retained ORIGINAL attained target/source incidence and action receipt.
This does not assert every native graph output lies in the residual source image. -/
structure TargetReceipt where
  source : Source p G n
  response : R.E target.val.1 target.val.2
  incidence : outputFrame p G source.1.representation = targetFrame p target ctx response
  action : NativeReceipt (p := p) (G := G) (n := n) (x := x) (target := target)
    (p0 := p0) (q0 := q0) (g := g) response

variable (t : TargetReceipt (p := p) (G := G) (n := n) (x := x) (target := target)
  (ctx := ctx) (p0 := p0) (q0 := q0) (g := g))

def targetFibre : AASC.SMNativeRepresentationBinding.SourceFibre p G n
    ⟨target.val.1,target.val.2,ctx⟩ :=
  ⟨t.source,congrArg (fun f : SourceFrame R => frameKey f) t.incidence⟩

theorem target_fibre_keeps_whole_occurrence :
    (targetFibre t).val.2.val = t.source.2.val := rfl

theorem target_normal_reader_is_original_rho
    (h : op.rhoDomain x.1.representation.outputRealized) (r : LedgerRole) (q : p.AD r) :
    AASC.SMNativeRepresentationBinding.normalRepRead p G n
      ⟨target.val.1,target.val.2,ctx⟩ r q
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
    (u : TargetReceipt (p := p) (G := G) (n := n) (x := x) (target := target)
      (ctx := ctx) (p0 := p0) (q0 := q0) (g := g)) :
    AASC.SMNativeRepresentationBinding.normalizeRep p G n _ (targetFibre t) =
      AASC.SMNativeRepresentationBinding.normalizeRep p G n _ (targetFibre u) := by
  apply (AASC.SMNativeRepresentationBinding.representation_normal_form_exact p G n _ _ _).mpr
  intro r q
  have h := actual_target_in_original_domain op t
  exact (target_normal_reader_is_original_rho op t h r q).trans
    (target_normal_reader_is_original_rho op u h r q).symm

/-- An actual residual target constructs the above receipt at its own intrinsic
site/context when its original native action witness is supplied. No source
coverage theorem,raw representative choice or algebra-identity field is needed. -/
def receiveActualTarget (p : Protocol R) (G : NativeFamily (programme p))
    (n : SourceInputs G b s v assemble) (x z : Source p G n)
    (p0 : y.a1.Presentation (outputSite p G n x).val.1)
    (q0 : y.a1.Presentation (outputSite p G n z).val.1)
    (g : A1SourceArrow y.a1 (outputSite p G n x).val.1 (outputSite p G n z).val.1 p0 q0)
    (w : actionGraph R (nativeCall p G n x (outputSite p G n z) p0 q0 g)
      x.1.representation.entry.result.response z.1.representation.entry.result.response) :
    TargetReceipt (p := p) (G := G) (n := n) (x := x) (target := outputSite p G n z)
      (ctx := z.1.representation.entry.result.context) (p0 := p0) (q0 := q0) (g := g) :=
  ⟨z,z.1.representation.entry.result.response,rfl,w⟩

theorem received_target_keeps_original_native_witness (p : Protocol R)
    (G : NativeFamily (programme p)) (n : SourceInputs G b s v assemble)
    (x z : Source p G n)
    (p0 : y.a1.Presentation (outputSite p G n x).val.1)
    (q0 : y.a1.Presentation (outputSite p G n z).val.1)
    (g : A1SourceArrow y.a1 (outputSite p G n x).val.1 (outputSite p G n z).val.1 p0 q0)
    (w : actionGraph R (nativeCall p G n x (outputSite p G n z) p0 q0 g)
      x.1.representation.entry.result.response z.1.representation.entry.result.response) :
    (receiveActualTarget p G n x z p0 q0 g w).action = w := rfl

end AASC.SMNativeTransitionBinding
