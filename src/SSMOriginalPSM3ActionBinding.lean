import SSMNativeTransportLoopBinding

/-! Original SAME-source PSM3 action-module receiving, not action existence.
PSM3 Def4.2/Th13.1 supply the licensed AlgRef component data conditionally.
Only their transition/transport/loop slice is received here. Its carrier/alpha
family is owned by the received module and used literally by all receivers.
Raw partial operations, actual original use licences and independent WV readers
precede the original per-probe admissibility laws. No completed quotient action,
response-signature comparison, RSM/SM output or source-survival field is input.
The new binding installs those original operations in619/630/631; it does not
derive physical authority, full AlgRef existence or a fixed SM representation.
Empty licence fibres do not classify a failure. Native graphs stay relational.
-/
namespace AASC.SMOriginalPSM3ActionBinding
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMContextAlgebraicReader
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R)

/-- Exactly the original three action uses. The indices retain actual local
sites and transport target incidence; no freely named operation is inserted. -/
inductive OriginalUse (p : Protocol R) (input : SourceSite (programme p)) :
    SourceSite (programme p) → Type where
  | transition {target : SourceSite (programme p)}
      (left : y.a1.Presentation input.val.1)
      (right : y.a1.Presentation target.val.1)
      (arrow : A1SourceArrow y.a1 input.val.1 target.val.1 left right) :
      OriginalUse p input target
  | transport (call : TransportCall y input.val.1)
      (particle : k.ParticleClass call.target)
      (used : ∃ f : Formation y, UsedSite (programme p f) ⟨call.target,particle⟩) :
      OriginalUse p input ⟨⟨call.target,particle⟩,used⟩
  | loop (residue : A3StandingResidue y input.val.1) : OriginalUse p input input

def nativeCall {input target : SourceSite (programme p)}
    (ctx : ClassifiedContext k input.val.1 input.val.2)
    (use : OriginalUse p input target) :
    Call R.OriginalTest input.val.1 input.val.2 ctx target.val.1 target.val.2 :=
  match use with
  | .transition left right arrow => .transition left right arrow
  | .transport call particle _ => .transport call particle
  | .loop residue => .loop residue

/-- Raw original operation component, with a possibly empty licence fibre.
The independent WV does not take a source preimage. -/
structure RawOperation (G : NativeFamily (programme p)) (a : G.Algebra)
    (input target : SourceSite (programme p)) where
  License : Type
  domain : License → G.V a input → Prop
  action : (license : License) → (value : G.V a input) →
    domain license value → G.V a target
  WV : License → AlgebraicRead p G a target

structure RawActions (G : NativeFamily (programme p)) where
  operation : (a : G.Algebra) → (input : SourceSite (programme p)) →
    (ctx : ClassifiedContext k input.val.1 input.val.2) →
    (target : SourceSite (programme p)) → OriginalUse p input target →
    (outCtx : ClassifiedContext k target.val.1 target.val.2) →
    RawOperation p G a input target

/-- Original conditional Th5.2 and Eq3/4/5 component laws, at the SAME
native call. These are received source laws, not newly derived physics.
Only actual alpha attainments are tested. No literal output-alpha lift occurs. -/
structure Admissible (G : NativeFamily (programme p)) (raw : RawActions p G) : Prop where
  reader : ∀ a input ctx target use outCtx
    (license : (raw.operation a input ctx target use outCtx).License) e value,
    G.alpha a target e value → ∀ r q,
      (replyEq p r q).r (read p ⟨target.val.1,target.val.2,outCtx,e⟩ r q)
        ((raw.operation a input ctx target use outCtx).WV license value r q)
  domain : ∀ a input ctx target use outCtx
    (license : (raw.operation a input ctx target use outCtx).License) e value,
    G.alpha a input e value →
    ((raw.operation a input ctx target use outCtx).domain license value ↔
      Nonempty (Σ result : R.E target.val.1 target.val.2,
        actionGraph R (nativeCall p ctx use) e result))
  witness : ∀ a input ctx target use outCtx
    (license : (raw.operation a input ctx target use outCtx).License) e value,
    G.alpha a input e value →
    ∀ available result, actionGraph R (nativeCall p ctx use) e result → ∀ r q,
      (replyEq p r q).r (read p ⟨target.val.1,target.val.2,outCtx,result⟩ r q)
        ((raw.operation a input ctx target use outCtx).WV license
          ((raw.operation a input ctx target use outCtx).action license value available) r q)

/-- The received original AlgRef ACTION SLICE owns its carrier projection.
Other original AlgRef clauses/source authority remain outside this type.
Later original n/q data must be formed on this literal carrier. -/
structure ReceivedModule where
  carrier : NativeFamily (programme p)
  raw : RawActions p carrier
  originalLaws : Admissible p carrier raw

variable (m : ReceivedModule p)

def originalReader (a : m.carrier.Algebra) (input : SourceSite (programme p))
    (ctx : ClassifiedContext k input.val.1 input.val.2)
    (target : SourceSite (programme p)) (use : OriginalUse p input target)
    (outCtx : ClassifiedContext k target.val.1 target.val.2)
    (license : (m.raw.operation a input ctx target use outCtx).License) :
    OriginalReader p m.carrier a target outCtx where
  read := (m.raw.operation a input ctx target use outCtx).WV license
  preserves := m.originalLaws.reader a input ctx target use outCtx license

section InputTransition
variable {f0 f1 : Formation y} (i : ParticleIndex k f0) (j : ParticleIndex k f1)
  (a : m.carrier.Algebra)
  (g : A1SourceArrow y.a1 (localDomain i) (localDomain j)
    (f0.2.presentation i.1) (f1.2.presentation j.1))

def inputUse : OriginalUse p
    (embedSite (programme p) f0 (inputSite (programme p f0) i))
    (embedSite (programme p) f1 (inputSite (programme p f1) j)) :=
  .transition (f0.2.presentation i.1) (f1.2.presentation j.1) g

abbrev InputOperation := m.raw.operation a
  (embedSite (programme p) f0 (inputSite (programme p f0) i)) (actualOrigin i)
  (embedSite (programme p) f1 (inputSite (programme p f1) j)) (inputUse p i j g) (actualOrigin j)

variable (license : (InputOperation p m i j a g).License)

def inputReader := originalReader p m a _ (actualOrigin i) _
  (inputUse p i j g) (actualOrigin j) license

def receiveInput : AASC.SMContextActionDescent.TransitionData p m.carrier i j a
    (inputReader p m i j a g license) g where
  rhoDomain := (InputOperation p m i j a g).domain license
  rho := (InputOperation p m i j a g).action license
  domainComparison := m.originalLaws.domain a _ (actualOrigin i) _
    (inputUse p i j g) (actualOrigin j) license
  postWitness := m.originalLaws.witness a _ (actualOrigin i) _
    (inputUse p i j g) (actualOrigin j) license

theorem input_operation_is_original :
    (receiveInput p m i j a g license).rho = (InputOperation p m i j a g).action license := rfl

theorem input_domain_is_native
    (x : AASC.SMContextActionDescent.Input p m.carrier (i := i) (a := a)) :
    (AASC.SMContextActionDescent.postResponse (receiveInput p m i j a g license) x).domain ↔
      Nonempty (Σ result : NativeE R j,
        actionGraph R (AASC.SMContextActionDescent.transitionCall i j g) x.source result) :=
  (receiveInput p m i j a g license).domainComparison _ _ x.witness

end InputTransition

section Residual
variable {b : BaselineTypes y} {s : VacuumSchema y b} {v : VacuumContext s}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  (n : SourceInputs m.carrier b s v assemble)
  (x : AASC.SMNativeTransitionBinding.Source p m.carrier n)
  (target : SourceSite (programme p))
  (ctx : ClassifiedContext k target.val.1 target.val.2)
  (left : y.a1.Presentation (AASC.SMNativeTransitionBinding.outputSite p m.carrier n x).val.1)
  (right : y.a1.Presentation target.val.1)
  (g : A1SourceArrow y.a1
    (AASC.SMNativeTransitionBinding.outputSite p m.carrier n x).val.1 target.val.1 left right)

def residualTransitionUse : OriginalUse p
    (AASC.SMNativeTransitionBinding.outputSite p m.carrier n x) target :=
  .transition left right g

abbrev ResidualTransitionOperation := m.raw.operation x.1.representation.algebra
  (AASC.SMNativeTransitionBinding.outputSite p m.carrier n x) x.1.representation.entry.result.context
  target (residualTransitionUse p m n x target left right g) ctx

variable (license : (ResidualTransitionOperation p m n x target ctx left right g).License)

def residualTransitionReader := originalReader p m x.1.representation.algebra _
  x.1.representation.entry.result.context target
  (residualTransitionUse p m n x target left right g) ctx license

def receiveResidualTransition : AASC.SMNativeTransitionBinding.TransitionData p m.carrier n x
    target ctx left right g (residualTransitionReader p m n x target ctx left right g license) where
  rhoDomain := (ResidualTransitionOperation p m n x target ctx left right g).domain license
  rho := (ResidualTransitionOperation p m n x target ctx left right g).action license
  domainComparison := m.originalLaws.domain x.1.representation.algebra _
    x.1.representation.entry.result.context target
    (residualTransitionUse p m n x target left right g) ctx license
  postWitness := m.originalLaws.witness x.1.representation.algebra _
    x.1.representation.entry.result.context target
    (residualTransitionUse p m n x target left right g) ctx license

theorem residual_transition_is_original :
    (receiveResidualTransition p m n x target ctx left right g license).rho =
      (ResidualTransitionOperation p m n x target ctx left right g).action license := rfl

theorem residual_transition_domain_is_native :
    (AASC.SMNativeTransitionBinding.postResponse
      (receiveResidualTransition p m n x target ctx left right g license)).domain ↔
    Nonempty (Σ result : R.E target.val.1 target.val.2,
      AASC.SMNativeTransitionBinding.NativeReceipt (p := p) (G := m.carrier)
        (n := n) (x := x) (target := target) (p0 := left) (q0 := right) (g := g) result) :=
  AASC.SMNativeTransitionBinding.original_domain_is_exact
    (receiveResidualTransition p m n x target ctx left right g license)

theorem residual_transition_whole_graph
    (record : AASC.SMContextActionDescent.ResponseRecord p) :
    (∃ h, (AASC.SMNativeTransitionBinding.postResponse
      (receiveResidualTransition p m n x target ctx left right g license)).value h = record) ↔
    Nonempty (Σ result : R.E target.val.1 target.val.2,
      AASC.SMNativeTransitionBinding.NativeReceipt (p := p) (G := m.carrier)
        (n := n) (x := x) (target := target) (p0 := left) (q0 := right) (g := g) result ×
      PLift (AASC.SMContextActionDescent.sourceRecord p
        (AASC.SMNativeTransitionBinding.targetFrame p target ctx result) = record)) :=
  AASC.SMNativeTransitionBinding.response_graph_is_exact_native_image
    (receiveResidualTransition p m n x target ctx left right g license) record

end Residual

section TransportLoop
variable {b : BaselineTypes y} {s : VacuumSchema y b} {v : VacuumContext s}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  (n : SourceInputs m.carrier b s v assemble)
  (x : AASC.SMNativeTransitionBinding.Source p m.carrier n)
  (use : AASC.SMNativeTransportLoopBinding.OriginalUse p m.carrier n x)

def residualUse : OriginalUse p
    (AASC.SMNativeTransitionBinding.outputSite p m.carrier n x)
    (AASC.SMNativeTransportLoopBinding.targetSite p m.carrier n x use) :=
  match use with
  | .transport call particle used => .transport call particle used
  | .loop residue => .loop residue

theorem residual_call_is_original :
    nativeCall p x.1.representation.entry.result.context (residualUse p m n x use) =
      AASC.SMNativeTransportLoopBinding.nativeCall p m.carrier n x use := by
  cases use <;> rfl

variable (ctx : ClassifiedContext k
    (AASC.SMNativeTransportLoopBinding.targetSite p m.carrier n x use).val.1
    (AASC.SMNativeTransportLoopBinding.targetSite p m.carrier n x use).val.2)

abbrev ResidualOperation := m.raw.operation x.1.representation.algebra
  (AASC.SMNativeTransitionBinding.outputSite p m.carrier n x) x.1.representation.entry.result.context
  (AASC.SMNativeTransportLoopBinding.targetSite p m.carrier n x use) (residualUse p m n x use) ctx

variable (license : (ResidualOperation p m n x use ctx).License)

def residualReader := originalReader p m x.1.representation.algebra _
  x.1.representation.entry.result.context _ (residualUse p m n x use) ctx license

def receiveResidualOperation : AASC.SMNativeTransportLoopBinding.OperationData p m.carrier n x
    use ctx (residualReader p m n x use ctx license) where
  algebraicDomain := (ResidualOperation p m n x use ctx).domain license
  algebraicAction := (ResidualOperation p m n x use ctx).action license
  domainComparison := by
    intro e value witness
    have law := m.originalLaws.domain x.1.representation.algebra _
      x.1.representation.entry.result.context _ (residualUse p m n x use) ctx license e value witness
    simpa only [residual_call_is_original] using law
  postWitness := by
    intro e value witness available result receipt r q
    have native : actionGraph R
        (nativeCall p x.1.representation.entry.result.context (residualUse p m n x use)) e result := by
      simpa only [residual_call_is_original] using receipt
    exact m.originalLaws.witness x.1.representation.algebra _
      x.1.representation.entry.result.context _ (residualUse p m n x use) ctx
      license e value witness available result native r q

theorem residual_operation_is_original :
    (receiveResidualOperation p m n x use ctx license).algebraicAction =
      (ResidualOperation p m n x use ctx).action license := rfl

theorem residual_operation_domain_is_native :
    (AASC.SMNativeTransportLoopBinding.postResponse
      (receiveResidualOperation p m n x use ctx license)).domain ↔
    Nonempty (Σ result : R.E
      (AASC.SMNativeTransportLoopBinding.targetSite p m.carrier n x use).val.1
      (AASC.SMNativeTransportLoopBinding.targetSite p m.carrier n x use).val.2,
      AASC.SMNativeTransportLoopBinding.NativeReceipt (p := p) (G := m.carrier)
        (n := n) (x := x) (use := use) result) :=
  AASC.SMNativeTransportLoopBinding.original_domain_is_exact
    (receiveResidualOperation p m n x use ctx license)

theorem residual_operation_whole_graph
    (record : AASC.SMContextActionDescent.ResponseRecord p) :
    (∃ h, (AASC.SMNativeTransportLoopBinding.postResponse
      (receiveResidualOperation p m n x use ctx license)).value h = record) ↔
    Nonempty (Σ result : R.E
      (AASC.SMNativeTransportLoopBinding.targetSite p m.carrier n x use).val.1
      (AASC.SMNativeTransportLoopBinding.targetSite p m.carrier n x use).val.2,
      AASC.SMNativeTransportLoopBinding.NativeReceipt (p := p) (G := m.carrier)
        (n := n) (x := x) (use := use) result ×
      PLift (AASC.SMContextActionDescent.sourceRecord p
        (AASC.SMNativeTransitionBinding.targetFrame p
          (AASC.SMNativeTransportLoopBinding.targetSite p m.carrier n x use) ctx result) = record)) :=
  AASC.SMNativeTransportLoopBinding.response_graph_is_exact_native_image
    (receiveResidualOperation p m n x use ctx license) record

end TransportLoop
end AASC.SMOriginalPSM3ActionBinding
