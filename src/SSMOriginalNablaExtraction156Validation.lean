import SSMOriginalReverseIssuer155Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalNablaExtraction156

open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMA4Origin AASC.SMA4Retention
open AASC.SMChargeAttachment AASC.SMWholeSourceReader AASC.SMOriginalNativeSourceBinding
open AASC.SMOriginalProbeFactory AASC.SMOriginalContextAttachment AASC.SMOriginalNeutralRequest
open AASC.SMOriginalConnectionExtractionBoundary125 (ExtractionReceipt)

section Component
variable {I : Type} {D : I} {y : OriginalYD I D} {k : OriginalParticleInputs y}
  {L : PSM1Operand y} {o : OriginalOwner (k := k)}

/-- The target particle is still present when the original effect is inspected. -/
abbrev ParticleKey (k : OriginalParticleInputs y) :=
  (n : NablaNative y) × k.ParticleClass n.2.target

def effectKey {R : ResponseGraphs k} {a : Address k} :
    Effect (R := R) a → Option (ParticleKey k)
  | .transition _ _ _ _ => none
  | .transport call particle => some ⟨⟨a.region,call⟩,particle⟩
  | .loop _ => none
  | .sourceTest _ _ => none

/-- Read the candidate's own use and Type-valued span, retaining the native
    call and particle carried by that very constructor. -/
def readComponent {candidate : OriginalCandidate L o} {pos : RequestedOccurrence o} :
    ComponentIncidence candidate pos →
      Option ((i : ParticleKey k) × ExtractionReceipt candidate i.1)
  | .transition _ _ _ _ _ _ _ => none
  | .transport raw call particle span _ => some ⟨⟨⟨_,call⟩,particle⟩,raw,span⟩
  | .loop _ _ _ _ => none
  | .whole _ _ _ _ _ => none

theorem component_key_exact {candidate : OriginalCandidate L o} {pos : RequestedOccurrence o}
    (component : ComponentIncidence candidate pos) :
    (readComponent component).map (fun row => row.1) = effectKey (requestedEffect pos) := by
  cases component with
  | transition raw particle left right arrow span native => exact (congrArg effectKey native).symm
  | transport raw call particle span native => exact (congrArg effectKey native).symm
  | loop raw residue span native => exact (congrArg effectKey native).symm
  | whole raw particle test span native => exact (congrArg effectKey native).symm

/-- For a positively identified native call, return the *actual* particle,
    raw use and span. Identification tests just the original pre-effect
    native operands, without consulting the candidate or its receipts. -/
def extractAt {candidate : OriginalCandidate L o} {pos : RequestedOccurrence o}
    (component : ComponentIncidence candidate pos) (n : NablaNative y)
    (hit : (effectKey (requestedEffect pos)).map (fun i => i.1) = some n) :
    k.ParticleClass n.2.target × ExtractionReceipt candidate n := by
  rw [← component_key_exact component] at hit
  cases found : readComponent component with
  | none =>
    rw [found] at hit
    cases hit
  | some row =>
    rw [found] at hit
    have same : row.1.1 = n := Option.some.inj hit
    exact same ▸ (show k.ParticleClass row.1.1.2.target × ExtractionReceipt candidate row.1.1
      from (row.1.2,row.2))

/-- The key check and the retained particle agree on the complete original effect. -/
theorem extraction_key_readback {candidate : OriginalCandidate L o} {pos : RequestedOccurrence o}
    (component : ComponentIncidence candidate pos) (n : NablaNative y)
    (hit : (effectKey (requestedEffect pos)).map (fun i => i.1) = some n) :
    effectKey (requestedEffect pos) = some ⟨n,(extractAt component n hit).1⟩ := by
  cases component with
  | transition raw particle left right arrow span native =>
    rw [native] at hit
    cases hit
  | transport raw call particle span native =>
    have same : (⟨_,call⟩ : NablaNative y) = n := Option.some.inj (by
      simpa only [native,effectKey,Option.map_some] using hit)
    subst n
    exact (congrArg effectKey native).trans (by rfl)
  | loop raw residue span native =>
    rw [native] at hit
    cases hit
  | whole raw particle test span native =>
    rw [native] at hit
    cases hit

end Component

section Application
open AASC.SMOriginalCodecComparison059 (FrameComparison)
open AASC.SMOriginalQualifiedPhaseInterpreter072 (programme)
open AASC.SMLatticeComparison
open AASC.SMOriginalContinuationSite
open AASC.SMOriginalQualifiedNativeSourceIndependent731b
open AASC.SMOriginalAddressJoint114 (originalSource originalYD)
open AASC.SMOriginalReverseIssuer155 (jointNabla rightRoleAtLeft rightTestNabla)

variable {c : TargetContext} (b : AASC.SMOriginalOwnerFactory113.Body c)
  (N : NativeData (originalSource b)) (oldA4 : NativeLocalA4 (originalSource b) N)
  {Interior : Type} {D : Interior}
  (receiving : (coreData (originalSource b) N).ReceivingData
    (BoundaryDomain (originalSource b) N oldA4) Interior D)
  {prep : OriginalPreparation (originalYD b N oldA4 receiving)}
  {ops : AASC.SMCharacterOperation.OriginalOperations prep.particles}
  (w : AASC.SMOriginalSourceInvocation073.Owner prep ops)
  (cmp : FrameComparison w.current.base.base)

private abbrev rightAtom : Atom w.backend := ⟨cmp.original.role,cmp.original.rightQuery⟩

/-- A literal position of the right 583 observer's original formed atom on
    this 073 backend. This uses no registration in the 711 primitive graph. -/
def rightPosition : RequestedOccurrence w.backend :=
  requestedAt (c := w.composition) (.atom (rightAtom b N oldA4 receiving w cmp)) ()

private abbrev rightInput := inputFrame (AASC.SMCharacterOperation.graphs ops) cmp.rightIndex cmp.rightInput
private abbrev rightOutput := resultFrame (programme w.current.base) cmp.original.rightEntry

/-- Full returned classified result and original action, including the
    equality to the entry's whole target frame. At a transport effect the
    action field reduces to ActTransport at its original context and particle. -/
def ActionAt {I : Type} {d : I} {y : OriginalYD I d} {k : OriginalParticleInputs y}
    (R : ResponseGraphs k) (a : Address k) (eff : Effect (R := R) a)
    (input : R.E a.region a.particle) (target : SourceFrame R) :=
  (out : ClassifiedResult R eff.target eff.particle) ×
    actionGraph R eff.call input out.response ×
    PLift ((⟨eff.target,eff.particle,out.context,out.response⟩ : SourceFrame R) = target)

def rightActions : ActionAt w.backend.native (requestedAddress (rightPosition b N oldA4 receiving w cmp))
    (requestedEffect (rightPosition b N oldA4 receiving w cmp)) cmp.original.rightEntry.domain.value
    (rightOutput b N oldA4 receiving w cmp) :=
  ⟨cmp.original.rightEntry.result,cmp.original.rightEntry.extraction.action,⟨rfl⟩⟩

/-- Specialize the physical entry's own action only when its recipe actually
    has this transport constructor. The raw readout, persistence and domain
    remain accessible through the same entry and its original 710 graph. -/
def rightTransportAction
    (call : TransportCall (originalYD b N oldA4 receiving)
      (requestedAddress (rightPosition b N oldA4 receiving w cmp)).region)
    (particle : prep.particles.ParticleClass call.target)
    (shape : requestedEffect (rightPosition b N oldA4 receiving w cmp) = .transport call particle) :
    ActionAt w.backend.native (requestedAddress (rightPosition b N oldA4 receiving w cmp))
        (.transport call particle) cmp.original.rightEntry.domain.value (rightOutput b N oldA4 receiving w cmp) ×
      requestedGraph (rightPosition b N oldA4 receiving w cmp) (rightInput b N oldA4 receiving w cmp)
        (rightOutput b N oldA4 receiving w cmp) ×
      PLift (cmp.original.rightEntry.boundary cmp.original.rightEntry.extraction.rawBoundary) :=
  ⟨Eq.mp (congrArg (fun eff => ActionAt w.backend.native _ eff cmp.original.rightEntry.domain.value
      (rightOutput b N oldA4 receiving w cmp)) shape) (rightActions b N oldA4 receiving w cmp),
    AASC.SMOriginalWitness140.endpointGraph w.current w.operations cmp.original.rightEntry,
    ⟨AASC.SMOriginalWitness140.endpoint_reports_extracted_boundary w.current cmp.original.rightEntry⟩⟩

/-- Read the exact registered raw step from the selected source history.
    Its sector and position are computed from that history's own question.
    The independent match only inspects the original 583 recipe. The raw
    step is never inferred from the right physical observation graph. -/
def selectedRightExtraction (q : w.Question) {final : SourceFrame w.backend.native}
    (h : RestrictedHistory w.inventory q final)
    (pos : Invocation w.backend w.composition (actualRequest w.inventory q).formed)
    (selected : (actualRequest w.inventory q).selected pos)
    (registered : requestedAt (actualRequest w.inventory q).formed pos =
      rightPosition b N oldA4 receiving w cmp)
    (edge : Fin cmp.original.test.edgeCount)
    (hit : (effectKey (requestedEffect (rightPosition b N oldA4 receiving w cmp))).map (fun i => i.1) =
      some (rightTestNabla b N oldA4 receiving w.current.base cmp edge)) :
    let joint := rightRoleAtLeft b N oldA4 receiving w.current.base cmp edge
    let n := jointNabla b N oldA4 receiving joint
    let formed := (actualRequest w.inventory q).formed
    let executed := historyInvocation formed (receiveHistory formed (candidateSteps w.inventory q) h) pos
    (r : w.graphs.RawStep q.point pos) ×
      PLift (r = (selectedStepAt w.inventory q h pos selected).1) ×
      w.inventory.stepExtract q pos r executed.input executed.domain executed.execution ×
      prep.particles.ParticleClass n.2.target × ExtractionReceipt (w.candidate.sector q.point.sector) n := by
  let step := selectedStepAt w.inventory q h pos selected
  let component := w.graphs.component step.1
  have atStep : (effectKey (requestedEffect (requestedAt (actualRequest w.inventory q).formed pos))).map
      (fun i => i.1) = some (rightTestNabla b N oldA4 receiving w.current.base cmp edge) := by
    rw [registered]
    exact hit
  exact ⟨step.1,⟨rfl⟩,step.2,extractAt component _ atStep⟩

end Application

section InventoryBoundary
open AASC.SMOriginalNeutralQueryInventory
variable {I : Type} {D : I} {y : OriginalYD I D} {k : OriginalParticleInputs y}
  {o : OriginalOwner (k := k)} {L : PSM1Operand y} {c : OriginalComposition o}
  {ports : OriginalPorts o} {decls : OriginalDeclarations ports c} {src : OriginalSource L o ports}

/-- Separation at the 711 interface only. Keep the entire declared source,
    candidate sector, pointed instance and position fixed. No claim is made
    about which graphs the existing owner records. -/
private def emptySteps : OriginalPrimitiveGraphs decls src where
  RawStep := fun _ _ => Empty
  component := fun raw => nomatch raw
  RawDomain := fun _ _ => Empty
  nativeDomain := fun rawDomain => nomatch rawDomain
  RawExecution := fun _ => Empty
  nativeExecution := fun rawExecution => nomatch rawExecution

theorem physical_graph_does_not_force_711_step (point : SourceInstance decls src)
    (pos : Invocation o c point.image) (input target : SourceFrame o.native)
    (physical : requestedGraph (requestedAt point.image pos) input target) :
    Nonempty (requestedGraph (requestedAt point.image pos) input target) ∧
      ¬ (∀ graphs : OriginalPrimitiveGraphs decls src, Nonempty (graphs.RawStep point pos)) := by
  refine ⟨⟨physical⟩,?_⟩
  intro allGraphs
  obtain ⟨raw⟩ := allGraphs (emptySteps (decls := decls) (src := src))
  exact nomatch raw

end InventoryBoundary
end AASC.SMOriginalNablaExtraction156

#check AASC.SMOriginalNablaExtraction156.readComponent
#print axioms AASC.SMOriginalNablaExtraction156.readComponent
#check AASC.SMOriginalNablaExtraction156.component_key_exact
#print axioms AASC.SMOriginalNablaExtraction156.component_key_exact
#check AASC.SMOriginalNablaExtraction156.extractAt
#print axioms AASC.SMOriginalNablaExtraction156.extractAt
#check AASC.SMOriginalNablaExtraction156.extraction_key_readback
#print axioms AASC.SMOriginalNablaExtraction156.extraction_key_readback
#check AASC.SMOriginalNablaExtraction156.rightActions
#print axioms AASC.SMOriginalNablaExtraction156.rightActions
#check AASC.SMOriginalNablaExtraction156.rightTransportAction
#print axioms AASC.SMOriginalNablaExtraction156.rightTransportAction
#check AASC.SMOriginalNablaExtraction156.selectedRightExtraction
#print axioms AASC.SMOriginalNablaExtraction156.selectedRightExtraction
#check AASC.SMOriginalNablaExtraction156.physical_graph_does_not_force_711_step
#print axioms AASC.SMOriginalNablaExtraction156.physical_graph_does_not_force_711_step
