import SSMOriginalWitness140Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalTransition141

open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMA4Origin AASC.SMA4Retention
open AASC.SMChargeAttachment AASC.SMLatticeResidual
open AASC.SMOriginalProbeFactory AASC.SMOriginalContextAttachment AASC.SMOriginalNeutralRequest
open AASC.SMOriginalQualifiedPhaseInterpreter072 AASC.SMOriginalWitness140

variable {I : Type} {D : I} {y : OriginalYD I D}
  {d : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d.particles}
  (w : CurrentOwner d o)

/-- Two projections of one original application, before observing either state. -/
def outputPoint (a : RawApplication (latticeProgramme w.base)) :
    Σ i : ParticleIndex d.particles d.formation, NativeE (AASC.SMCharacterOperation.graphs o) i :=
  ⟨rawOutputIndex (d := preparation w.base) (P := latticeProgramme w.base) a,
    rawOutput (d := preparation w.base) (P := latticeProgramme w.base) a⟩

def memberPoint (a : RawApplication (latticeProgramme w.base)) :
    Σ i : ParticleIndex d.particles d.formation, NativeE (AASC.SMCharacterOperation.graphs o) i :=
  ⟨(latticeProgramme w.base).memberIndex a.origin a.entry (w.closure.outputMember a),
    (latticeProgramme w.base).memberState a.origin a.entry (w.closure.outputMember a)⟩

/-- Use the source encoding at the *member's own query* in the forward direction.
    Realize the member's particular raw boundary class on the produced state.
    The second execution is allowed to have its own result and raw boundary. -/
theorem member_boundary_performed_on_output (a : RawApplication (latticeProgramme w.base))
    {r : LedgerRole} {q : (programme w.base).AD r}
    (member : ApplicationEntry (programme w.base) (memberPoint w a).1 (memberPoint w a).2 r q) :
    Nonempty (Σ raw : ApplicationEntry (programme w.base) (outputPoint w a).1 (outputPoint w a).2 r q,
      PLift (((frameOwner w.base).observers.boundaryEq q.1).r
        raw.extraction.rawBoundary member.extraction.rawBoundary)) := by
  have occupied : Nonempty (Σ found : ApplicationEntry (programme w.base)
      (memberPoint w a).1 (memberPoint w a).2 r q,
      PLift (((programme w.base).boundaryEq r q).r found.boundary member.boundary)) :=
    ⟨⟨member, ⟨((programme w.base).boundaryEq r q).refl _⟩⟩⟩
  obtain ⟨⟨other, profiles⟩⟩ := (member_entry_fibre_iff w a r q member.boundary).mp occupied
  have reported : other.boundary member.extraction.rawBoundary :=
    (profiles.down member.extraction.rawBoundary).mpr (endpoint_reports_extracted_boundary w member)
  have performed := (congrFun other.extraction.complete member.extraction.rawBoundary).mp reported
  obtain ⟨⟨dom, execution, boundary⟩⟩ := performed
  let app := receiveDomainExecution (frameOwner w.base).observers dom execution
  exact ⟨⟨AASC.SMWholeSourceReader.fromApplication (AASC.SMOriginalQualifiedPhaseInterpreter072.protocol w.base) app,
    boundary⟩⟩

/-- Both entries carry their complete original actions, authority, readout and
    persistence. The registered member also carries its original J admission and
    product incidence. Only a boundary *class* is shared between executions. -/
structure MatchedEntries (a : RawApplication (latticeProgramme w.base)) where
  occurrence :
    let m := w.nativeLattice.member a.origin a.entry (w.closure.outputMember a)
    AASC.SMA4Retention.OriginalOccurrence (programme w.base) (output w.base) w.J w.a
      w.sectors w.product w.coupled w.A.val ⟨(memberPoint w a).1,(memberPoint w a).2,m.value,m.realization⟩
  raw : ApplicationEntry (programme w.base) (outputPoint w a).1 (outputPoint w a).2 occurrence.role occurrence.probe
  boundary : ((frameOwner w.base).observers.boundaryEq occurrence.probe.1).r
    raw.extraction.rawBoundary occurrence.entry.extraction.rawBoundary

theorem matched_entries_inhabited (a : RawApplication (latticeProgramme w.base)) :
    Nonempty (MatchedEntries w a) := by
  let m := w.nativeLattice.member a.origin a.entry (w.closure.outputMember a)
  have retained : Nonempty (AASC.SMA4Retention.OriginalOccurrence (programme w.base) (output w.base) w.J w.a
      w.sectors w.product w.coupled w.A.val ⟨(memberPoint w a).1,(memberPoint w a).2,m.value,m.realization⟩) := m.retained
  obtain ⟨occ⟩ := retained
  obtain ⟨⟨raw, boundary⟩⟩ := member_boundary_performed_on_output w a occ.entry
  exact ⟨⟨occ,raw,boundary.down⟩⟩

/-- Forget only the response. Region, dependent particle and its entire
    classified context are retained together. -/
def frameAddress {k : OriginalParticleInputs y} {R : ResponseGraphs k} (frame : SourceFrame R) : Address k :=
  ⟨frame.region,frame.particle,frame.context⟩

/-- At every original application the two source-domain incidences recover the
    same complete address. Each incidence still has its own source value. -/
theorem member_output_address (a : RawApplication (latticeProgramme w.base)) :
    frameAddress (inputFrame (AASC.SMCharacterOperation.graphs o) (memberPoint w a).1 (memberPoint w a).2) =
    frameAddress (inputFrame (AASC.SMCharacterOperation.graphs o) (outputPoint w a).1 (outputPoint w a).2) := by
  obtain ⟨pair⟩ := matched_entries_inhabited w a
  have member := congrArg (frameAddress (R := AASC.SMCharacterOperation.graphs o))
    pair.occurrence.entry.domain.incidence
  have raw := congrArg (frameAddress (R := AASC.SMCharacterOperation.graphs o)) pair.raw.domain.incidence
  exact member.symm.trans raw

/-- Each graph uses the same original observation descriptor, and the actual
    execution and whole classified result of its own input leg. -/
def pairedGraphs (operations : AASC.SMOriginalContextAttachment.OriginalOperations (AASC.SMCharacterOperation.graphs o))
    {a : RawApplication (latticeProgramme w.base)} (pair : MatchedEntries w a) :
    requestedGraph (o := AASC.SMOriginalSourceInvocation073.computedOwner w operations)
        (.observation ⟨pair.occurrence.role,pair.occurrence.probe⟩)
        (inputFrame (AASC.SMCharacterOperation.graphs o) (memberPoint w a).1 (memberPoint w a).2)
        (resultFrame (programme w.base) pair.occurrence.entry) ×
    requestedGraph (o := AASC.SMOriginalSourceInvocation073.computedOwner w operations)
        (.observation ⟨pair.occurrence.role,pair.occurrence.probe⟩)
        (inputFrame (AASC.SMCharacterOperation.graphs o) (outputPoint w a).1 (outputPoint w a).2)
        (resultFrame (programme w.base) pair.raw) :=
  ⟨endpointGraph w operations pair.occurrence.entry, endpointGraph w operations pair.raw⟩

/-- The same attained query supplies the original finite test and its support
    before assembly. This is the GeneratedUse input of the restriction consumer. -/
def rawGeneratedUse {a : RawApplication (latticeProgramme w.base)} (pair : MatchedEntries w a) :
    AASC.SMOriginalSourceAssemblyNative066.GeneratedUse w.base :=
  let f := (encoding w.base).frame (outputPoint w a).1 (outputPoint w a).2 pair.occurrence.role pair.occurrence.probe
  ⟨outputPoint w a,f.test,f.support⟩

theorem generated_assembly_readback {a : RawApplication (latticeProgramme w.base)} (pair : MatchedEntries w a) :
    (rawGeneratedUse w pair).assembly =
      AASC.SMLatticeComparison.frameAssembly (programme w.base) (state w.base)
        ((encoding w.base).frame (outputPoint w a).1 (outputPoint w a).2 pair.occurrence.role pair.occurrence.probe) := rfl

section Transition

variable {r : LedgerRole} (observer : (frameOwner w.base).observers.Observer r)
  (kind : ProbeClass) (klass : (frameOwner w.base).observers.hasClass observer kind)
  (admitted : (frameOwner w.base).observers.admitted observer)
  (address : Address d.particles) {target : y.roles.Domain} (particle : d.particles.ParticleClass target)
  (left : y.a1.Presentation address.region) (right : y.a1.Presentation target)
  (arrow : A1SourceArrow y.a1 address.region target left right)
  (use : (frameOwner w.base).observers.Use observer kind address (.transition particle left right arrow)
    (.transitionWitness particle left right arrow))

/-- An original pre-result recipe in the transition-witness order. All its
    source fields, including use at that arrow and order, are explicit. -/
def transitionQuery : (programme w.base).AD r :=
  ⟨observer,kind,klass,admitted,address,.transition particle left right arrow,
    .transitionWitness particle left right arrow,use⟩

/-- On this actual order branch, the same literal original A1 arrow acts on the
    two full input witnesses. The member's attained boundary class is read on
    both resulting full witnesses; neither resulting witness is identified with
    the other. An after-order execution makes a different source observation. -/
theorem transition_reads_member_boundary (a : RawApplication (latticeProgramme w.base))
    (member : ApplicationEntry (programme w.base) (memberPoint w a).1 (memberPoint w a).2 r
      (transitionQuery w observer kind klass admitted address particle left right arrow use)) :
    Nonempty (Σ raw : ApplicationEntry (programme w.base) (outputPoint w a).1 (outputPoint w a).2 r
        (transitionQuery w observer kind klass admitted address particle left right arrow use),
      Σ memberOutput : FullWitness (frameOwner w.base).observers.Observer
        (fun _ q => Quotient ((frameOwner w.base).observers.boundaryEq q)),
      Σ rawOutputWitness : FullWitness (frameOwner w.base).observers.Observer
        (fun _ q => Quotient ((frameOwner w.base).observers.boundaryEq q)),
      (frameOwner w.base).observers.inducedTransition address particle left right arrow
          (originalWitness (frameOwner w.base).observers (address.frame member.domain.value)) memberOutput ×
      (frameOwner w.base).observers.inducedTransition address particle left right arrow
          (originalWitness (frameOwner w.base).observers (address.frame raw.domain.value)) rawOutputWitness ×
      PLift (fullWitnessRead r observer (Quotient.mk ((frameOwner w.base).observers.boundaryEq observer)
          member.extraction.rawBoundary) memberOutput) ×
      PLift (fullWitnessRead r observer (Quotient.mk ((frameOwner w.base).observers.boundaryEq observer)
          member.extraction.rawBoundary) rawOutputWitness)) := by
  obtain ⟨⟨raw, boundary⟩⟩ := member_boundary_performed_on_output w a member
  let m := member.extraction.readout
  let v := raw.extraction.readout
  refine ⟨⟨raw,m.1,v.1,m.2.1,v.2.1,m.2.2,⟨?_⟩⟩⟩
  exact (congrArg (fun b => fullWitnessRead r observer b v.1) (Quotient.sound boundary.down)).mp v.2.2.down

end Transition
end AASC.SMOriginalTransition141

#check AASC.SMOriginalTransition141.outputPoint
#print axioms AASC.SMOriginalTransition141.outputPoint
#check AASC.SMOriginalTransition141.memberPoint
#print axioms AASC.SMOriginalTransition141.memberPoint
#check AASC.SMOriginalTransition141.member_boundary_performed_on_output
#print axioms AASC.SMOriginalTransition141.member_boundary_performed_on_output
#check AASC.SMOriginalTransition141.MatchedEntries
#print axioms AASC.SMOriginalTransition141.MatchedEntries
#check AASC.SMOriginalTransition141.matched_entries_inhabited
#print axioms AASC.SMOriginalTransition141.matched_entries_inhabited
#check AASC.SMOriginalTransition141.frameAddress
#print axioms AASC.SMOriginalTransition141.frameAddress
#check AASC.SMOriginalTransition141.member_output_address
#print axioms AASC.SMOriginalTransition141.member_output_address
#check AASC.SMOriginalTransition141.pairedGraphs
#print axioms AASC.SMOriginalTransition141.pairedGraphs
#check AASC.SMOriginalTransition141.rawGeneratedUse
#print axioms AASC.SMOriginalTransition141.rawGeneratedUse
#check AASC.SMOriginalTransition141.generated_assembly_readback
#print axioms AASC.SMOriginalTransition141.generated_assembly_readback
#check AASC.SMOriginalTransition141.transitionQuery
#print axioms AASC.SMOriginalTransition141.transitionQuery
#check AASC.SMOriginalTransition141.transition_reads_member_boundary
#print axioms AASC.SMOriginalTransition141.transition_reads_member_boundary
