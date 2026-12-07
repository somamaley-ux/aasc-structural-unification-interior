import SSMOriginalGovernance139Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalWitness140

open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMA4Origin AASC.SMA4Retention
open AASC.SMChargeAttachment AASC.SMLatticeResidual AASC.SMLatticeComparison
open AASC.SMOriginalProbeFactory AASC.SMOriginalContextAttachment AASC.SMOriginalNeutralRequest
open AASC.SMOriginalCodecComparison059 AASC.SMOriginalQualifiedPhaseInterpreter072

variable {I : Type} {D : I} {y : OriginalYD I D}
  {d : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d.particles}
  (w : CurrentOwner d o)

section RawEndpoint

variable {i : ParticleIndex d.particles d.formation} {e : NativeE (AASC.SMCharacterOperation.graphs o) i}
  {r : LedgerRole} {q : (programme w.base).AD r}

/-- The original 575 entry of the 583 protocol already contains a 689
    extraction. Read its own action and raw boundary with its own persistence. -/
def endpointExecution (entry : ApplicationEntry (programme w.base) i e r q) :
    Execution (frameOwner w.base).observers (requestOfDomain (frameOwner w.base).observers
      (input := inputFrame (AASC.SMCharacterOperation.graphs o) i e) (role := r) (query := q) entry.domain) where
  authority := entry.extraction.authority
  result := entry.result
  action := entry.extraction.action
  boundary := entry.extraction.rawBoundary
  extraction := entry.extraction.readout
  persistence := entry.extraction.persistence

/-- Source extraction at this actual 710 observation, including the exact
    classified input, domain and full output frame. The operation repertoire
    is the original one supplied to 073; no candidate enters the construction. -/
def endpointGraph
    (operations : AASC.SMOriginalContextAttachment.OriginalOperations (AASC.SMCharacterOperation.graphs o))
    (entry : ApplicationEntry (programme w.base) i e r q) :
    requestedGraph (o := AASC.SMOriginalSourceInvocation073.computedOwner w operations)
      (.observation ⟨r,q⟩) (inputFrame (AASC.SMCharacterOperation.graphs o) i e)
      (resultFrame (programme w.base) entry) :=
  ⟨entry.domain, endpointExecution w entry, ⟨rfl⟩⟩

/-- The original entry's issued profile contains its particular raw boundary.
    The domain, result and raw boundary in the proof are those of that entry. -/
theorem endpoint_reports_extracted_boundary (entry : ApplicationEntry (programme w.base) i e r q) :
    entry.boundary entry.extraction.rawBoundary := by
  apply (congrFun entry.extraction.complete entry.extraction.rawBoundary).mpr
  exact ⟨⟨entry.domain,endpointExecution w entry,(PLift.up (((frameOwner w.base).observers.boundaryEq q.1).refl _))⟩⟩

/-- Evaluate both legs of the full 583 comparison on its original queries.
    The two graphs may have different source frames, queries and targets. -/
def comparisonEndpointGraphs
    (operations : AASC.SMOriginalContextAttachment.OriginalOperations (AASC.SMCharacterOperation.graphs o))
    (c : FrameComparison w.base.base) :
    requestedGraph (o := AASC.SMOriginalSourceInvocation073.computedOwner w operations) (.observation ⟨c.original.role,c.original.leftQuery⟩)
      (inputFrame (AASC.SMCharacterOperation.graphs o) c.leftIndex c.leftInput) (resultFrame (programme w.base) c.original.leftEntry) ×
    requestedGraph (o := AASC.SMOriginalSourceInvocation073.computedOwner w operations) (.observation ⟨c.original.role,c.original.rightQuery⟩)
      (inputFrame (AASC.SMCharacterOperation.graphs o) c.rightIndex c.rightInput) (resultFrame (programme w.base) c.original.rightEntry) :=
  ⟨endpointGraph w operations c.original.leftEntry,endpointGraph w operations c.original.rightEntry⟩

end RawEndpoint

/-- At each boundary profile use both directions of original 583 encoding
    fidelity and the closure's whole-reader relation. These are occupied
    entry fibres at their own input, without a map selecting raw entries. -/
theorem member_entry_fibre_iff (a : RawApplication (latticeProgramme w.base)) (r : LedgerRole) (q : (programme w.base).AD r)
    (boundary : (programme w.base).BoundaryAnswer r q) :
    Nonempty (Σ entry : ApplicationEntry (programme w.base)
        ((latticeProgramme w.base).memberIndex a.origin a.entry (w.closure.outputMember a))
        ((latticeProgramme w.base).memberState a.origin a.entry (w.closure.outputMember a)) r q,
      PLift (((programme w.base).boundaryEq r q).r entry.boundary boundary)) ↔
    Nonempty (Σ entry : ApplicationEntry (programme w.base) (rawOutputIndex (d := preparation w.base) (P := latticeProgramme w.base) a)
        (rawOutput (d := preparation w.base) (P := latticeProgramme w.base) a) r q,
      PLift (((programme w.base).boundaryEq r q).r entry.boundary boundary)) :=
  ((encoding w.base).boundaryFidelity ((latticeProgramme w.base).memberIndex a.origin a.entry (w.closure.outputMember a))
        ((latticeProgramme w.base).memberState a.origin a.entry (w.closure.outputMember a)) r q boundary).symm.trans
    (((programme w.base).boundarySupportStable r q _ _ (w.closure.sourceReadback a r q) boundary).trans
      ((encoding w.base).boundaryFidelity (rawOutputIndex (d := preparation w.base) (P := latticeProgramme w.base) a)
        (rawOutput (d := preparation w.base) (P := latticeProgramme w.base) a) r q boundary))

/-- A concrete raw-output entry on a leg produces an inhabited keyed 710
    graph on the registered output member, at the same source query. The
    member's own entry retains pointwise agreement of the whole profile. -/
theorem member_matching_graph (operations : AASC.SMOriginalContextAttachment.OriginalOperations (AASC.SMCharacterOperation.graphs o))
    (a : RawApplication (latticeProgramme w.base)) {r : LedgerRole} {q : (programme w.base).AD r}
    (entry : ApplicationEntry (programme w.base) (rawOutputIndex (d := preparation w.base) (P := latticeProgramme w.base) a)
        (rawOutput (d := preparation w.base) (P := latticeProgramme w.base) a) r q) :
    Nonempty (Σ other : ApplicationEntry (programme w.base)
        ((latticeProgramme w.base).memberIndex a.origin a.entry (w.closure.outputMember a))
        ((latticeProgramme w.base).memberState a.origin a.entry (w.closure.outputMember a)) r q,
      PLift (((programme w.base).boundaryEq r q).r other.boundary entry.boundary) ×
      requestedGraph (o := AASC.SMOriginalSourceInvocation073.computedOwner w operations)
        (.observation ⟨r,q⟩) (inputFrame (AASC.SMCharacterOperation.graphs o) ((latticeProgramme w.base).memberIndex a.origin a.entry (w.closure.outputMember a))
        ((latticeProgramme w.base).memberState a.origin a.entry (w.closure.outputMember a))) (resultFrame (programme w.base) other)) := by
  have raw : Nonempty (Σ found : ApplicationEntry (programme w.base) (rawOutputIndex (d := preparation w.base) (P := latticeProgramme w.base) a)
        (rawOutput (d := preparation w.base) (P := latticeProgramme w.base) a) r q,
      PLift (((programme w.base).boundaryEq r q).r found.boundary entry.boundary)) :=
    ⟨⟨entry,⟨((programme w.base).boundaryEq r q).refl _⟩⟩⟩
  obtain ⟨⟨other,agree⟩⟩ := (member_entry_fibre_iff w a r q entry.boundary).mpr raw
  exact ⟨⟨other,agree,endpointGraph w operations other⟩⟩

section Retention

open AASC.SMSourceReaderCall104 AASC.SMOriginalOwnerIntroduction136
open AASC.SMOriginalNeutralQueryInventory
variable {i : ParticleIndex d.particles d.formation} {e : NativeE (AASC.SMCharacterOperation.graphs o) i}
  {r : LedgerRole} {q : (programme w.base).AD r}

/-- At the 104 observer, the original 711 declared atom has its actual selected
    position and the full 710 graph to the very same admitted entry's result. -/
def admittedDeclaredGraph (c : OriginalComposition (sourceOwner (programme w.base) w.J))
    (entry : ApplicationEntry (programme w.base) i e r q) (admission : SourceAdmission (programme w.base) w.J entry) :
    let call := readerFromEntry (programme w.base) w.J entry admission
    let par := declaredParameter (programme w.base) w.J c ⟨r,q,call⟩
    let req := parameterRequest (originalDeclarations (programme w.base) w.J c) par
    PLift (req.selected ()) ×
      requestedGraph (requestedAt req.formed ()) req.input (resultFrame (programme w.base) entry) := by
  let call := readerFromEntry (programme w.base) w.J entry admission
  let app := applicationFromEntry (programme w.base) w.J entry admission
  exact ⟨⟨True.intro⟩,sourceDomain (programme w.base) w.J call,sourceExecution (programme w.base) w.J (call := call) app,
    ⟨AASC.SMSourceReaderCall104.application_result_keeps_whole_classified_frame (programme w.base) w.J (call := call) app⟩⟩

/-- Retention of the original 582 member is precisely the 576 occurrence
    fibre. That occurrence supplies its product incidence and its actual
    admission on w.J independently of the 583 leg's query and answer. -/
theorem retained_member_declared_graph (c : OriginalComposition (sourceOwner (programme w.base) w.J))
    (a : RawApplication (latticeProgramme w.base)) :
    let m := w.nativeLattice.member a.origin a.entry (w.closure.outputMember a)
    Nonempty (Σ occ : AASC.SMA4Retention.OriginalOccurrence (programme w.base) (output w.base) w.J w.a w.sectors w.product w.coupled
        w.A.val ⟨(latticeProgramme w.base).memberIndex a.origin a.entry (w.closure.outputMember a),
          (latticeProgramme w.base).memberState a.origin a.entry (w.closure.outputMember a),m.value,m.realization⟩,
      let call := readerFromEntry (programme w.base) w.J occ.entry occ.admission
      let par := declaredParameter (programme w.base) w.J c ⟨occ.role,occ.probe,call⟩
      let req := parameterRequest (originalDeclarations (programme w.base) w.J c) par
      PLift (req.selected ()) × requestedGraph (requestedAt req.formed ()) req.input (resultFrame (programme w.base) occ.entry)) := by
  let m := w.nativeLattice.member a.origin a.entry (w.closure.outputMember a)
  have retained : Nonempty (AASC.SMA4Retention.OriginalOccurrence (programme w.base) (output w.base) w.J w.a w.sectors w.product w.coupled
      w.A.val ⟨(latticeProgramme w.base).memberIndex a.origin a.entry (w.closure.outputMember a),
          (latticeProgramme w.base).memberState a.origin a.entry (w.closure.outputMember a),m.value,m.realization⟩) := m.retained
  obtain ⟨occ⟩ := retained
  exact ⟨⟨occ,admittedDeclaredGraph w c occ.entry occ.admission⟩⟩

end Retention
end AASC.SMOriginalWitness140

#check AASC.SMOriginalWitness140.endpointExecution
#print axioms AASC.SMOriginalWitness140.endpointExecution
#check AASC.SMOriginalWitness140.endpointGraph
#print axioms AASC.SMOriginalWitness140.endpointGraph
#check AASC.SMOriginalWitness140.endpoint_reports_extracted_boundary
#print axioms AASC.SMOriginalWitness140.endpoint_reports_extracted_boundary
#check AASC.SMOriginalWitness140.comparisonEndpointGraphs
#print axioms AASC.SMOriginalWitness140.comparisonEndpointGraphs
#check AASC.SMOriginalWitness140.member_entry_fibre_iff
#print axioms AASC.SMOriginalWitness140.member_entry_fibre_iff
#check AASC.SMOriginalWitness140.member_matching_graph
#print axioms AASC.SMOriginalWitness140.member_matching_graph
#check AASC.SMOriginalWitness140.admittedDeclaredGraph
#print axioms AASC.SMOriginalWitness140.admittedDeclaredGraph
#check AASC.SMOriginalWitness140.retained_member_declared_graph
#print axioms AASC.SMOriginalWitness140.retained_member_declared_graph
