import SSMOriginalFramedRestriction152Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalNativeGaugeJoin153

section Native
open AASC.SMA5 AASC.SMOriginalContinuationSite
open AASC.SMOriginalQualifiedNativeSourceIndependent731b
open AASC.SMOriginalAssemblyEndpoint112 (recoverNative recovered_source_arrow)
open AASC.SMOriginalAddressJoint114 (originalSource originalYD generatedJoint)
open AASC.SMOriginalAddressedUse114 (retargetNative projectOriginalNative)
open AASC.SMOriginalUnitReceiving113
open AASC.SMOriginalInterpretedSourceContext111 (retainOriginalArrow)

variable {c : TargetContext} (b : AASC.SMOriginalOwnerFactory113.Body c)
  (N : NativeData (originalSource b)) (oldA4 : NativeLocalA4 (originalSource b) N)
  {Interior : Type} {D : Interior}
  (receiving : (coreData (originalSource b) N).ReceivingData
    (BoundaryDomain (originalSource b) N oldA4) Interior D)
  (owner : b.Representative b.value receiving.target)
  {U V : c.Domain} {x : Presentation (originalSource b) U} {y : Presentation (originalSource b) V}

/-- Retain the source branch of the native map, its Ω and its two actual
    query occurrences before forming the full pointed-site A1 arrow. -/
def liftOriginal (g : A1SourceArrow (originalYD b N oldA4 receiving).a1 U V x y) :
    A1SourceArrow (priorSite b N oldA4 receiving owner) U V x y :=
  (retainOriginalArrow (sourcePacket b N oldA4 receiving owner) N
    (recoverNative (originalSource b) N oldA4 receiving g)).sourceArrow
    (priorSource b N oldA4 receiving owner) (priorNative b N oldA4 receiving owner)
    (priorA4 b N oldA4 receiving owner)

/-- Read the supplied full comparison at its unchanged endpoints. The
    interpreted source's own partial projection distinguishes its branches. -/
def projectFull? (g : A1SourceArrow (priorSite b N oldA4 receiving owner) U V x y) :
    Option (A1SourceArrow (originalYD b N oldA4 receiving).a1 U V x y) :=
  let native : Arrow (priorSource b N oldA4 receiving owner) (priorNative b N oldA4 receiving owner) x y :=
    ⟨⟨g.interface,g.continuation,g.omega.receipt.rawMap⟩,g.omega.receipt.admission⟩
  (projectOriginalNative b N oldA4 receiving owner native).map
    (fun original => original.sourceArrow (originalSource b) N oldA4)

theorem project_liftOriginal (g : A1SourceArrow (originalYD b N oldA4 receiving).a1 U V x y) :
    projectFull? b N oldA4 receiving owner (liftOriginal b N oldA4 receiving owner g) = some g := by
  let native := recoverNative (originalSource b) N oldA4 receiving g
  let p := sourcePacket b N oldA4 receiving owner
  have recover : projectOriginalNative b N oldA4 receiving owner (retainOriginalArrow p N native) =
      some native := by
    let old := AASC.SMOriginalInterpretedSourceContext111.embedOriginalArrow p N native
    change (AASC.SMOriginalInterpretedSourceContext111.baseArrow? p N
      (AASC.SMOriginalInterpretedSourceContext111.embedBaseArrow p N old)).map
      (AASC.SMOriginalInterpretedSourceContext111.projectOriginalArrow p N) = some native
    exact (congrArg (Option.map
      (AASC.SMOriginalInterpretedSourceContext111.projectOriginalArrow p N (x := x) (y := y)))
      (AASC.SMOriginalInterpretedSourceContext111.base_arrow_retraction p N old)).trans
      (congrArg some (AASC.SMOriginalInterpretedSourceContext111.original_arrow_retraction p N native))
  change (projectOriginalNative b N oldA4 receiving owner (retainOriginalArrow p N native)).map
    (fun original => original.sourceArrow (originalSource b) N oldA4) = some g
  exact (congrArg (Option.map (fun original : Arrow (originalSource b) N x y =>
    original.sourceArrow (originalSource b) N oldA4)) recover).trans
    (congrArg some (recovered_source_arrow (originalSource b) N oldA4 receiving g))

theorem liftOriginal_injective :
    Function.Injective (liftOriginal b N oldA4 receiving owner (x := x) (y := y)) := by
  intro first second same
  exact Option.some.inj ((project_liftOriginal b N oldA4 receiving owner first).symm.trans
    ((congrArg (projectFull? b N oldA4 receiving owner) same).trans
      (project_liftOriginal b N oldA4 receiving owner second)))

/-- At the selected vertex of the actual gauge probe, the entire localChange
    can be recovered. The two reception tokens are related through the
    original fixed boundary of that vertex. -/
theorem localChange_readback (probe : OriginalProbe (originalYD b N oldA4 receiving))
    (i : Fin probe.test.localCount) :
    let g := probe.gauge.localChange i
    let pointed := liftOriginal b N oldA4 receiving owner g
    projectFull? b N oldA4 receiving owner pointed = some g ∧
      pointed.omega.receipt.admission.omega = g.omega.receipt.admission.omega ∧
      pointed.omega.receipt.admission.source.extraction = g.omega.receipt.admission.source.extraction ∧
      pointed.omega.receipt.admission.target.extraction = g.omega.receipt.admission.target.extraction ∧
      (receiving.fixationEq (probe.test.region i)).r
        (receiving.fixationOf _ (probe.left.presentation i))
        (receiving.fixationOf _ (probe.right.presentation i)) := by
  let rel := receiving.fixationEq (probe.test.region i)
  exact ⟨project_liftOriginal b N oldA4 receiving owner _,rfl,rfl,rfl,
    rel.trans (probe.left.fixedBoundary i) (rel.symm (probe.right.fixedBoundary i))⟩

section Licensed
open AASC.SMPreparedSource AASC.SMA4Origin AASC.SMCharacterOperation
open AASC.SMOriginalGeneratedRestriction116 (originalRestriction original_restriction_is_same_output)
open AASC.SMOriginalRestrictionJointDiagram116 (same_restricted_native_output)

variable {preparation : OriginalPreparation (originalYD b N oldA4 receiving)}
  {operations : AASC.SMCharacterOperation.OriginalOperations preparation.particles}
  {formation : AASC.SMOriginal687NativeOccurrence065.SourceOwner preparation operations}
  (use : AASC.SMOriginalSourceAssemblyNative066.GeneratedUse formation)
  (licence : AASC.SMOriginalMemberFramePath067.RestrictionLicence use)

def restrictedPointed :
    A1SourceArrow (priorSite b N oldA4 receiving owner)
      (use.test.region (use.test.start licence.output)) (use.test.region (use.test.finish licence.output))
      (use.assembly.presentation (use.test.start licence.output))
      (use.assembly.presentation (use.test.finish licence.output)) :=
  liftOriginal b N oldA4 receiving owner (originalRestriction (originalSource b) N oldA4 receiving use licence)

/-- Both routes start with the same source-issued regional call. Its witnessed
    restriction agrees as a full priorSite arrow with the separately formed
    joint at the licensed output edge. The receiving relations remain on their
    own original comparison carrier. -/
theorem restricted_output_join (q : OriginalArrowQuotient b N oldA4 receiving owner) :
    let e := licence.output
    let output := use.arrow e
    let joint := generatedJoint b N oldA4 receiving use e
    let pointed := restrictedPointed b N oldA4 receiving owner use licence
    let fromJoint := (retargetNative b N oldA4 receiving owner joint).sourceArrow
      (priorSource b N oldA4 receiving owner) (priorNative b N oldA4 receiving owner)
      (priorA4 b N oldA4 receiving owner)
    pointed = fromJoint ∧ projectFull? b N oldA4 receiving owner pointed = some output ∧
      arrowClass b N oldA4 receiving owner q pointed = arrowClass b N oldA4 receiving owner q fromJoint ∧
      joint.native.raw.rawMap = output.omega.receipt.rawMap ∧
      pointed.omega.receipt.admission.omega = output.omega.receipt.admission.omega ∧
      pointed.omega.receipt.admission.source.extraction = output.omega.receipt.admission.source.extraction ∧
      pointed.omega.receipt.admission.target.extraction = output.omega.receipt.admission.target.extraction ∧
      receiving.comparisonSupport _ _ (use.test.interface e) (use.test.continuation e)
        (use.test.transition e) (use.assembly.comparison e) ∧
      receiving.comparisonSupport _ _ (use.test.interface e) (use.test.continuation e)
        (use.test.transition e) (use.test.comparison e) ∧
      (receiving.comparisonEq _ _).r (use.assembly.comparison e) (use.test.comparison e) := by
  let joint := generatedJoint b N oldA4 receiving use licence.output
  let lift := fun n : Arrow (originalSource b) N
        (use.assembly.presentation (use.test.start licence.output))
        (use.assembly.presentation (use.test.finish licence.output)) =>
    (retainOriginalArrow (sourcePacket b N oldA4 receiving owner) N n).sourceArrow
      (priorSource b N oldA4 receiving owner) (priorNative b N oldA4 receiving owner)
      (priorA4 b N oldA4 receiving owner)
  have equal := congrArg lift (same_restricted_native_output b N oldA4 receiving use licence)
  have readback := (project_liftOriginal b N oldA4 receiving owner
    (originalRestriction (originalSource b) N oldA4 receiving use licence)).trans
    (congrArg some (original_restriction_is_same_output (originalSource b) N oldA4 receiving use licence))
  exact ⟨equal,readback,congrArg (arrowClass b N oldA4 receiving owner q) equal,
    rfl,rfl,rfl,rfl,joint.declared.supported,joint.referenceSupport,joint.comparisonRelated⟩

end Licensed
end Native

section Histories
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.OperationalSR AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.SourceForwardGauge AASCKleinGordon.StructuralSM.SourceForwardTransport
open SSMOriginalReceivingRawResponseGrammar SSMOriginalReceivingR3Interfaces
open SSMOriginalReceivingWholeContexts SSMOriginalReceivingWholeRestoration
open AASC.SMOriginalSpatial145

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (I : Type) [Fintype I]

/-- A positive R3 path determines a typed interface without selecting a path
    witness as data. The word is computed from the two attained programs. -/
def interfaceOfPath {first last : MixedHistory a s Ω n I}
    (path : Path a s Ω n I first last) : Interface a s Ω n I first last where
  word := last.program.drop first.program.length
  endpoint := by
    obtain ⟨word,endpoint⟩ := path_has_actual_word a s Ω n I path
    have suffix : last.program.drop first.program.length = word := by
      rw [endpoint]
      exact List.drop_left
    exact endpoint.trans (congrArg (appendHistory a s Ω n I first) suffix.symm)
  positive := path_target_positive a s Ω n I path

theorem interfaceOfPath_exact {first last : MixedHistory a s Ω n I}
    (path : Path a s Ω n I first last) (step : Interface a s Ω n I first last) :
    interfaceOfPath a s Ω n I path = step := by
  rcases step with ⟨word,endpoint,positive⟩
  have suffix : last.program.drop first.program.length = word := by
    rw [endpoint]
    exact List.drop_left
  subst word
  rfl

variable [DecidableEq I]
variable (z : GenerationPacket.EdgePhases I) (F : GenerationPacket.OriginalFamilyBasis I)
  (strength : {r : ℝ // 0 < r}) (j : Fin (n+1)) (t : Set.Icc (0 : ℝ) 1)
  (hp : markedPoint a s Ω n I z F strength j t ∈ Ω)

/-- One attained marked cut before and after its original half-extension has
    the same original memory. Its registered future [1,3/2] window is rejected
    before and qualified after. A decoder reading just that memory cannot
    recover both actual qualification outcomes. -/
theorem marked_memory_excludes_window (J : Opens CoordinatePoint) :
    let cut := cutSource J (atMarkedSite a s Ω n I z F strength j t hp)
    let start := AASC.SMOriginalNetworkInterface147.currentNeutral a s Ω n I cut
    let step : List (SourceOperation Ω n) := [.old (.extend (1/2))]
    let window : List (SourceOperation Ω n) := [.old (.restrict 1 (3/2))]
    let before := neutralTrace a s Ω n I start []
    let after := neutralTrace a s Ω n I start step
    after.original = before.original ∧
      ¬ historyGate a s Ω n I (appendHistory a s Ω n I before window) ∧
      historyGate a s Ω n I (appendHistory a s Ω n I after window) ∧
      ¬ ∃ read : RawDiagramSource a s Ω n I → Prop,
        (read before.original ↔ historyGate a s Ω n I (appendHistory a s Ω n I before window)) ∧
        (read after.original ↔ historyGate a s Ω n I (appendHistory a s Ω n I after window)) := by
  let x := atMarkedSite a s Ω n I z F strength j t hp
  let b := cutSource J x
  let d := cutSource J (extendedEndpoint a s Ω n I x)
  let current := AASC.SMOriginalNetworkInterface147.currentNeutral a s Ω n I
  let half : List (SourceOperation Ω n) := [.old (.extend (1/2))]
  let probe : SourceOperation Ω n := .old (.restrict 1 (3/2))
  let initial := neutralTrace a s Ω n I (current b) []
  let attained := neutralTrace a s Ω n I (current b) half
  have memory : attained.original = initial.original := actual_interface_identity_memory a s Ω n I
    (AASC.SMOriginalNetworkInterface147.marked_cut_interface a s Ω n I z F strength j t hp J)
  have tooLong : ¬ (b.base.old.data.lo ≤ 1 ∧ (1 : ℝ) ≤ 3/2 ∧ (3/2 : ℝ) ≤ b.base.old.data.hi) := by
    change ¬ ((0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 3/2 ∧ (3/2 : ℝ) ≤ 1)
    norm_num
  have fits : d.base.old.data.lo ≤ 1 ∧ (1 : ℝ) ≤ 3/2 ∧ (3/2 : ℝ) ≤ d.base.old.data.hi := by
    change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 3/2 ∧ (3/2 : ℝ) ≤ 1 + 1/2
    norm_num
  have pre : sourceRun a s Ω n I [probe] (current b) = none := by
    simp only [probe, sourceRun, neutralExecute, RetainedSource.execute, neutralToRaw, current,
      AASC.SMOriginalNetworkInterface147.currentNeutral, PhysicalOperative.currentNeutral, fieldProjection,
      networkOperation, networkDataOperation, if_neg tooLong, Option.map_none, Option.bind_none]
  have post : (sourceRun a s Ω n I [probe] (current d)).isSome = true := by
    simp only [probe, sourceRun, neutralExecute, RetainedSource.execute, neutralToRaw, current,
      AASC.SMOriginalNetworkInterface147.currentNeutral, PhysicalOperative.currentNeutral, fieldProjection,
      networkOperation, networkDataOperation, if_pos fits, Option.map_some, Option.bind_some]
    rfl
  have reached : sourceRun a s Ω n I half (current b) = some (current d) :=
    AASC.SMOriginalNetworkInterface147.half_run a s Ω n I b
  have rejected : ¬ historyGate a s Ω n I (appendHistory a s Ω n I initial [probe]) := by
    intro passed
    have ok := ((original_neutral_trace_gate_exact a s Ω n I (current b) [probe]).1 passed).2
    have bad : (none : Option (NeutralSource a s Ω n I)).isSome = true := by simpa only [pre] using ok
    cases bad
  have accepted : historyGate a s Ω n I (appendHistory a s Ω n I attained [probe]) := by
    apply (original_neutral_trace_gate_exact a s Ω n I (current b) (half ++ [probe])).2
    refine ⟨actual_occupied_function_source_gate a s Ω n I z F strength _ hp,?_⟩
    have joined := source_run_append a s Ω n I half [probe] (current b)
    rw [reached] at joined
    exact (congrArg Option.isSome joined).trans post
  refine ⟨memory,rejected,accepted,?_⟩
  rintro ⟨read,before,after⟩
  exact rejected (before.mp ((congrArg read memory).mp (after.mpr accepted)))

end Histories
end AASC.SMOriginalNativeGaugeJoin153

#check AASC.SMOriginalNativeGaugeJoin153.liftOriginal
#print axioms AASC.SMOriginalNativeGaugeJoin153.liftOriginal
#check AASC.SMOriginalNativeGaugeJoin153.projectFull?
#print axioms AASC.SMOriginalNativeGaugeJoin153.projectFull?
#check AASC.SMOriginalNativeGaugeJoin153.project_liftOriginal
#print axioms AASC.SMOriginalNativeGaugeJoin153.project_liftOriginal
#check AASC.SMOriginalNativeGaugeJoin153.liftOriginal_injective
#print axioms AASC.SMOriginalNativeGaugeJoin153.liftOriginal_injective
#check AASC.SMOriginalNativeGaugeJoin153.localChange_readback
#print axioms AASC.SMOriginalNativeGaugeJoin153.localChange_readback
#check AASC.SMOriginalNativeGaugeJoin153.restrictedPointed
#print axioms AASC.SMOriginalNativeGaugeJoin153.restrictedPointed
#check AASC.SMOriginalNativeGaugeJoin153.restricted_output_join
#print axioms AASC.SMOriginalNativeGaugeJoin153.restricted_output_join
#check AASC.SMOriginalNativeGaugeJoin153.interfaceOfPath
#print axioms AASC.SMOriginalNativeGaugeJoin153.interfaceOfPath
#check AASC.SMOriginalNativeGaugeJoin153.interfaceOfPath_exact
#print axioms AASC.SMOriginalNativeGaugeJoin153.interfaceOfPath_exact
#check AASC.SMOriginalNativeGaugeJoin153.marked_memory_excludes_window
#print axioms AASC.SMOriginalNativeGaugeJoin153.marked_memory_excludes_window
