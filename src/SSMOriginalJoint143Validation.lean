import SSMOriginalGauge142Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalJoint143

open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource
open AASC.SMOriginalTransition141 AASC.SMOriginalQualifiedPhaseInterpreter072 AASC.SMLatticeResidual

variable {I : Type} {D : I} {y : OriginalYD I D}

/-- Only the independent last field of the original 553 assembly varies. -/
def withLoad (f : Formation y)
    (load : OriginalLoad y.Degree y.Bulk y.BoundaryLoad y.Counterterm y.Measure) : Formation y :=
  ⟨f.1, { f.2 with load := load }⟩

theorem restore_load (f : Formation y) : withLoad f f.2.load = f := by
  cases f with
  | mk t s => cases s; rfl

/-- A change in the load leaves the existing full node arrows and supported
    adjustments usable on the unchanged test, in both directions. -/
theorem diagonal_gauge_iff (f : Formation y)
    (l : OriginalLoad y.Degree y.Bulk y.BoundaryLoad y.Counterterm y.Measure) :
    Nonempty (OriginalGaugeFamily (withLoad f l).2 (withLoad f l).2) ↔
      Nonempty (OriginalGaugeFamily f.2 f.2) := by
  constructor
  · rintro ⟨g⟩
    exact ⟨⟨g.localChange, g.adjustment, g.adjustmentSupported⟩⟩
  · rintro ⟨g⟩
    exact ⟨⟨g.localChange, g.adjustment, g.adjustmentSupported⟩⟩

variable (d : OriginalPreparation y)

/-- A baseline value and agreement of the ENTIRE formations after replacing
    only their loads give literal equality to the independently occupied
    formation. Transport preserves the actual vacuum, rep, charge and graph
    witness of that occurrence. -/
def reductionFromFormation {f g : Formation y} (r : ReductionAt d.reduction f)
    (same : withLoad f y.baselineLoad = withLoad g y.baselineLoad)
    (load : g.2.load = y.baselineLoad) : ReductionAt d.reduction g := by
  have sourceLoad := (d.admitted.sameDomain r.occurrence).1
  have src : withLoad f y.baselineLoad = f :=
    (congrArg (withLoad f) sourceLoad.symm).trans (restore_load f)
  have dst : withLoad g y.baselineLoad = g :=
    (congrArg (withLoad g) load.symm).trans (restore_load g)
  exact Eq.mp (congrArg (ReductionAt d.reduction) (src.symm.trans (same.trans dst))) r

/-- Read back the entire original response occurrence after this transport. -/
theorem reduction_occurrence_readback {f g : Formation y} (r : ReductionAt d.reduction f)
    (same : withLoad f y.baselineLoad = withLoad g y.baselineLoad)
    (load : g.2.load = y.baselineLoad) :
    (reductionFromFormation d r same load).occurrence = r.occurrence := by
  have sourceLoad := (d.admitted.sameDomain r.occurrence).1
  have src : withLoad f y.baselineLoad = f :=
    (congrArg (withLoad f) sourceLoad.symm).trans (restore_load f)
  have dst : withLoad g y.baselineLoad = g :=
    (congrArg (withLoad g) load.symm).trans (restore_load g)
  have readback : ∀ (z : Formation y) (key : f = z),
      (Eq.mp (congrArg (ReductionAt d.reduction) key) r).occurrence = r.occurrence := by
    intro z key
    cases key
    rfl
  exact readback g (src.symm.trans (same.trans dst))

/-- An iff on the actual reduction graph's load fibre. No particular
    nonbaseline value, and no closure under arbitrary re-assembly, is used. -/
theorem reduction_load_fibre {f : Formation y} (r : ReductionAt d.reduction f)
    (l : OriginalLoad y.Degree y.Bulk y.BoundaryLoad y.Counterterm y.Measure) :
    Nonempty (ReductionAt d.reduction (withLoad f l)) ↔ l = y.baselineLoad := by
  constructor
  · rintro ⟨other⟩
    exact (d.admitted.sameDomain other.occurrence).1
  · intro baseline
    exact ⟨reductionFromFormation d r rfl baseline⟩

theorem preparation_load_fibre
    (l : OriginalLoad y.Degree y.Bulk y.BoundaryLoad y.Counterterm y.Measure) :
    Nonempty (ReductionAt d.reduction (withLoad d.formation l)) ↔ l = y.baselineLoad :=
  reduction_load_fibre d d.actual l

/-- Invert the *other*, source-supplied occurrence in the order-detection
    field. Its input is kept as its own formation throughout. -/
def detectedReduction : ReductionAt d.reduction d.admitted.detected.occurrence.input :=
  let o := d.admitted.detected.occurrence
  ⟨o.vacuum, o.representation, o.charge, o.witness⟩

theorem detected_occurrence_readback :
    (detectedReduction d).occurrence = d.admitted.detected.occurrence := rfl

/-- Positive original reduction support, all at the single detected occurrence. -/
def detectedSupport :
    let o := d.admitted.detected.occurrence
    let z := reducedDatum d.reduction o
    d.reduction.TransitionSupported o.input o.representation o.charge z.transition ×
    d.reduction.TransportSupported o.input o.representation o.charge z.transport ×
    d.reduction.LoopSupported o.input o.representation o.charge z.loop ×
    d.reduction.ChargeSupported o.input (d.assemble o.input.1 o.input.2).charge o.charge :=
  let o := d.admitted.detected.occurrence
  ⟨d.admitted.transitionCompatible o, d.admitted.transportCompatible o,
    d.admitted.loopCompatible o, d.admitted.chargeCompatible o⟩

/-- Each side reads the original role/query. Before evaluation uses its
    pre-existing domain proof. After evaluation reads the actual residual NF. -/
def beforeClass :=
  let w := d.admitted.detected
  Quotient.mk (d.schema.answerEq w.role w.query)
    (d.schema.beforeRead w.occurrence.input w.role w.query w.beforeDomain)

def afterClass :=
  let w := d.admitted.detected
  residualRead d.reduction d.schema w.role w.query
    (normalizeResidual d.reduction d.schema (presentResidual d.reduction w.occurrence))

theorem detected_classes_separate : beforeClass d ≠ afterClass d := by
  intro same
  let w := d.admitted.detected
  exact w.changed (@Quotient.exact _ (d.schema.answerEq w.role w.query) _ _ same)

/-- Both whole original loads are baseline. The actual pre/post readings
    are distinct even after the original quotient: no single load-only
    observer reproduces both on this occupied occurrence. -/
theorem no_load_readback :
    let w := d.admitted.detected
    let o := w.occurrence
    ¬ ∃ read : OriginalLoad y.Degree y.Bulk y.BoundaryLoad y.Counterterm y.Measure →
        Quotient (d.schema.answerEq w.role w.query),
      read o.input.2.load = beforeClass d ∧
      read (d.reduction.afterLoad o.vacuum.context.profile o.input o.representation o.charge o.witness) =
        afterClass d := by
  dsimp only
  rintro ⟨read, pre, post⟩
  obtain ⟨left, right⟩ := d.admitted.sameDomain d.admitted.detected.occurrence
  exact detected_classes_separate d (pre.symm.trans ((congrArg read (left.trans right.symm)).trans post))

variable {d} {o : AASC.SMCharacterOperation.OriginalOperations d.particles} (w : CurrentOwner d o)

/-- Select a leg of an already licensed original probe, preserving its test
    and its complete assembly. -/
def probeLeg (p : OriginalProbe y) : Bool → Formation y
  | false => ⟨p.test, p.left⟩
  | true => ⟨p.test, p.right⟩

theorem probe_leg_load (p : OriginalProbe y) (side : Bool) :
    (probeLeg p side).2.load = y.baselineLoad := by
  cases side with
  | false => exact p.sameDomain.1
  | true => exact p.sameDomain.2

/-- The licence and gauge come from the owner's original 586 producer.
    On either leg, one complete non-load source match brings in the actual
    567 preparation receipt. The probe supplies the required load equality.
    The original gauge still relates the two (possibly different) assemblies. -/
def licensedProbeLeg (q : w.zSchema.Query) (h : w.zSchema.Domain q) (side : Bool)
    (same : withLoad d.formation y.baselineLoad =
      withLoad (probeLeg (w.zSchema.probe q h) side) y.baselineLoad) :
    let p := w.zSchema.probe q h
    OriginalGaugeFamily p.left p.right × ReductionAt d.reduction (probeLeg p side) :=
  let p := w.zSchema.probe q h
  ⟨p.gauge, reductionFromFormation d d.actual same (probe_leg_load p side)⟩

theorem licensed_probe_readback (q : w.zSchema.Query) (h : w.zSchema.Domain q) (side : Bool)
    (same : withLoad d.formation y.baselineLoad =
      withLoad (probeLeg (w.zSchema.probe q h) side) y.baselineLoad) :
    (licensedProbeLeg w q h side same).1 = (w.zSchema.probe q h).gauge ∧
    (licensedProbeLeg w q h side same).2.occurrence = d.actual.occurrence :=
  ⟨rfl, reduction_occurrence_readback d d.actual same (probe_leg_load _ side)⟩

/-- At an attained 141 raw leg the independent detected original occurrence
    supplies the reduction as soon as the two complete non-load formations
    match and the generated load is baseline. No attainment or match is
    inferred from a shared address, answer, or mere test cardinality. -/
theorem generated_reduction_iff {a : RawApplication (latticeProgramme w.base)}
    (p : MatchedEntries w a)
    (same : withLoad d.admitted.detected.occurrence.input y.baselineLoad =
      withLoad (rawGeneratedUse w p).formation y.baselineLoad) :
    Nonempty (ReductionAt d.reduction (rawGeneratedUse w p).formation) ↔
      (rawGeneratedUse w p).assembly.load = y.baselineLoad := by
  constructor
  · rintro ⟨r⟩
    exact (d.admitted.sameDomain r.occurrence).1
  · intro load
    exact ⟨reductionFromFormation d (detectedReduction d) same load⟩

end AASC.SMOriginalJoint143

#check AASC.SMOriginalJoint143.withLoad
#print axioms AASC.SMOriginalJoint143.withLoad
#check AASC.SMOriginalJoint143.restore_load
#print axioms AASC.SMOriginalJoint143.restore_load
#check AASC.SMOriginalJoint143.diagonal_gauge_iff
#print axioms AASC.SMOriginalJoint143.diagonal_gauge_iff
#check AASC.SMOriginalJoint143.reductionFromFormation
#print axioms AASC.SMOriginalJoint143.reductionFromFormation
#check AASC.SMOriginalJoint143.reduction_occurrence_readback
#print axioms AASC.SMOriginalJoint143.reduction_occurrence_readback
#check AASC.SMOriginalJoint143.reduction_load_fibre
#print axioms AASC.SMOriginalJoint143.reduction_load_fibre
#check AASC.SMOriginalJoint143.preparation_load_fibre
#print axioms AASC.SMOriginalJoint143.preparation_load_fibre
#check AASC.SMOriginalJoint143.detectedReduction
#print axioms AASC.SMOriginalJoint143.detectedReduction
#check AASC.SMOriginalJoint143.detected_occurrence_readback
#print axioms AASC.SMOriginalJoint143.detected_occurrence_readback
#check AASC.SMOriginalJoint143.detectedSupport
#print axioms AASC.SMOriginalJoint143.detectedSupport
#check AASC.SMOriginalJoint143.beforeClass
#print axioms AASC.SMOriginalJoint143.beforeClass
#check AASC.SMOriginalJoint143.afterClass
#print axioms AASC.SMOriginalJoint143.afterClass
#check AASC.SMOriginalJoint143.detected_classes_separate
#print axioms AASC.SMOriginalJoint143.detected_classes_separate
#check AASC.SMOriginalJoint143.no_load_readback
#print axioms AASC.SMOriginalJoint143.no_load_readback
#check AASC.SMOriginalJoint143.probeLeg
#print axioms AASC.SMOriginalJoint143.probeLeg
#check AASC.SMOriginalJoint143.probe_leg_load
#print axioms AASC.SMOriginalJoint143.probe_leg_load
#check AASC.SMOriginalJoint143.licensedProbeLeg
#print axioms AASC.SMOriginalJoint143.licensedProbeLeg
#check AASC.SMOriginalJoint143.licensed_probe_readback
#print axioms AASC.SMOriginalJoint143.licensed_probe_readback
#check AASC.SMOriginalJoint143.generated_reduction_iff
#print axioms AASC.SMOriginalJoint143.generated_reduction_iff
