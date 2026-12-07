import SSMOriginalPSM3ActionBinding
import MetricityOriginalUseAssembly

/-! A concrete original PSM3 native-use task, at its received source boundary.
The native call, full classified input and all call witnesses are fixed BEFORE
the answers. A presentation has its OWN original operation licence and alpha
receipt; no physical authority is inferred merely from this type.

The redescription repertoire is licensed algebraic reexpression of the SAME
literal native call/input. Continuations are the declared composable, native-
domain-admitted subtask: the next presentation and its domain receipt are actual
operands. Neither output-alpha nor next availability follows from rho.
This does not assert coverage of every A1 change of native source, every original
continuation, full neutral authority, the original seven roles, K1 or Stage5A.
Whole617 boundary AND status supports are retained, also outside the action
domain. Unavailability is never classified as a failed physical operation.
-/
namespace AASC.SMOriginalSourceMetricTask
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader
  AASC.SMOriginalPSM3ActionBinding
open AASCMetricityOriginalAssembly
open AASC.KernelReference
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R) (m : ReceivedModule p)

/-- Original source operation and full operands, not an answer-profile key. -/
structure NativeAct where
  input : SourceSite (programme p)
  inputContext : ClassifiedContext k input.val.1 input.val.2
  source : R.E input.val.1 input.val.2
  target : SourceSite (programme p)
  use : OriginalUse p input target
  outputContext : ClassifiedContext k target.val.1 target.val.2

def beforeFrame (o : NativeAct p) : SourceFrame R :=
  ⟨o.input.val.1, o.input.val.2, o.inputContext, o.source⟩

def afterFrame (o : NativeAct p) (e : R.E o.target.val.1 o.target.val.2) : SourceFrame R :=
  ⟨o.target.val.1, o.target.val.2, o.outputContext, e⟩

abbrev NativeReceipt (o : NativeAct p) (e : R.E o.target.val.1 o.target.val.2) :=
  actionGraph R (nativeCall p o.inputContext o.use) o.source e

def nativeAvailable (o : NativeAct p) : Prop := Nonempty (Σ e, NativeReceipt p o e)

abbrev WholeRecord := AASC.SMContextActionDescent.ResponseRecord p

def nativeGraph (o : NativeAct p) : Set (WholeRecord p) := fun record =>
  Nonempty (Σ e, NativeReceipt p o e ×
    PLift (AASC.SMContextActionDescent.sourceRecord p (afterFrame p o e) = record))

def rawOperation (o : NativeAct p) (a : m.carrier.Algebra) :=
  m.raw.operation a o.input o.inputContext o.target o.use o.outputContext

/-- Licence and realization are original operands of this particular display.
The source response is retained literally; equal current answers do not merge it. -/
structure Presentation where
  original : NativeAct p
  algebra : m.carrier.Algebra
  license : (rawOperation p m original algebra).License
  value : m.carrier.V algebra original.input
  realization : m.carrier.alpha algebra original.input original.source value

def sourceDomain (c : Presentation p m) : Prop :=
  (rawOperation p m c.original c.algebra).domain c.license c.value

def actionRecord (c : Presentation p m) (h : sourceDomain p m c) : WholeRecord p :=
  fun r q => Quotient.mk (replyEq p r q)
    ((rawOperation p m c.original c.algebra).WV c.license
      ((rawOperation p m c.original c.algebra).action c.license c.value h) r q)

def algebraicGraph (c : Presentation p m) : Set (WholeRecord p) :=
  fun record => ∃ h : sourceDomain p m c, actionRecord p m c h = record

theorem source_domain_exact (c : Presentation p m) :
    sourceDomain p m c ↔ nativeAvailable p c.original :=
  m.originalLaws.domain c.algebra c.original.input c.original.inputContext
    c.original.target c.original.use c.original.outputContext c.license
    c.original.source c.value c.realization

theorem action_record_is_native (c : Presentation p m) (h : sourceDomain p m c)
    (e : R.E c.original.target.val.1 c.original.target.val.2)
    (receipt : NativeReceipt p c.original e) :
    AASC.SMContextActionDescent.sourceRecord p (afterFrame p c.original e) =
      actionRecord p m c h := by
  apply funext
  intro r
  apply funext
  intro q
  exact Quotient.sound (m.originalLaws.witness c.algebra c.original.input
    c.original.inputContext c.original.target c.original.use c.original.outputContext
    c.license c.original.source c.value c.realization h e receipt r q)

theorem complete_action_graph_exact (c : Presentation p m) :
    algebraicGraph p m c = nativeGraph p c.original := by
  apply Set.ext
  intro record
  constructor
  · rintro ⟨h, eq⟩
    obtain ⟨e, receipt⟩ := (source_domain_exact p m c).mp h
    exact ⟨e, receipt, ⟨(action_record_is_native p m c h e receipt).trans eq⟩⟩
  · rintro ⟨e, receipt, eq⟩
    have h := (source_domain_exact p m c).mpr ⟨e, receipt⟩
    exact ⟨h, (action_record_is_native p m c h e receipt).symm.trans eq.down⟩

/-- The three question constructors contain entire all-probe records/graphs.
They are not a three-element substitute for the original AD family. -/
inductive Question where | before | domain | after

def Answer : Question → Type
  | .before => WholeRecord p
  | .domain => Prop
  | .after => Set (WholeRecord p)

def nativeAnswer (o : NativeAct p) : (q : Question) → Answer p q
  | .before => AASC.SMContextActionDescent.sourceRecord p (beforeFrame p o)
  | .domain => nativeAvailable p o
  | .after => nativeGraph p o

def answer (c : Presentation p m) : (q : Question) → Answer p q
  | .before => AASC.SMContextActionDescent.sourceRecord p (beforeFrame p c.original)
  | .domain => sourceDomain p m c
  | .after => algebraicGraph p m c

theorem every_original_answer_exact (c : Presentation p m) (q : Question) :
    answer p m c q = nativeAnswer p c.original q := by
  cases q with
  | before => rfl
  | domain => exact propext (source_domain_exact p m c)
  | after => exact complete_action_graph_exact p m c

theorem before_status_is_unchanged (c : Presentation p m) (r : LedgerRole)
    (q : p.AD r) (s : StatusReceipt p (beforeFrame p c.original) r q) :
    (read p (beforeFrame p c.original) r q).status s.status :=
  actual_source_status_is_reported p _ _ _ s

/-- Source identity precedes observation. Only the declared same-call algebraic
reexpression repertoire is named here, with original licences on BOTH sides. -/
def Reexpression (c d : Presentation p m) : Prop := c.original = d.original

theorem reexpression_preserves_domain (c d : Presentation p m)
    (h : Reexpression p m c d) : sourceDomain p m c ↔ sourceDomain p m d := by
  exact (source_domain_exact p m c).trans
    ((congrArg (nativeAvailable p) h).to_iff.trans (source_domain_exact p m d).symm)

theorem reexpression_preserves_complete_answers (c d : Presentation p m)
    (h : Reexpression p m c d) (q : Question) : answer p m c q = answer p m d q := by
  rw [every_original_answer_exact, every_original_answer_exact]
  exact congrArg (fun o => nativeAnswer p o q) h

/-- The ORIGINAL next-call operands are explicit. No output-alpha or next
licence/domain is inferred from the preceding rho/native graph. This is the
predeclared composable/domain-admitted continuation subtask only. -/
structure Continuation (c d : Presentation p m) where
  result : R.E c.original.target.val.1 c.original.target.val.2
  receipt : NativeReceipt p c.original result
  sameSourceFrame : afterFrame p c.original result = beforeFrame p d.original
  nextDomain : sourceDomain p m d

def continuationWarrant (c d : Presentation p m) : Prop :=
  Nonempty (Σ e, NativeReceipt p c.original e ×
    PLift (afterFrame p c.original e = beforeFrame p d.original)) ∧
  nativeAvailable p d.original

theorem continuation_uses_original_step (c d : Presentation p m)
    (step : Continuation p m c d) :
    Nonempty (SourceStep (R := R) (beforeFrame p c.original) (beforeFrame p d.original)) := by
  have actual : SourceStep (R := R) (beforeFrame p c.original)
      (afterFrame p c.original step.result) :=
    ⟨nativeCall p c.original.inputContext c.original.use, step.receipt⟩
  exact ⟨step.sameSourceFrame ▸ actual⟩

theorem continuation_has_original_warrant (c d : Presentation p m)
    (step : Continuation p m c d) : continuationWarrant p m c d :=
  ⟨⟨step.result, step.receipt, ⟨step.sameSourceFrame⟩⟩,
    (source_domain_exact p m d).mp step.nextDomain⟩

def originalAnswer (o : NativeAct p) (q : Unit ⊕ Question) :
    ProfileValue (Answer p) (NativeAct p) q → Prop :=
  match q with
  | .inl _ => fun value => value = o
  | .inr q => fun value => value = nativeAnswer p o q

theorem original_answers_determinate : DependentConservation.Determinate (originalAnswer p) := by
  intro o q a b ha hb
  cases q with
  | inl u => exact ha.trans hb.symm
  | inr q => exact ha.trans hb.symm

def task : OriginalMetricTask (Presentation p m) (Presentation p m) (NativeAct p)
    (NativeAct p) Unit Unit Question (Answer p) (Presentation p m) (NativeAct p)
    (SourceFrame R) (WholeRecord p) where
  act := id
  ground := Presentation.original
  descriptor := Presentation.original
  descriptorMeaning := id
  answers := answer p m
  qualification := fun o witness => witness.original = o ∧ sourceDomain p m witness
  originalAnswer := originalAnswer p
  originalLocal := fun c => nativeAvailable p c.original ∧
    algebraicGraph p m c = nativeGraph p c.original
  redescription := Reexpression p m
  redEdge := fun c _ d => Reexpression p m c d
  contEdge := fun c _ d => Nonempty (Continuation p m c d)
  redOriginalWarrant := fun c _ d => Reexpression p m c d ∧
    (sourceDomain p m c ↔ sourceDomain p m d) ∧
    (∀ q, answer p m c q = answer p m d q)
  contOriginalWarrant := fun c _ d => continuationWarrant p m c d
  context := beforeFrame p
  boundaryWork := fun o => AASC.SMContextActionDescent.sourceRecord p (beforeFrame p o)

theorem actual_reexpression_lifts (c : Presentation p m) : OriginalReadiness (task p m) c := by
  intro d h
  exact ⟨(), d, h, rfl⟩

theorem actual_local_test (c : Presentation p m) (available : sourceDomain p m c) :
    originalLocalTest (task p m) c := by
  refine ⟨⟨c, rfl, available⟩, ?_, ?_, actual_reexpression_lifts p m c⟩
  · intro q
    cases q with
    | inl u => rfl
    | inr q => exact every_original_answer_exact p m c q
  · exact ⟨(source_domain_exact p m c).mp available, complete_action_graph_exact p m c⟩

theorem source_domain_region_is_postfixed :
    {c : Presentation p m | sourceDomain p m c} ⊆
      originalSafetyOperator (task p m) {c | sourceDomain p m c} := by
  intro c available
  refine ⟨actual_local_test p m c available, ?_⟩
  intro t d edge
  cases t with
  | inl t =>
    have same : Reexpression p m c d := edge
    exact ⟨⟨⟨same, reexpression_preserves_domain p m c d same,
      reexpression_preserves_complete_answers p m c d same⟩, same.symm⟩,
      (reexpression_preserves_domain p m c d same).mp available⟩
  | inr t =>
    obtain ⟨step⟩ := edge
    exact ⟨continuation_has_original_warrant p m c d step, step.nextDomain⟩

theorem actual_source_use_is_licensed (c : Presentation p m) (available : sourceDomain p m c) :
    constructedLicensing (task p m) c c.original :=
  canonical_licensing_contains_every_original_sound_region (task p m)
    {c | sourceDomain p m c} (source_domain_region_is_postfixed p m) c available

/-- Positive raw incidence is an actual original licence/alpha/domain receipt,
not a finished soundness or Kernel licence input. -/
theorem actual_source_incidence (c : Presentation p m) (available : sourceDomain p m c) :
    ∃ o witness, (task p m).qualification o witness :=
  ⟨c.original, c, rfl, available⟩

theorem actual_source_kernel_and_licensing (c : Presentation p m)
    (available : sourceDomain p m c) :
    AASC.Instances.KernelPaper.Manuscript.DerivedKernelRoles
      (ObjecthoodNecessity.canonicalRegime (originalIncidence (task p m))) ∧
    constructedLicensing (task p m) c c.original ∧ FiveLicensingConclusions (task p m) := by
  have received := kernel_ametric_canonical_metric_licensing (task p m)
    (original_answers_determinate p) (actual_source_incidence p m c available)
  exact ⟨received.1, actual_source_use_is_licensed p m c available, received.2.2.2.2.2⟩

theorem missing_original_source_domain_is_not_licensed (c : Presentation p m)
    (unavailable : ¬ nativeAvailable p c.original) :
    ∀ descriptor, ¬ constructedLicensing (task p m) c descriptor := by
  apply L5_licensing_cannot_supply_a_missing_original_incidence (task p m) c
  rintro ⟨witness, same, available⟩
  apply unavailable
  have sameOrigin : witness.original = c.original := same
  exact sameOrigin ▸ (source_domain_exact p m witness).mp available

end AASC.SMOriginalSourceMetricTask
