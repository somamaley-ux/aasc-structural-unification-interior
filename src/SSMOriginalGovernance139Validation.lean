import SSMOriginalSequencing137Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASCKleinGordon.StructuralSM.PhysicalOperative.MarkedGovernance139

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136
open AASCKleinGordon.StructuralSM.PhysicalOperative.PhysicalSequence137
open SSMOriginalReceivingRawResponseGrammar

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]
variable (z : GenerationPacket.EdgePhases I) (F : GenerationPacket.OriginalFamilyBasis I)
variable (μ : {r : ℝ // 0 < r}) (j : Fin (n+1)) (t : Set.Icc (0 : ℝ) 1)
variable (hp : markedPoint a s Ω n I z F μ j t ∈ Ω)
local notation "X" => atMarkedSite a s Ω n I z F μ j t hp
local notation "Y" => extendedEndpoint a s Ω n I X

/-- Invert the physical receiver label before execution at the actual marked
    input. The complete result, including failure and its position, is now
    determined by the tail at the very same original comparison's successor. -/
theorem labelled_continuation (initial tail : List (RawFieldOperation Ω n))
    (label : entireFieldReceiverCode Ω n (X).point initial = [.compare fieldEntryProbe (1/2)]) :
    initial = [.compare fieldEntryProbe (1/2)] ∧
    rawFieldRun a s Ω n I (initial ++ tail) X = rawFieldRun a s Ω n I tail Y ∧
    rawFieldFailure a s Ω n I (initial ++ tail) X =
      (rawFieldFailure a s Ω n I tail Y).map Nat.succ := by
  have fixed := (singleton_comparison_encoding_iff Ω n (X).point initial).mp label
  subst initial
  refine ⟨rfl, ?_, ?_⟩
  · change (rawFieldExecute a s Ω n I (.compare fieldEntryProbe (1/2)) X).bind
      (rawFieldRun a s Ω n I tail) = _
    rw [marked_comparison_step a s Ω n I z F μ j t hp, Option.bind_some]
  · change (match rawFieldExecute a s Ω n I (.compare fieldEntryProbe (1/2)) X with
      | none => some 0
      | some y => (rawFieldFailure a s Ω n I tail y).map Nat.succ) = _
    rw [marked_comparison_step a s Ω n I z F μ j t hp]

end AASCKleinGordon.StructuralSM.PhysicalOperative.MarkedGovernance139

namespace AASC.SMOriginalGovernance139

open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMA4Origin AASC.SMA4Retention
open AASC.SMChargeAttachment AASC.SMAbelianAction AASC.SMAuthoritativeRatio
open AASC.SMLatticeSource AASC.SMLatticeResidual AASC.SMLatticeComparison
open AASC.SMLatticeContinuation AASC.SMOriginalQualifiedPhaseInterpreter072

variable {I : Type} {D : I} {y : OriginalYD I D}

section Walk

variable {k : OriginalParticleInputs y} {R : ResponseGraphs k} {f : Formation y}
  {p : Programme R f} {J : OriginalSourceRelations p} {t : OriginalFiniteTest y}
  {nodes : (i : Fin t.localCount) → PathNode R t i}

/-- An edge record is copied from a traversed constructor, including its actual
    dependent source action and the particle-correspondence receipt on that action. -/
structure TraversedEdge (R : ResponseGraphs k) {f : Formation y} (p : Programme R f)
    (J : OriginalSourceRelations p) (t : OriginalFiniteTest y)
    (nodes : (i : Fin t.localCount) → PathNode R t i) where
  edge : Fin t.edgeCount
  step : SourceStep (nodeFrame R (nodes (t.start edge))) (nodeFrame R (nodes (t.finish edge)))
  persistence : J.particleCorrespondence (nodeFrame R (nodes (t.start edge)))
    (nodeFrame R (nodes (t.finish edge))) step

def traversed {i l : Fin t.localCount} (walk : SourceWalk R p J t nodes i l) :
    List (TraversedEdge R p J t nodes) := by
  induction walk with
  | identity _ => exact []
  | edge e step persistence => exact [⟨e, step, persistence⟩]
  | compose _ _ left right => exact left ++ right

/-- A directed change of the supplied Boolean mark yields an actual edge on
    this walk with that change. No decidability of any source domain is used. -/
def crossingOnWalk {i l : Fin t.localCount} (walk : SourceWalk R p J t nodes i l)
    (mark : Fin t.localCount → Bool) (fromMark : mark i = true) (toMark : mark l = false) :
    {x : TraversedEdge R p J t nodes // x ∈ traversed walk ∧
      mark (t.start x.edge) = true ∧ mark (t.finish x.edge) = false} := by
  induction walk with
  | identity _ => exact Bool.noConfusion (fromMark.symm.trans toMark)
  | edge e step persistence =>
    exact ⟨⟨e, step, persistence⟩, List.Mem.head _, fromMark, toMark⟩
  | @compose first mid last left right ihLeft ihRight =>
    cases atMid : mark mid with
    | false =>
      obtain ⟨x, member, before, after⟩ := ihLeft fromMark atMid
      exact ⟨x, List.mem_append_left _ member, before, after⟩
    | true =>
      obtain ⟨x, member, before, after⟩ := ihRight atMid toMark
      exact ⟨x, List.mem_append_right _ member, before, after⟩

/-- Apply to either complete original packet path. Its own endpoint equations
    move marks on the raw output frames to the actual visited path nodes. -/
def crossingOnPath {left right : SourceFrame R} (path : SourcePath R p J left right)
    (mark : SourceFrame R → Bool) (fromMark : mark left = true) (toMark : mark right = false) :
    {x : TraversedEdge R p J path.test path.nodes // x ∈ traversed path.walk ∧
      mark (nodeFrame R (path.nodes (path.test.start x.edge))) = true ∧
      mark (nodeFrame R (path.nodes (path.test.finish x.edge))) = false} :=
  crossingOnWalk path.walk (fun i => mark (nodeFrame R (path.nodes i)))
    ((congrArg mark path.leftEndpoint).trans fromMark)
    ((congrArg mark path.rightEndpoint).trans toMark)

end Walk

variable {d : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d.particles}
  (w : CurrentOwner d o)

local notation "P" => programme w.base
local notation "S" => state w.base
local notation "E" => encoding w.base
local notation "L" => latticeProgramme w.base
local notation "Pack" => baselinePacket P S E L w.J w.dSchema w.baseline
local notation "Perf" => NativePerformance P S E L w.J w.value w.a w.sectors w.product w.coupled w.dSchema w.nativeLattice
local notation "Before" => beforeSource P S E L w.J
local notation "After" => afterSource P S E L w.J
local notation "BN" => beforeNative P S E L w.J w.value w.a w.sectors w.product w.coupled w.dSchema w.nativeLattice
local notation "AN" => afterNative P S E L w.J w.value w.a w.sectors w.product w.coupled w.dSchema w.nativeLattice

/-- Forward existence uses the original four-lift performance constructor.
    Reverse receipt recovery transports along equality of the request itself. -/
theorem performance_image_at_request (r : w.dSchema.Request w.baseline) :
    Nonempty (w.dSchema.Domain w.baseline r) ↔ ∃ u : Perf, u.request = r := by
  constructor
  · rintro ⟨h⟩
    obtain ⟨u, same, _⟩ := every_original_admitted_continuation_has_native_performance
      P S E L w.J w.value w.a w.sectors w.product w.coupled w.dSchema w.nativeLattice r h
    exact ⟨u, same⟩
  · rintro ⟨u, same⟩
    exact ⟨Eq.mp (congrArg (w.dSchema.Domain w.baseline) same) u.domain⟩

/-- A proof that the actual receipt fibre is empty excludes precisely all
    performances at this request. This equivalence does not decide the fibre. -/
theorem no_performance_at_request_iff (r : w.dSchema.Request w.baseline) :
    (∀ u : Perf, u.request ≠ r) ↔ ¬ Nonempty (w.dSchema.Domain w.baseline r) := by
  constructor
  · intro outside admitted
    obtain ⟨u, same⟩ := (performance_image_at_request w r).mp admitted
    exact outside u same
  · intro outside u same
    exact outside ((performance_image_at_request w r).mpr ⟨u, same⟩)

/-- Either one-sided change across the original packet excludes that packet
    from the image of every admitted request on this very owner. -/
theorem comparison_change_excludes_packet (packet : SourcePacket P S E L w.J)
    (change : (Before packet ∧ ¬ After packet) ∨ (¬ Before packet ∧ After packet)) :
    ∀ (r : w.dSchema.Request w.baseline) (h : w.dSchema.Domain w.baseline r),
      Pack r h ≠ packet := by
  intro r h same
  have keep : Before (Pack r h) ↔ After (Pack r h) :=
    (w.qualification.sr3 .deformation).2 r h
  rw [same] at keep
  rcases change with ⟨yes, no⟩ | ⟨no, yes⟩
  · exact no (keep.mp yes)
  · exact no (keep.mpr yes)

/-- Even independently supplied four-lift performances compare consistently
    when they carry the SAME original request and Type-valued domain receipt.
    Neither proof irrelevance for receipts nor equality of native lifts is used. -/
theorem comparison_across_performances (u v : Perf)
    (key : (⟨u.request, u.domain⟩ : Σ r, w.dSchema.Domain w.baseline r) =
      ⟨v.request, v.domain⟩) :
    BN u ↔ AN v := by
  have packets := congrArg (fun x : Σ r, w.dSchema.Domain w.baseline r => Pack x.1 x.2) key
  change Pack u.request u.domain = Pack v.request v.domain at packets
  have keep : Before (Pack v.request v.domain) ↔ After (Pack v.request v.domain) :=
    (w.qualification.sr3 .deformation).2 v.request v.domain
  have sourceBefore := before_native_is_original_source_comparison P S E L w.J
    w.value w.a w.sectors w.product w.coupled w.dSchema w.nativeLattice u
  have sourceAfter := after_native_is_original_source_comparison P S E L w.J
    w.value w.a w.sectors w.product w.coupled w.dSchema w.nativeLattice v
  change Before (Pack u.request u.domain) ↔ BN u at sourceBefore
  rw [packets] at sourceBefore
  exact sourceBefore.symm.trans (keep.trans sourceAfter)

/-- All four selectors refer to the original packet at the given receipt. -/
def endpoint (r : w.dSchema.Request w.baseline) (h : w.dSchema.Domain w.baseline r)
    (after right : Bool) : RawApplication L :=
  match after, right with
  | false, false => (Pack r h).beforeLeft
  | false, true => (Pack r h).beforeRight
  | true, false => (Pack r h).afterLeft
  | true, true => (Pack r h).afterRight

/-- The side supplied by the caller fixes both ends of a single original
    walk. Each raw frame contains its source output index, origin and value. -/
def endpointPath (r : w.dSchema.Request w.baseline) (h : w.dSchema.Domain w.baseline r)
    (right : Bool) :
    SourcePath _ P w.J (rawFrame P S E L (endpoint w r h false right))
      (rawFrame P S E L (endpoint w r h true right)) := by
  cases right with
  | false => exact (Pack r h).leftPath
  | true => exact (Pack r h).rightPath

/-- The actual original operation arity characterizes neutral kind on any
    of the four endpoints. Neither the side nor neutral kind is presumed. -/
theorem endpoint_neutral_iff_no_operand (r : w.dSchema.Request w.baseline)
    (h : w.dSchema.Domain w.baseline r) (after right : Bool) :
    (endpoint w r h after right).kind = .neutral ↔
      ¬ Nonempty (Operand (endpoint w r h after right).kind) := by
  generalize (endpoint w r h after right).kind = tag
  cases tag with
  | neutral =>
    constructor
    · rintro _ ⟨x⟩
      exact Empty.elim x
    · intro _
      rfl
  | dual =>
    constructor
    · intro impossible
      cases impossible
    · intro empty
      exact (empty ⟨()⟩).elim
  | composition =>
    constructor
    · intro impossible
      cases impossible
    · intro empty
      exact (empty ⟨false⟩).elim

open AASC.SMOriginalCodecComparison059 AASC.SMOriginalApplicationComparisonIncidence061
open AASC.SMOriginalFixedOwnerNeutralLeg137
local notation "B" => w.base.base

/-- When an actual leg is registered at the entire original packet endpoint
    and its original operand fibre is empty, recover the 583 comparison and
    its side with that joint's arguments and application-domain receipt. -/
def registeredEndpointIncidence (r : w.dSchema.Request w.baseline)
    (h : w.dSchema.Domain w.baseline r) (after right : Bool)
    (j : AASC.SMOriginalSharedMemberJoint062.Joint B)
    (l : AASC.SMOriginalSharedMemberJoint062.leg B j)
    (x : AASC.SMOriginalSharedMemberJoint062.sharedArgs B j)
    (ok : AASC.SMOriginalSharedMemberJoint062.jointAD B j x)
    (hit : applicationAt w j l x ok = some (endpoint w r h after right))
    (noOperand : ¬ Nonempty (Operand (endpoint w r h after right).kind)) :
    Σ pair : PairSlots B, PLift (j = .old (.paired pair)) ×
      (Σ args : pair.Args, Σ admitted : pair.AD args,
        PLift ((pair.comparison args admitted).left = endpoint w r h after right) ⊕
        PLift ((pair.comparison args admitted).right = endpoint w r h after right)) :=
  invertNeutralLeg w j l x ok (endpoint w r h after right)
    ((endpoint_neutral_iff_no_operand w r h after right).mpr noOperand) hit

end AASC.SMOriginalGovernance139

#check AASCKleinGordon.StructuralSM.PhysicalOperative.MarkedGovernance139.labelled_continuation
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.MarkedGovernance139.labelled_continuation
#check AASC.SMOriginalGovernance139.TraversedEdge
#print axioms AASC.SMOriginalGovernance139.TraversedEdge
#check AASC.SMOriginalGovernance139.traversed
#print axioms AASC.SMOriginalGovernance139.traversed
#check AASC.SMOriginalGovernance139.crossingOnWalk
#print axioms AASC.SMOriginalGovernance139.crossingOnWalk
#check AASC.SMOriginalGovernance139.crossingOnPath
#print axioms AASC.SMOriginalGovernance139.crossingOnPath
#check AASC.SMOriginalGovernance139.performance_image_at_request
#print axioms AASC.SMOriginalGovernance139.performance_image_at_request
#check AASC.SMOriginalGovernance139.no_performance_at_request_iff
#print axioms AASC.SMOriginalGovernance139.no_performance_at_request_iff
#check AASC.SMOriginalGovernance139.comparison_change_excludes_packet
#print axioms AASC.SMOriginalGovernance139.comparison_change_excludes_packet
#check AASC.SMOriginalGovernance139.comparison_across_performances
#print axioms AASC.SMOriginalGovernance139.comparison_across_performances
#check AASC.SMOriginalGovernance139.endpoint
#print axioms AASC.SMOriginalGovernance139.endpoint
#check AASC.SMOriginalGovernance139.endpointPath
#print axioms AASC.SMOriginalGovernance139.endpointPath
#check AASC.SMOriginalGovernance139.endpoint_neutral_iff_no_operand
#print axioms AASC.SMOriginalGovernance139.endpoint_neutral_iff_no_operand
#check AASC.SMOriginalGovernance139.registeredEndpointIncidence
#print axioms AASC.SMOriginalGovernance139.registeredEndpointIncidence
