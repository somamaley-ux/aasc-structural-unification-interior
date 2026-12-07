import SSMOriginalNetworkInterface147Validation
import SSMOriginalReceivingA1BasisPorts
import SSMOriginalReceivingR6Carrier

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalOwnerAttachment148

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.OperationalSR AASCKleinGordon.StructuralSM
open AASCKleinGordon.CanonicalLicensing.SRIntegration (srEventCoordinates)
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.SourceForwardGauge
open SSMOriginalReceivingRawResponseGrammar (baseGate)
open SSMOriginalReceivingNeutralHistories
open SSMOriginalReceivingNeutralBasisHistories (BoundaryReference actual_fixed_boundary_reference_readback)
open SSMOriginalReceivingA1BasisPorts (AdmittedPresentation ports)
open SSMOriginalReceivingR3Interfaces (interface_source_positive)
open SSMOriginalReceivingR6Carrier (roleHistory roleSupport partialAssignment carrier
  actual_partial_assignment_on_participating_stage no_default_assignment_outside_support)
open AASC.SMOriginalSpatial145
open AASC.SMOriginalNetworkInterface147 (halfInterface marked_cut_active)
open AASC.SMOriginalRawHistoryPreparedAssociationIndependent731b (Source rawPrepared)

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Enrich" => AASC.SMOriginalNetworkInterface147.currentNeutral a s Ω n I
local notation "Half" => ([SourceOperation.old (NetworkOperation.extend (1/2 : ℝ))] : List (SourceOperation Ω n))
local notation "Presentation" => AdmittedPresentation a s Ω n I
local notation "Forget" => forgetHistory a s Ω n I

/-- Build both original enriched A1 presentations from the same source,
    using the original gate equivalence on the actual R3 half-extension. -/
def presentedEndpoints (x : RawFormedFieldSource a s Ω n I) (positive : baseGate a s Ω n x.base) :
    Presentation × Presentation := by
  let before : NeutralHistory a s Ω n I := ⟨Enrich x, []⟩
  let after : NeutralHistory a s Ω n I := ⟨Enrich x, Half⟩
  let edge := halfInterface a s Ω n I x positive
  exact ⟨⟨before,(actual_history_gate_raw_square a s Ω n I before).2
      (interface_source_positive a s Ω n I edge)⟩,
    ⟨after,(actual_history_gate_raw_square a s Ω n I after).2 edge.positive⟩⟩

theorem endpoint_readback (law : LocalLaw.LocalLawParameters)
    (x : RawFormedFieldSource a s Ω n I) (positive : baseGate a s Ω n x.base) :
    let pair := presentedEndpoints a s Ω n I x positive
    Forget pair.1.val = neutralTrace a s Ω n I (Enrich x) [] ∧
      Forget pair.2.val = neutralTrace a s Ω n I (Enrich x) Half ∧
      pair.1.val.original = Enrich x ∧ pair.2.val.original = Enrich x ∧
      (ports a s Ω n I law pair.1.val).transport Half =
        some (ports a s Ω n I law pair.2.val).comparison ∧
      (ports a s Ω n I law pair.2.val).particleApplicability =
        SSMOriginalReceivingA1BasisPorts.ParticleApplicability.noOccupiedParticleClaim := by
  let pair := presentedEndpoints a s Ω n I x positive
  have positiveAfter : enrichedGate a s Ω n I
      (SSMOriginalReceivingNeutralHistories.append a s Ω n I pair.1.val Half) := pair.2.property
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl⟩
  change SSMOriginalReceivingA1BasisPorts.transport a s Ω n I law pair.1.val Half = _
  unfold SSMOriginalReceivingA1BasisPorts.transport
  exact if_pos positiveAfter

/-- Feed the original KG preparation constructor its actual raw-history
    receipt and the admitted metric operand of the full network at this input. -/
def preparationSource (p : Presentation) : Source a Ω :=
  ⟨⟨p.val.original.native,p.property.1.1⟩,p.val.original.old.data.metric⟩

theorem preparation_readback (p : Presentation) :
    (preparationSource a s Ω n I p).history.val = p.val.original.native ∧
      (rawPrepared a Ω (preparationSource a s Ω n I p)).act = p.val.original.old.data.metric :=
  ⟨rfl,rfl⟩

variable (z : GenerationPacket.EdgePhases I) (F : GenerationPacket.OriginalFamilyBasis I)
  (μ : {r : ℝ // 0 < r}) (j : Fin (n+1)) (t : Set.Icc (0 : ℝ) 1)
  (hp : markedPoint a s Ω n I z F μ j t ∈ Ω)

local notation "X" => atMarkedSite a s Ω n I z F μ j t hp

def markedFull : Presentation × Presentation :=
  presentedEndpoints a s Ω n I X (actual_occupied_function_source_gate a s Ω n I z F μ _ hp)

def markedCut (J : Opens CoordinatePoint) : Presentation × Presentation :=
  presentedEndpoints a s Ω n I (cutSource J X)
    (actual_occupied_function_source_gate a s Ω n I z F μ _ hp)

local notation "Full" => markedFull a s Ω n I z F μ j t hp
local notation "Cut" => markedCut a s Ω n I z F μ j t hp
local notation "Yukawa" => representedChargedParameters a s Ω n I (Enrich X)
local notation "SourceOf" => preparationSource a s Ω n I

/-- The uncut initial operand is literally the registered original before
    stage, including the charged parameters of its own enriched family. -/
theorem full_initial_registered (law : LocalLaw.LocalLawParameters) :
    Forget Full.1.val = roleHistory a s Ω n I Yukawa .before ∧
      partialAssignment a s Ω n I law Yukawa (Forget Full.1.val) =
        some (carrier a s Ω n I law Yukawa (Forget Full.1.val)) :=
  ⟨rfl,actual_partial_assignment_on_participating_stage a s Ω n I law Yukawa .before⟩

/-- The old half-extension is outside every three-stage R6 support. Its
    first instruction differs from the native perturbation and restoration. -/
theorem post_outside (x : RawFormedFieldSource a s Ω n I) (positive : baseGate a s Ω n x.base)
    (Y : ChargedSM.YukawaParameters I) (law : LocalLaw.LocalLawParameters) :
    let post := Forget (presentedEndpoints a s Ω n I x positive).2.val
    post ∉ roleSupport a s Ω n I Y ∧ partialAssignment a s Ω n I law Y post = none := by
  let post := Forget (presentedEndpoints a s Ω n I x positive).2.val
  have outside : post ∉ roleSupport a s Ω n I Y := by
    rintro ⟨stage,equal⟩
    have first := congrArg (fun h : MixedHistory a s Ω n I =>
      match h.program with
      | SourceOperation.old _ :: _ => true
      | _ => false) equal
    cases stage <;> cases first
  exact ⟨outside,no_default_assignment_outside_support a s Ω n I law Y post outside⟩

/-- The same proper cut removes the original initial R6 registration while
    retaining both admitted A1 presentations and the whole prequotient KG
    preparation. Every original R6 role has the uncut prepared initial region. -/
theorem prepared_registration_separation (law : LocalLaw.LocalLawParameters) :
    ∃ (J : Opens CoordinatePoint) (q : CoordinatePoint), J ≤ Ω ∧ (X).point ∈ J ∧
      q ∈ Ω ∧ q 0 = (X).point 0 ∧ (X).point 1 < q 1 ∧
      srEventCoordinates.symm q ∈ (Forget Full.1.val).original.old.data.region ∧
      srEventCoordinates.symm q ∉ (Forget (Cut J).1.val).original.old.data.region ∧
      SourceOf Full.1 = SourceOf (Cut J).1 ∧
      rawPrepared a Ω (SourceOf Full.1) = rawPrepared a Ω (SourceOf (Cut J).1) ∧
      (∀ Y : ChargedSM.YukawaParameters I,
        partialAssignment a s Ω n I law Y (Forget (Cut J).1.val) = none) ∧
      ¬ ∃ classify : _ → Prop,
        (classify (rawPrepared a Ω (SourceOf Full.1)) ↔
          Forget Full.1.val ∈ roleSupport a s Ω n I Yukawa) ∧
        (classify (rawPrepared a Ω (SourceOf (Cut J).1)) ↔
          Forget (Cut J).1.val ∈ roleSupport a s Ω n I Yukawa) := by
  obtain ⟨J,q,sub,mark,inside,time,larger,_,yes,no,_⟩ :=
    marked_spatial_execution a s Ω n I z F μ j t hp
  have outside (Y : ChargedSM.YukawaParameters I) :
      Forget (Cut J).1.val ∉ roleSupport a s Ω n I Y := by
    rintro ⟨stage,equal⟩
    have retained : srEventCoordinates.symm q ∈
        (roleHistory a s Ω n I Y stage).original.old.data.region := by
      cases stage <;> exact Set.mem_univ _
    rw [equal] at retained
    exact no retained
  refine ⟨J,q,sub,mark,inside,time,larger,yes,no,rfl,rfl,?_,?_⟩
  · intro Y
    exact no_default_assignment_outside_support a s Ω n I law Y _ (outside Y)
  · rintro ⟨classify,full,cut⟩
    have before : Forget Full.1.val ∈ roleSupport a s Ω n I Yukawa := ⟨.before,rfl⟩
    exact outside Yukawa (cut.mp (full.mpr before))

/-- The actual future-use contrast of the cut R3 execution is visible in
    the original word-indexed A1 boundary classification. -/
theorem marked_classification_differs (J : Opens CoordinatePoint) (law : LocalLaw.LocalLawParameters) :
    (ports a s Ω n I law (Cut J).1.val).classification ≠
      (ports a s Ω n I law (Cut J).2.val).classification := by
  obtain ⟨word,contrast⟩ := (marked_cut_active a s Ω n I z F μ j t hp J).2
  intro equal
  have read (p : Presentation) :
      ((ports a s Ω n I law p.val).classification word).qualification = true ↔
        historyGate a s Ω n I (appendHistory a s Ω n I (Forget p.val) word) :=
    ((actual_fixed_boundary_reference_readback a s Ω n I p.val word).2).trans
      (actual_history_gate_raw_square a s Ω n I
        (SSMOriginalReceivingNeutralHistories.append a s Ω n I p.val word))
  have same := congrArg BoundaryReference.qualification (congrFun equal word)
  apply contrast
  exact (read (Cut J).1).symm.trans
    ((Iff.of_eq (congrArg (fun b : Bool => b = true) same)).trans (read (Cut J).2))

/-- At any actual arrow of the fixed 553 site, one readout of its preserved
    classification cannot be both complete future-word classifications.
    The arrow's licensed boundary scope remains its own. -/
theorem fixed_arrow_full_classification_excluded
    {Interior : Type} {D : Interior} (y : AASC.SMA5.OriginalYD Interior D)
    {U V : y.roles.Domain} {p : y.a1.Presentation U} {r : y.a1.Presentation V}
    (arrow : AASC.SMA5.A1SourceArrow y.a1 U V p r)
    (J : Opens CoordinatePoint) (law : LocalLaw.LocalLawParameters) :
    ¬ ∃ read : (y.a1.values arrow.interface).classification →
        List (SourceOperation Ω n) → BoundaryReference,
      read (y.a1.sourceReading arrow.interface p).classification =
        (ports a s Ω n I law (Cut J).1.val).classification ∧
      read (y.a1.targetReading arrow.interface r).classification =
        (ports a s Ω n I law (Cut J).2.val).classification := by
  rintro ⟨read,before,after⟩
  obtain ⟨_,_,_,_,_,same,_⟩ := arrow.preserves
  exact marked_classification_differs a s Ω n I z F μ j t hp J law
    (before.symm.trans ((congrArg read same).trans after))

end AASC.SMOriginalOwnerAttachment148

#check AASC.SMOriginalOwnerAttachment148.presentedEndpoints
#print axioms AASC.SMOriginalOwnerAttachment148.presentedEndpoints
#check AASC.SMOriginalOwnerAttachment148.endpoint_readback
#print axioms AASC.SMOriginalOwnerAttachment148.endpoint_readback
#check AASC.SMOriginalOwnerAttachment148.preparationSource
#print axioms AASC.SMOriginalOwnerAttachment148.preparationSource
#check AASC.SMOriginalOwnerAttachment148.preparation_readback
#print axioms AASC.SMOriginalOwnerAttachment148.preparation_readback
#check AASC.SMOriginalOwnerAttachment148.markedFull
#print axioms AASC.SMOriginalOwnerAttachment148.markedFull
#check AASC.SMOriginalOwnerAttachment148.markedCut
#print axioms AASC.SMOriginalOwnerAttachment148.markedCut
#check AASC.SMOriginalOwnerAttachment148.full_initial_registered
#print axioms AASC.SMOriginalOwnerAttachment148.full_initial_registered
#check AASC.SMOriginalOwnerAttachment148.post_outside
#print axioms AASC.SMOriginalOwnerAttachment148.post_outside
#check AASC.SMOriginalOwnerAttachment148.prepared_registration_separation
#print axioms AASC.SMOriginalOwnerAttachment148.prepared_registration_separation
#check AASC.SMOriginalOwnerAttachment148.marked_classification_differs
#print axioms AASC.SMOriginalOwnerAttachment148.marked_classification_differs
#check AASC.SMOriginalOwnerAttachment148.fixed_arrow_full_classification_excluded
#print axioms AASC.SMOriginalOwnerAttachment148.fixed_arrow_full_classification_excluded
