import SSMOriginalOwner146Validation
import SSMA2OriginalInterfaceReception

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalNetworkInterface147

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing.SRIntegration (srEventCoordinates)
open AASCKleinGordon.OperationalSR AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.SourceForwardGauge
open AASCKleinGordon.StructuralSM.SourceForwardTransport
open SSMOriginalReceivingRawResponseGrammar SSMOriginalReceivingR3Interfaces
open SSMOriginalReceivingWholeContexts SSMOriginalReceivingWholeRestoration
open AASC.SMOriginalSpatial145

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

/-- Read the current apparatus from the retained base and the original family
    operands from the retained cargo at this very field occurrence. -/
def currentNeutral (x : RawFormedFieldSource a s Ω n I) : NeutralSource a s Ω n I :=
  PhysicalOperative.currentNeutral a s Ω n I (fieldProjection a s Ω n I x)

local notation "Enriched" => currentNeutral a s Ω n I
local notation "W" => ([SourceOperation.old (NetworkOperation.extend (1/2 : ℝ))] : List (SourceOperation Ω n))

theorem currentNeutral_readback (x : RawFormedFieldSource a s Ω n I) :
    fromRetained a s Ω n (neutralToRaw a s Ω n I (Enriched x)) = x.base ∧
      (Enriched x).phases = x.neutralCargo.phases ∧ (Enriched x).basis = x.neutralCargo.basis ∧
      (Enriched x).massScale = x.neutralCargo.massScale := ⟨rfl,rfl,rfl,rfl⟩

/-- The original enriched runner executes the old half-extension on the
    entire network and recovers the entire enriched successor. -/
theorem half_run (x : RawFormedFieldSource a s Ω n I) :
    sourceRun a s Ω n I W (Enriched x) = some (Enriched (extendedEndpoint a s Ω n I x)) := by
  have nonneg : 0 ≤ (1/2 : ℝ) := by norm_num
  simp only [sourceRun, neutralExecute, RetainedSource.execute, networkOperation, networkDataOperation]
  rewrite [if_pos nonneg]
  rfl

def halfInterface (x : RawFormedFieldSource a s Ω n I) (positive : baseGate a s Ω n x.base) :
    Interface a s Ω n I (neutralTrace a s Ω n I (Enriched x) [])
      (neutralTrace a s Ω n I (Enriched x) W) :=
  actualSourceInterface a s Ω n I (Enriched x) (Enriched (extendedEndpoint a s Ω n I x))
    [] W positive (half_run a s Ω n I x)

variable (z : GenerationPacket.EdgePhases I) (F : GenerationPacket.OriginalFamilyBasis I)
  (μ : {r : ℝ // 0 < r}) (j : Fin (n+1)) (t : Set.Icc (0 : ℝ) 1)
  (hp : markedPoint a s Ω n I z F μ j t ∈ Ω)

local notation "X" => atMarkedSite a s Ω n I z F μ j t hp
local notation "Y" => extendedEndpoint a s Ω n I X
local notation "R3Before" => (fun x : RawFormedFieldSource a s Ω n I => neutralTrace a s Ω n I (Enriched x) [])
local notation "R3After" => (fun x : RawFormedFieldSource a s Ω n I => neutralTrace a s Ω n I (Enriched x) W)

/-- Obtain data in the original R3 interface type at the cut marked source.
    The positive gate is derived from its own original occupied preparation. -/
def marked_cut_interface (J : Opens CoordinatePoint) :
    Interface a s Ω n I (R3Before (cutSource J X)) (R3After (cutSource J X)) :=
  halfInterface a s Ω n I (cutSource J X)
    (actual_occupied_function_source_gate a s Ω n I z F μ _ hp)

/-- The comparison keeps its label. Its attained field successor and the
    enriched old leg read back the same whole current source. The R3 history
    retains its initial old network, while its runner reaches the final one. -/
theorem marked_cut_graph (J : Opens CoordinatePoint) :
    (rawFieldExecute a s Ω n I (.compare fieldEntryProbe (1/2)) (cutSource J X)).map
        (currentNeutral a s Ω n I) = sourceRun a s Ω n I W (Enriched (cutSource J X)) ∧
      sourceRun a s Ω n I W (Enriched (cutSource J X)) = some (Enriched (cutSource J Y)) ∧
      runWord a s Ω n I W (R3After (cutSource J X)).original =
        some (neutralToRaw a s Ω n I (Enriched (cutSource J Y))) ∧
      (R3After (cutSource J X)).original.old = (cutSource J X).base.old ∧
      (neutralToRaw a s Ω n I (Enriched (cutSource J Y))).old = (cutSource J Y).base.old ∧
      (cutSource J Y).potential = (X).potential := by
  have run : sourceRun a s Ω n I W (Enriched (cutSource J X)) = some (Enriched (cutSource J Y)) :=
    half_run a s Ω n I (cutSource J X)
  refine ⟨?_,run,?_,rfl,rfl,rfl⟩
  · simp only [cut_compare, marked_comparison_step a s Ω n I z F μ j t hp, run, Option.map_some]
  · exact (source_run_raw_square a s Ω n I W (Enriched (cutSource J X))).symm.trans
      (congrArg (Option.map (neutralToRaw a s Ω n I)) run)

theorem marked_cut_boundary (J : Opens CoordinatePoint) (law : LocalLaw.LocalLawParameters) :
    (marked_cut_interface a s Ω n I z F μ j t hp J).word = W ∧
      (R3After (cutSource J X)).original = (R3Before (cutSource J X)).original ∧
      profile a s Ω n I law (R3After (cutSource J X)) =
        shiftProfile a s Ω n I W (profile a s Ω n I law (R3Before (cutSource J X))) ∧
      historyFirstFailure a s Ω n I (R3Before (cutSource J X)) = none ∧
      historyFirstFailure a s Ω n I (R3After (cutSource J X)) = none :=
  ⟨rfl, actual_interface_joint_boundary a s Ω n I law
    (marked_cut_interface a s Ω n I z F μ j t hp J)⟩

theorem marked_cut_frame (J : Opens CoordinatePoint) (frame : LocalFrame a s Ω n I)
    (value : ChargedSM.LawAlgebra I) :
    partialFrameTransport a s Ω n I frame (R3Before (cutSource J X)) W value =
      some (lawTransport a s Ω n I frame (R3Before (cutSource J X)) (R3After (cutSource J X)) value) :=
  original_interface_physical_transport_square a s Ω n I frame
    (Enriched (cutSource J X)) (Enriched (cutSource J Y)) [] W
    (actual_occupied_function_source_gate a s Ω n I z F μ _ hp)
    (half_run a s Ω n I (cutSource J X)) value

/-- The original future window request fails on the initial network and
    succeeds after this half-extension, both on the same spatially cut branch. -/
theorem marked_cut_active (J : Opens CoordinatePoint) :
    ActiveInterface a s Ω n I (R3Before (cutSource J X)) (R3After (cutSource J X)) := by
  let probe : SourceOperation Ω n := .old (.restrict 1 (3/2))
  have tooLong : ¬ ((cutSource J X).base.old.data.lo ≤ 1 ∧ (1 : ℝ) ≤ 3/2 ∧
      (3/2 : ℝ) ≤ (cutSource J X).base.old.data.hi) := by
    change ¬ ((0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 3/2 ∧ (3/2 : ℝ) ≤ 1)
    norm_num
  have fits : (cutSource J Y).base.old.data.lo ≤ 1 ∧ (1 : ℝ) ≤ 3/2 ∧
      (3/2 : ℝ) ≤ (cutSource J Y).base.old.data.hi := by
    change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 3/2 ∧ (3/2 : ℝ) ≤ 1 + 1/2
    norm_num
  have pre : sourceRun a s Ω n I [probe] (Enriched (cutSource J X)) = none := by
    simp only [probe, sourceRun, neutralExecute, RetainedSource.execute, neutralToRaw, currentNeutral,
      PhysicalOperative.currentNeutral, fieldProjection, networkOperation, networkDataOperation,
      if_neg tooLong, Option.map_none, Option.bind_none]
  have post : (sourceRun a s Ω n I [probe] (Enriched (cutSource J Y))).isSome = true := by
    simp only [probe, sourceRun, neutralExecute, RetainedSource.execute, neutralToRaw, currentNeutral,
      PhysicalOperative.currentNeutral, fieldProjection, networkOperation, networkDataOperation,
      if_pos fits, Option.map_some, Option.bind_some]
    rfl
  have reached : sourceRun a s Ω n I W (Enriched (cutSource J X)) = some (Enriched (cutSource J Y)) :=
    half_run a s Ω n I (cutSource J X)
  have afterOK : historyGate a s Ω n I
      (appendHistory a s Ω n I (R3After (cutSource J X)) [probe]) := by
    apply (original_neutral_trace_gate_exact a s Ω n I (Enriched (cutSource J X)) (W ++ [probe])).2
    refine ⟨actual_occupied_function_source_gate a s Ω n I z F μ _ hp,?_⟩
    have appended := source_run_append a s Ω n I W [probe] (Enriched (cutSource J X))
    rw [reached] at appended
    exact (congrArg Option.isSome appended).trans post
  refine ⟨⟨marked_cut_interface a s Ω n I z F μ j t hp J⟩, [probe], ?_⟩
  intro same
  have beforeOK := (original_neutral_trace_gate_exact a s Ω n I (Enriched (cutSource J X)) [probe]).1
    (same.mpr afterOK)
  have impossible : (none : Option (NeutralSource a s Ω n I)).isSome = true := by
    simpa only [pre] using beforeOK.2
  cases impossible

/-- These registered apparatus readings both fail on the exact attained R3
    runner endpoint. Their two licences cannot be obtained there. -/
theorem marked_cut_instrument_readings (J : Opens CoordinatePoint) (index : ℕ) (correction T : ℝ)
    (left right : Fin (n+1)) :
    radarRead a s Ω n (Enriched (cutSource J Y)).old.data index correction = none ∧
      rulerRead a s Ω n (Enriched (cutSource J Y)).old.data left right T = none := by
  have domains := marked_cut_instrument_domains a s Ω n I z F μ j t hp J index correction T left right
  change radarRead a s Ω n (cutSource J Y).base.old.data index correction = none ∧
    rulerRead a s Ω n (cutSource J Y).base.old.data left right T = none
  constructor
  · simp only [radarRead, if_neg domains.1]
  · simp only [rulerRead, if_neg domains.2]

/-- Both histories have an independently inhabited R3 interface. The very
    same test point distinguishes their full initial and final event regions. -/
theorem attained_interface_regions :
    ∃ (J : Opens CoordinatePoint) (q : CoordinatePoint), J ≤ Ω ∧ (X).point ∈ J ∧
      q ∈ Ω ∧ q 0 = (X).point 0 ∧ (X).point 1 < q 1 ∧
      Nonempty (Interface a s Ω n I (R3Before X) (R3After X)) ∧
      Nonempty (Interface a s Ω n I (R3Before (cutSource J X)) (R3After (cutSource J X))) ∧
      srEventCoordinates.symm q ∈ (R3After X).original.old.data.region ∧
      srEventCoordinates.symm q ∉ (R3After (cutSource J X)).original.old.data.region ∧
      srEventCoordinates.symm q ∈ (Enriched Y).old.data.region ∧
      srEventCoordinates.symm q ∉ (Enriched (cutSource J Y)).old.data.region := by
  obtain ⟨J,q,sub,mark,inside,time,larger,_,yes,no,_⟩ :=
    marked_spatial_execution a s Ω n I z F μ j t hp
  exact ⟨J,q,sub,mark,inside,time,larger,
    ⟨halfInterface a s Ω n I X (actual_occupied_function_source_gate a s Ω n I z F μ _ hp)⟩,
    ⟨marked_cut_interface a s Ω n I z F μ j t hp J⟩,yes,no,yes,no⟩

end AASC.SMOriginalNetworkInterface147

#check AASC.SMOriginalNetworkInterface147.currentNeutral
#print axioms AASC.SMOriginalNetworkInterface147.currentNeutral
#check AASC.SMOriginalNetworkInterface147.currentNeutral_readback
#print axioms AASC.SMOriginalNetworkInterface147.currentNeutral_readback
#check AASC.SMOriginalNetworkInterface147.half_run
#print axioms AASC.SMOriginalNetworkInterface147.half_run
#check AASC.SMOriginalNetworkInterface147.halfInterface
#print axioms AASC.SMOriginalNetworkInterface147.halfInterface
#check AASC.SMOriginalNetworkInterface147.marked_cut_interface
#print axioms AASC.SMOriginalNetworkInterface147.marked_cut_interface
#check AASC.SMOriginalNetworkInterface147.marked_cut_graph
#print axioms AASC.SMOriginalNetworkInterface147.marked_cut_graph
#check AASC.SMOriginalNetworkInterface147.marked_cut_boundary
#print axioms AASC.SMOriginalNetworkInterface147.marked_cut_boundary
#check AASC.SMOriginalNetworkInterface147.marked_cut_frame
#print axioms AASC.SMOriginalNetworkInterface147.marked_cut_frame
#check AASC.SMOriginalNetworkInterface147.marked_cut_active
#print axioms AASC.SMOriginalNetworkInterface147.marked_cut_active
#check AASC.SMOriginalNetworkInterface147.marked_cut_instrument_readings
#print axioms AASC.SMOriginalNetworkInterface147.marked_cut_instrument_readings
#check AASC.SMOriginalNetworkInterface147.attained_interface_regions
#print axioms AASC.SMOriginalNetworkInterface147.attained_interface_regions
