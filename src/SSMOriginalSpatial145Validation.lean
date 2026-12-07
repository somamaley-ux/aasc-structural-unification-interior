import SSMOriginalConditional144Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalSpatial145

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open AASCKleinGordon.StructuralSM.PhysicalConnection AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136
open SSMOriginalReceivingRawResponseGrammar
open scoped Matrix.Norms.Operator

/-- Cut a coordinate open at a spatial coordinate. The excluded point lies
    in the original open at the same time and with the other coordinates fixed. -/
theorem spatial_cut (Ω : Opens CoordinatePoint) (p : CoordinatePoint) (hp : p ∈ Ω) :
    ∃ (J : Opens CoordinatePoint) (q : CoordinatePoint), J ≤ Ω ∧ p ∈ J ∧ q ∈ Ω ∧ q ∉ J ∧
      p 1 < q 1 ∧ ∀ i : Fin 4, i ≠ 1 → q i = p i := by
  let move (u : ℝ) : CoordinatePoint := fun i => if i = 1 then p i + u else p i
  have cont : Continuous move := by
    apply continuous_pi
    intro i
    by_cases h : i = 1
    · simpa only [move, if_pos h] using (continuous_const.add continuous_id :
        Continuous (fun u : ℝ => p i + u))
    · simpa only [move, if_neg h] using (continuous_const : Continuous (fun _ : ℝ => p i))
  have zero : move 0 = p := by funext i; simp [move]
  have hz : (0 : ℝ) ∈ move ⁻¹' (Ω : Set CoordinatePoint) := by
    change move 0 ∈ Ω
    rw [zero]
    exact hp
  obtain ⟨r, hr, ball⟩ := Metric.isOpen_iff.mp (Ω.isOpen.preimage cont) 0 hz
  have inside : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith : 0 ≤ r / 2)]
    linarith
  let H : Opens CoordinatePoint :=
    ⟨{x | x 1 < p 1 + r / 4}, isOpen_lt (continuous_apply (1 : Fin 4)) continuous_const⟩
  refine ⟨Ω ⊓ H, move (r / 2), inf_le_left, ⟨hp, ?_⟩, ball inside, ?_, ?_, ?_⟩
  · change p 1 < p 1 + r / 4
    linarith
  · intro hm
    have bound : move (r / 2) 1 < p 1 + r / 4 := hm.2
    simp only [move, if_pos rfl] at bound
    linarith
  · simp only [move, if_pos rfl]
    linarith
  · intro i hi
    simp only [move, if_neg hi]

/-- Compute the restricted value and derivative from the original potential. -/
def componentWithin {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    (J : Opens CoordinatePoint) (p : CoordinatePoint) (A : Fin 4 → CoordinatePoint → R) :
    ConnectionJet (Fin 4) R where
  value j := A j p
  derivative i j := fderivWithin ℝ (A j) (J : Set CoordinatePoint) p (originalCoordinateDirection i)

/-- The computed component uses only the potential on J. -/
theorem componentWithin_congr {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    (J : Opens CoordinatePoint) (p : CoordinatePoint) (hp : p ∈ J)
    (A B : Fin 4 → CoordinatePoint → R) (same : ∀ j, Set.EqOn (A j) (B j) J) :
    componentWithin J p A = componentWithin J p B := by
  change ConnectionJet.mk _ _ = ConnectionJet.mk _ _
  congr 1
  · funext j
    exact same j hp
  · funext i j
    change (fderivWithin ℝ (A j) (J : Set CoordinatePoint) p) _ =
      (fderivWithin ℝ (B j) (J : Set CoordinatePoint) p) _
    rw [fderivWithin_congr' (same j) hp]

def connectionWithin (J : Opens CoordinatePoint) (p : CoordinatePoint) (A : FormedConnectionAt p) :
    SMConnectionJet where
  color := componentWithin J p A.color
  weak := componentWithin J p A.weak
  abelian := componentWithin J p A.abelian

theorem connectionWithin_readback (J : Opens CoordinatePoint) (p : CoordinatePoint) (hp : p ∈ J)
    (A : FormedConnectionAt p) : connectionWithin J p A = formedConnectionJet p A := by
  simp only [connectionWithin, componentWithin, formedConnectionJet, functionConnectionJet,
    fderivWithin_of_isOpen J.isOpen hp]

/-- The original executable gauge operation transforms this very restricted jet. -/
theorem connectionWithin_gauge (J : Opens CoordinatePoint) (p : CoordinatePoint) (hp : p ∈ J)
    (A : FormedConnectionAt p) (g : GlobalPhysicalGaugeFunction) :
    connectionWithin J p (transformedFormedConnection p A g) =
      transformSMConnection (realizedSMFrameJet originalCoordinateDirection p (g.at p))
        (connectionWithin J p A) := by
  rw [connectionWithin_readback J p hp, connectionWithin_readback J p hp]
  exact actual_formed_transformation_jet p A g

section Regional

variable {a : Parameters} {s : ℝ} {Ω : Opens CoordinatePoint} {n : ℕ}
  {I : Type} [Fintype I] [DecidableEq I]

/-- Intersect the current network's original event region with the coordinate
    subopen. Keep the native history, initial neutral cargo, original marked point
    and full potential on this same source type. -/
def cutSource (J : Opens CoordinatePoint) (x : RawFormedFieldSource a s Ω n I) :
    RawFormedFieldSource a s Ω n I :=
  {x with base := {x.base with old := {x.base.old with data := {x.base.old.data with
    region := x.base.old.data.region ∩ srEventCoordinates ⁻¹' (J : Set CoordinatePoint)}}}}

theorem cut_compare (J : Opens CoordinatePoint) (x : RawFormedFieldSource a s Ω n I)
    (form : PhysicalFieldResponse →ₗ[ℂ] ℂ) (threshold : ℝ) :
    rawFieldExecute a s Ω n I (.compare form threshold) (cutSource J x) =
      (rawFieldExecute a s Ω n I (.compare form threshold) x).map (cutSource J) := by
  by_cases h : 0 ≤ (form (physicalResponse (formedConnectionJet x.point x.potential))).re - threshold
  · simp only [cutSource, rawFieldExecute, baseStep, networkOperation, networkDataOperation,
      if_pos h, Option.map_some]
  · simp only [cutSource, rawFieldExecute, baseStep, networkOperation, networkDataOperation,
      if_neg h, Option.map_none]

theorem cut_gauge (J : Opens CoordinatePoint) (x : RawFormedFieldSource a s Ω n I)
    (g : GlobalPhysicalGaugeFunction) :
    rawFieldExecute a s Ω n I (.gauge g) (cutSource J x) =
      (rawFieldExecute a s Ω n I (.gauge g) x).map (cutSource J) := rfl

/-- Every successful original word preserves the actual stored point. -/
theorem run_keeps_mark (word : List (RawFieldOperation Ω n))
    (x y : RawFormedFieldSource a s Ω n I) (success : rawFieldRun a s Ω n I word x = some y) :
    y.point = x.point := by
  induction word generalizing x with
  | nil =>
    change some x = some y at success
    cases success
    rfl
  | cons op rest ih =>
    cases step : rawFieldExecute a s Ω n I op x with
    | none => simp only [rawFieldRun, step, Option.bind_none, reduceCtorEq] at success
    | some next =>
      have tail : rawFieldRun a s Ω n I rest next = some y := by
        simpa only [rawFieldRun, step, Option.bind_some] using success
      exact (ih next tail).trans (actual_raw_field_step_keeps_point a s Ω n I op x next step)

end Regional

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]
  (z : AASCKleinGordon.StructuralSM.GenerationPacket.EdgePhases I)
  (F : AASCKleinGordon.StructuralSM.GenerationPacket.OriginalFamilyBasis I)
  (μ : {r : ℝ // 0 < r}) (j : Fin (n+1)) (t : Set.Icc (0 : ℝ) 1)
  (hp : markedPoint a s Ω n I z F μ j t ∈ Ω)

local notation "X" => atMarkedSite a s Ω n I z F μ j t hp
local notation "Y" => extendedEndpoint a s Ω n I X

/-- The concrete localized comparison retains both original full source
    endpoints, with a proper cut visible in the active event region. -/
theorem marked_spatial_execution :
    ∃ (J : Opens CoordinatePoint) (q : CoordinatePoint),
      J ≤ Ω ∧ (X).point ∈ J ∧ q ∈ Ω ∧ q 0 = (X).point 0 ∧ (X).point 1 < q 1 ∧
      srEventCoordinates.symm (X).point ∈ (cutSource J X).base.old.data.region ∧
      srEventCoordinates.symm q ∈ (X).base.old.data.region ∧
      srEventCoordinates.symm q ∉ (cutSource J X).base.old.data.region ∧
      rawFieldExecute a s Ω n I (.compare fieldEntryProbe (1/2)) (cutSource J X) = some (cutSource J Y) ∧
      connectionWithin J (X).point (X).potential = formedConnectionJet (Y).point (Y).potential ∧
      curvature (connectionWithin J (X).point (X).potential).color 0 1 ≠ 0 ∧
      curvature (connectionWithin J (Y).point (Y).potential).weak 0 1 ≠ 0 ∧
      ∀ (word : List (RawFieldOperation Ω n)) (target : RawFormedFieldSource a s Ω n I),
        target.point = q → rawFieldRun a s Ω n I word (cutSource J X) ≠ some target := by
  obtain ⟨J,q,sub,hpJ,hqΩ,hqJ,larger,others⟩ := spatial_cut Ω (X).point hp
  have pointIn : srEventCoordinates.symm (X).point ∈ (cutSource J X).base.old.data.region := by
    refine ⟨Set.mem_univ _, ?_⟩
    change srEventCoordinates (srEventCoordinates.symm (X).point) ∈ J
    rw [srEventCoordinates.apply_symm_apply]
    exact hpJ
  have outside : srEventCoordinates.symm q ∉ (cutSource J X).base.old.data.region := by
    intro h
    have member : srEventCoordinates (srEventCoordinates.symm q) ∈ J := h.2
    rw [srEventCoordinates.apply_symm_apply] at member
    exact hqJ member
  refine ⟨J,q,sub,hpJ,hqΩ,others 0 (by decide),larger,pointIn,Set.mem_univ _,outside,?_,?_,?_,?_,?_⟩
  · rw [cut_compare, marked_comparison_step a s Ω n I z F μ j t hp, Option.map_some]
  · exact connectionWithin_readback J (X).point hpJ (X).potential
  · rw [connectionWithin_readback J (X).point hpJ]
    exact actual_occupied_color_curvature_nonzero (X).point
  · rw [connectionWithin_readback J (Y).point hpJ]
    exact actual_occupied_weak_curvature_nonzero (Y).point
  · intro word target atQ success
    have same : q = (X).point := atQ.symm.trans (run_keeps_mark word (cutSource J X) target success)
    exact (ne_of_gt larger) (congrArg (fun p : CoordinatePoint => p 1) same)

/-- Actual original extension warrant and licensed joint receiver after
    restriction. The receiver projects to the same site's full joint source. -/
theorem marked_cut_warrant (J : Opens CoordinatePoint) :
    (networkTask a s Ω n).contOriginalWarrant (cutSource J X).base.old (.extend (1/2))
        (cutSource J Y).base.old ∧
      ∃ r : LicensedJointSRReceiver a s Ω,
        licensedJointSRSource a s Ω r = networkRawJoint a s Ω n (cutSource J Y).base.old j ∧
        licensedJointSRSource a s Ω r = networkRawJoint a s Ω n (Y).base.old j := by
  have old := marked_continuation_warrant a s Ω n I z F μ j t hp
  have positive : (0 : ℝ) ≤ 1/2 := by norm_num
  have step : networkOperation a s Ω n (.extend (1/2)) (cutSource J X).base.old =
      some (cutSource J Y).base.old := by
    simp only [networkOperation, networkDataOperation, if_pos positive, Option.map_some,
      cutSource, extendedEndpoint]
  have sound : networkSound a s Ω n (cutSource J Y).base.old.data := old.2
  exact ⟨⟨step,sound⟩, licensedNetworkSite a s Ω n (cutSource J Y).base.old sound j,rfl,rfl⟩

/-- The prepared branch has no radar schedule entries and all site positions
    coincide. The very same spatially cut successor therefore has neither
    a radar nor a ruler domain receipt, despite its actual clock licence. -/
theorem marked_cut_instrument_domains (J : Opens CoordinatePoint) (index : ℕ) (correction T : ℝ)
    (left right : Fin (n+1)) :
    ¬ requestDomain a s Ω n (cutSource J Y).base.old.data index correction ∧
      ¬ rulerDomain a s Ω n (cutSource J Y).base.old.data left right T := by
  constructor
  · rintro ⟨r,registered,_⟩
    change ([] : List (ExchangeRequest n))[index]? = some r at registered
    cases index <;> simp at registered
  · rintro ⟨_,_,_,distinct,_⟩
    exact distinct rfl

end AASC.SMOriginalSpatial145

#check AASC.SMOriginalSpatial145.spatial_cut
#print axioms AASC.SMOriginalSpatial145.spatial_cut
#check AASC.SMOriginalSpatial145.componentWithin
#print axioms AASC.SMOriginalSpatial145.componentWithin
#check AASC.SMOriginalSpatial145.componentWithin_congr
#print axioms AASC.SMOriginalSpatial145.componentWithin_congr
#check AASC.SMOriginalSpatial145.connectionWithin
#print axioms AASC.SMOriginalSpatial145.connectionWithin
#check AASC.SMOriginalSpatial145.connectionWithin_readback
#print axioms AASC.SMOriginalSpatial145.connectionWithin_readback
#check AASC.SMOriginalSpatial145.connectionWithin_gauge
#print axioms AASC.SMOriginalSpatial145.connectionWithin_gauge
#check AASC.SMOriginalSpatial145.cutSource
#print axioms AASC.SMOriginalSpatial145.cutSource
#check AASC.SMOriginalSpatial145.cut_compare
#print axioms AASC.SMOriginalSpatial145.cut_compare
#check AASC.SMOriginalSpatial145.cut_gauge
#print axioms AASC.SMOriginalSpatial145.cut_gauge
#check AASC.SMOriginalSpatial145.run_keeps_mark
#print axioms AASC.SMOriginalSpatial145.run_keeps_mark
#check AASC.SMOriginalSpatial145.marked_spatial_execution
#print axioms AASC.SMOriginalSpatial145.marked_spatial_execution
#check AASC.SMOriginalSpatial145.marked_cut_warrant
#print axioms AASC.SMOriginalSpatial145.marked_cut_warrant
#check AASC.SMOriginalSpatial145.marked_cut_instrument_domains
#print axioms AASC.SMOriginalSpatial145.marked_cut_instrument_domains
