import SSMOriginalBoundaryOccupation158Validation
import SSMOriginalReceivingNeutralMetricTask

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalJointLedger159

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.PhysicalConnection AASCKleinGordon.StructuralSM.GradedGauge
open AASCKleinGordon.StructuralSM.ActualLawReception
open SSMOriginalReceivingRawResponseGrammar
open AASC.SMOriginalSpatial145 AASC.SMOriginalBoundaryOccupation158

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]
  (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})

local notation "S" => instrumentSource a s I z F μ

/-- Current native and apparatus operands and the original neutral cargo of this cut. -/
def liveNeutral (J : Opens CoordinatePoint) : NeutralSource a s ⊤ 1 I :=
  AASC.SMOriginalNetworkInterface147.currentNeutral a s ⊤ 1 I (cutSource J S)

local notation "live" => liveNeutral a s I z F μ

theorem live_source_keys (J : Opens CoordinatePoint) :
    fromRetained a s ⊤ 1 (neutralToRaw a s ⊤ 1 I (live J)) = (cutSource J S).base ∧
    (live J).old = (cutSource J S).base.old ∧ (live J).native = (cutSource J S).base.native ∧
    (live J).phases = z ∧ (live J).basis = F ∧ (live J).massScale = μ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Read the entire family mass matrix by applying the original mass probe to the
    original neutral field at the background selected by its declared law. -/
def massFromField (law : LocalLaw.LocalLawParameters) (field : ChargedSM.LawAlgebra I) :
    Matrix I I ℂ :=
  fun i j => neutralMassProbe I i j (originalHiggsBackgroundEvaluation I law.higgsV field)

theorem live_mass_readback (J : Opens CoordinatePoint) (law : LocalLaw.LocalLawParameters) :
    massFromField I law (sourceNeutralFieldLaw a s ⊤ 1 I law (live J)) =
      sourceNeutralMass a s ⊤ 1 I (live J) := by
  let x := live J
  funext i j
  calc
    _ = sourceWeinberg a s ⊤ 1 I law x i j * ((law.higgsV ^ 2 / 2 : ℝ) : ℂ) :=
      actual_same_source_neutral_field_probe a s ⊤ 1 I law x i j
    _ = (((law.higgsV : ℂ)^2)/2) * sourceWeinberg a s ⊤ 1 I law x i j := by
      push_cast
      ring
    _ = sourceNeutralMass a s ⊤ 1 I x i j :=
      congrArg (fun m : Matrix I I ℂ => m i j) (actual_same_higgs_neutral_mass_receipt a s ⊤ 1 I law x)

/-- On this cut the finite anomaly readout, the actual law background, and
    its real charged and neutral field action use the same family and law.
    The charge sums are the original representation-table sums per copy. -/
theorem live_structural_ledger (J : Opens CoordinatePoint) (law : LocalLaw.LocalLawParameters) :
    let x := live J
    sameSourceLocalChargeReadout a s ⊤ 1 I x = ⟨0,0,0,0,0,4*(Fintype.card I : ℤ)⟩ ∧
    Even (sameSourceLocalChargeReadout a s ⊤ 1 I x).weakDoublets ∧
    (fixedFamilyParameters a s ⊤ 1 I law x).vacuum = law.higgsV ∧
    LocalLaw.Higgs.potential law.higgsLambda law.higgsV (LocalLaw.Higgs.background law.higgsV) = 0 ∧
    LocalLaw.Higgs.background law.higgsV ≠ 0 ∧
    originalHiggsBackgroundEvaluation I law.higgsV (sourceNeutralFieldLaw a s ⊤ 1 I law x) =
      neutralMajoranaMassOperation I (sourceNeutralMass a s ⊤ 1 I x) ∧
    ∀ g : ActualLawGaugeGroup law, sourceGlobalFieldAction I law g
      (sourceRealChargedAndD5Law I a s ⊤ 1 law x) = sourceRealChargedAndD5Law I a s ⊤ 1 law x := by
  intro x
  exact ⟨actual_same_source_local_charge_readout a s ⊤ 1 I x,
    actual_same_source_weak_doublets_even a s ⊤ 1 I x,
    neutral_vacuum_is_same_actual_higgs a s ⊤ 1 I law x,
    actual_source_law_higgs_background_minimum law,
    actual_source_law_higgs_background_nonzero law,
    actual_neutral_field_same_higgs_background_mass a s ⊤ 1 I law x,
    actual_source_joint_real_law_selected_quotient_invariant I a s ⊤ 1 law x⟩

private theorem eval_compose (law : LocalLaw.LocalLawParameters) (x : NeutralSource a s ⊤ 1 I)
    (l r : OriginalFamilyUse I) :
    sourceFamilyUse a s ⊤ 1 I law x (.compose l r) =
      match sourceFamilyUse a s ⊤ 1 I law x l with
      | .error err => .error err
      | .ok left => match sourceFamilyUse a s ⊤ 1 I law x r with
        | .error err => .error err
        | .ok right => composeFamilyValues left right := rfl

/-- An original ordered pair of family calls. The success payload is recovered
    by independently decoding both field laws on this source and only then
    multiplying their licensed matrices in the linked family basis. -/
theorem charged_transport_profile (J : Opens CoordinatePoint) (law : LocalLaw.LocalLawParameters)
    (L E : ℝ) :
    let x := live J
    let use := sourceFamilyUse a s ⊤ 1 I law x
    let flow := neutralMassSourceFlow (massFromField I law (sourceNeutralFieldLaw a s ⊤ 1 I law x)) L E
    let charged : Matrix I I ℂ := (physicalDiracCoefficients I (sourceChargedFieldLaw a s ⊤ 1 I x)).chargedLepton
    use (.compose (.generator (.propagation L E)) (.generator .chargedLepton)) =
      (if 0 < E then .ok (.arrow .chargedRight .leptonLeft (flow * charged)) else .error .parameterDomain) ∧
    use (.compose (.generator .chargedLepton) (.generator (.propagation L E))) =
      (if 0 < E then .error .sourceTargetMismatch else .error .parameterDomain) := by
  intro x use flow charged
  have mass := live_mass_readback a s I z F μ J law
  have decoded : charged = ((neutralToRaw a s ⊤ 1 I x).coefficients.chargedLepton : Matrix I I ℂ) :=
    congrArg (fun c : ChargedSM.YukawaParameters I => (c.chargedLepton : Matrix I I ℂ))
      (actual_charged_field_source_decoder a s ⊤ 1 I x)
  have flowEq : flow = sourceNeutralFlow a s ⊤ 1 I x L E :=
    congrArg (fun m : Matrix I I ℂ => neutralMassSourceFlow m L E) mass
  have dirac : sourceFamilyUse a s ⊤ 1 I law x (.generator .chargedLepton) =
      .ok (.arrow .chargedRight .leptonLeft (neutralToRaw a s ⊤ 1 I x).coefficients.chargedLepton) := rfl
  by_cases energy : 0 < E
  · have prop := actual_right_gram_propagation_receiving_square a s ⊤ 1 I law x L E energy
    change sourceFamilyUse a s ⊤ 1 I law x _ = _ ∧ sourceFamilyUse a s ⊤ 1 I law x _ = _
    constructor
    · rw [if_pos energy,flowEq,decoded,eval_compose,prop,dirac]
      all_goals simp [composeFamilyValues]
    · rw [if_pos energy,eval_compose,dirac,prop]
      all_goals simp [composeFamilyValues]
  · let p := fixedFamilyParameters a s ⊤ 1 I law x
    have raw := (original_propagation_energy_domain x.phases p L E).mpr (le_of_not_gt energy)
    have failed : sourceFamilyUse a s ⊤ 1 I law x (.generator (.propagation L E)) =
        .error .parameterDomain :=
      (original_family_coordinate_covariance x.phases p x.basis.familyBasis
        (.generator (.propagation L E))).trans (congrArg (reexpressFamilyResult x.basis.familyBasis) raw)
    change sourceFamilyUse a s ⊤ 1 I law x _ = _ ∧ sourceFamilyUse a s ⊤ 1 I law x _ = _
    constructor
    · rw [if_neg energy,eval_compose,failed]
    · rw [if_neg energy,eval_compose,dirac,failed]

/-- The same proper cut admits both instruments and retains nonzero color
    and weak curvature. A positive-energy ordered family programme succeeds
    there on the declared example law; reversing its order and setting zero
    energy produce two different original failures. -/
theorem occupied_instrument_and_family_cut :
    ∃ (J : Opens CoordinatePoint) (q : CoordinatePoint), (S).point ∈ J ∧
      q 0 = (S).point 0 ∧ srEventCoordinates.symm q ∈ (S).base.old.data.region ∧
      srEventCoordinates.symm q ∉ (cutSource J S).base.old.data.region ∧
      let t := cutSource J S
      let x := live J
      let jet := connectionWithin J t.point t.potential
      let law := LocalLaw.exampleParameters
      let use := sourceFamilyUse a s ⊤ 1 I law x
      requestDomain a s ⊤ 1 x.old.data 0 2 ∧ rulerDomain a s ⊤ 1 x.old.data 0 1 2 ∧
      curvature jet.color 0 1 ≠ 0 ∧ curvature jet.weak 0 1 ≠ 0 ∧
      ∀ L : ℝ,
        use (.compose (.generator (.propagation L 1)) (.generator .chargedLepton)) =
          .ok (.arrow .chargedRight .leptonLeft
            (@HMul.hMul (Matrix I I ℂ) (Matrix I I ℂ) (Matrix I I ℂ) _
              (neutralMassSourceFlow (massFromField I law (sourceNeutralFieldLaw a s ⊤ 1 I law x)) L 1)
              ((physicalDiracCoefficients I (sourceChargedFieldLaw a s ⊤ 1 I x)).chargedLepton : Matrix I I ℂ))) ∧
        use (.compose (.generator .chargedLepton) (.generator (.propagation L 1))) =
          .error .sourceTargetMismatch ∧
        use (.compose (.generator (.propagation L 0)) (.generator .chargedLepton)) =
          .error .parameterDomain := by
  obtain ⟨J,q,inside,time,orig,cut,_,_,radar,ruler⟩ := instruments_on_one_spatial_cut a s I z F μ
  refine ⟨J,q,inside,time,orig,cut,radar,ruler,?_,?_,?_⟩
  · change curvature (connectionWithin J (S).point (S).potential).color 0 1 ≠ 0
    rw [connectionWithin_readback J _ inside]
    exact actual_occupied_color_curvature_nonzero _
  · change curvature (connectionWithin J (S).point (S).potential).weak 0 1 ≠ 0
    rw [connectionWithin_readback J _ inside]
    exact actual_occupied_weak_curvature_nonzero _
  · intro L
    have positive := charged_transport_profile a s I z F μ J LocalLaw.exampleParameters L 1
    have zero := charged_transport_profile a s I z F μ J LocalLaw.exampleParameters L 0
    exact ⟨by simpa only [if_pos (zero_lt_one : (0:ℝ)<1)] using positive.1,
      by simpa only [if_pos (zero_lt_one : (0:ℝ)<1)] using positive.2,
      by simpa only [if_neg (lt_irrefl (0:ℝ))] using zero.1⟩

end AASC.SMOriginalJointLedger159

namespace AASC.SMOriginalJointLedger159

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.OperationalSR
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction AASC.KernelReference
open SSMOriginalReceivingNeutralHistories SSMOriginalReceivingNeutralMetricTask
open AASC.SMOriginalSpatial145 AASC.SMOriginalBoundaryOccupation158

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]
  (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
  (J : Opens CoordinatePoint) (law : LocalLaw.LocalLawParameters)

local notation "Live" => liveNeutral a s I z F μ J
local notation "Marked" => instrumentSource a s I z F μ
local notation "Task" => SSMOriginalReceivingNeutralMetricTask.task a s ⊤ 1 I law

theorem live_gate_from_preparation : neutralSourceGate a s ⊤ 1 I (Live) :=
  (instrument_source_admitted a s I z F μ).1

/-- The old receiver is built from this cut's sound network. Each site retains its
    full original clock/metric/scalar record, as well as the two raw preparation ports. -/
theorem live_network_receiver_ports :
    let x := (Live).old
    let receiver := presentLicensedNetwork a s ⊤ 1 x (live_gate_from_preparation a s I z F μ J).2
    constructedLicensing (networkTask a s ⊤ 1) x (networkMeaning a s ⊤ 1) ∧
    licensedNetworkSource a s ⊤ 1 receiver = (cutSource J Marked).base.old ∧
    ∀ i : Fin 2, let site := licensedNetworkToOld a s ⊤ 1 receiver i
      licensedJointSRSource a s ⊤ site = networkRawJoint a s ⊤ 1 x i ∧
      licensedSRScalar a s ⊤ site = presentLicensedScalar a s ⊤ (scalarBaseObject a)
        (kgNRFamilyPreparation a (scalarBaseObject a).shape) ∧
      (licensedJointSRSource a s ⊤ site).metric = srCommonFlatOperand ⊤ := by
  intro x receiver
  exact ⟨actual_network_source_has_kernel_faithful_license a s ⊤ 1 x
    (live_gate_from_preparation a s I z F μ J).2, rfl, fun _ => ⟨rfl,rfl,rfl⟩⟩

/-- The original canonical assembly is inhabited by the empty history at this
    same live neutral source and computes its own EH metric as its descriptor. -/
theorem live_enriched_kernel_license :
    let history : NeutralHistory a s ⊤ 1 I := ⟨Live,[]⟩
    constructedLicensing Task history (some (originalEHActMetric (Live).old.data.metric.val)) ∧
    AASC.Instances.KernelPaper.Manuscript.DerivedKernelRoles
      (ObjecthoodNecessity.canonicalRegime (originalIncidence Task)) ∧
    FiveLicensingConclusions Task := by
  intro history
  have gate : enrichedGate a s ⊤ 1 I history := ⟨live_gate_from_preparation a s I z F μ J,rfl⟩
  have licensed := (canonical_license_exact_original_metric_projection a s ⊤ 1 I law history
    (some (originalEHActMetric (Live).old.data.metric.val))).mpr ⟨gate,rfl⟩
  have roles := kernel_ametric_canonical_metric_licensing Task
    (actual_original_answer_determinate a s ⊤ 1 I law) ⟨history,(),gate⟩
  exact ⟨licensed,roles.1,canonical_original_metric_L1_through_L5 a s ⊤ 1 I law⟩

private theorem run_one (u : NeutralSource a s ⊤ 1 I) (op : SourceOperation ⊤ 1) :
    neutralRun a s ⊤ 1 I [op] u = neutralExecute a s ⊤ 1 I op u := by
  change (neutralExecute a s ⊤ 1 I op u).bind (fun v => some v) = _
  cases neutralExecute a s ⊤ 1 I op u <;> rfl

/-- Exact postfixed licence on the original single-call history. A successful
    endpoint and its computed metric are consequences in the forward direction. -/
theorem live_one_call_license (op : SourceOperation ⊤ 1) (m : Option MetricField) :
    constructedLicensing Task (⟨Live,[op]⟩ : NeutralHistory a s ⊤ 1 I) m ↔
      ∃ v, neutralExecute a s ⊤ 1 I op (Live) = some v ∧
        m = some (currentMetric a s ⊤ 1 I (neutralToRaw a s ⊤ 1 I v)) := by
  rw [canonical_license_exact_original_metric_projection]
  have run := run_one a s I (Live) op
  have success := neutral_no_failure_iff_actual_endpoint a s ⊤ 1 I [op] (Live)
  constructor
  · rintro ⟨⟨_,noFailure⟩,readback⟩
    obtain ⟨v,ended⟩ := success.mp noFailure
    refine ⟨v,run.symm.trans ended,?_⟩
    change m = (neutralRun a s ⊤ 1 I [op] (Live)).map _ at readback
    rw [ended] at readback
    exact readback
  · rintro ⟨v,step,readback⟩
    have ended := run.trans step
    refine ⟨⟨live_gate_from_preparation a s I z F μ J,success.mpr ⟨v,ended⟩⟩,?_⟩
    change m = (neutralRun a s ⊤ 1 I [op] (Live)).map _
    rw [ended]
    exact readback

theorem live_call_answers (op : SourceOperation ⊤ 1) (question : WholeQuestion ⊤ 1 I) :
    actualAnswers a s ⊤ 1 I law ⟨Live,[op]⟩ question =
      (neutralExecute a s ⊤ 1 I op (Live)).map
        (fun v => neutralCompleteObserve a s ⊤ 1 I law v question) := by
  change (neutralRun a s ⊤ 1 I [op] (Live)).map _ = _
  rw [run_one]

private theorem old_endpoint (u : NeutralSource a s ⊤ 1 I) (op : NetworkOperation 1) :
    neutralExecute a s ⊤ 1 I (.old op) u =
      (networkOperation a s ⊤ 1 op u.old).map (fun after => {u with old := after}) := by
  change ((networkOperation a s ⊤ 1 op u.old).map
    (fun after => {neutralToRaw a s ⊤ 1 I u with old := after})).map _ = _
  cases networkOperation a s ⊤ 1 op u.old <;> rfl

/-- Lift every original apparatus call, including failure, on exactly this cut
    into the enriched licence. The returned metric uses the actual network endpoint. -/
theorem cut_old_license_iff (op : NetworkOperation 1) (m : Option MetricField) :
    constructedLicensing Task (⟨Live,[.old op]⟩ : NeutralHistory a s ⊤ 1 I) m ↔
      ∃ after, networkOperation a s ⊤ 1 op (Live).old = some after ∧
        m = some (originalEHActMetric after.data.metric.val) := by
  rw [live_one_call_license,old_endpoint]
  cases networkOperation a s ⊤ 1 op (Live).old with
  | none => simp
  | some after =>
    constructor
    · rintro ⟨v,e,readback⟩
      have ev : { (Live) with old := after } = v := Option.some.inj e
      cases ev
      exact ⟨after,rfl,readback⟩
    · rintro ⟨v,e,readback⟩
      cases Option.some.inj e
      exact ⟨{ (Live) with old := after },rfl,readback⟩

/-- One and the same three original certification edges on the proper cut have
    the enriched canonical licence and retain every neutral answer at their source. -/
theorem same_cut_enriched_certificates :
    ∃ (J' : Opens CoordinatePoint) (q : CoordinatePoint), (Marked).point ∈ J' ∧
      srEventCoordinates.symm q ∈ (Marked).base.old.data.region ∧
      srEventCoordinates.symm q ∉ (cutSource J' Marked).base.old.data.region ∧
      let u := liveNeutral a s I z F μ J'
      let query : MeasuringQuery := ⟨u.old.data.frame,u.old.data.origin,2⟩
      ∀ op : NetworkOperation 1,
        op = .certifyRadar 0 2 ∨ op = .certifyRuler 0 1 2 ∨ op = .certifyMeasuring query 0 1 →
        (networkTask a s ⊤ 1).contOriginalWarrant u.old op u.old ∧
        constructedLicensing Task (⟨u,[.old op]⟩ : NeutralHistory a s ⊤ 1 I)
          (some (originalEHActMetric u.old.data.metric.val)) ∧
        ∀ question : WholeQuestion ⊤ 1 I, actualAnswers a s ⊤ 1 I law ⟨u,[.old op]⟩ question =
          some (neutralCompleteObserve a s ⊤ 1 I law u question) := by
  obtain ⟨J',q,inside,original,excluded,radar,ruler,measuring,_⟩ :=
    joint_instrument_warrants_and_answers a s I z F μ
  refine ⟨J',q,inside,original,excluded,?_⟩
  intro u query op contracted
  have warrant : (networkTask a s ⊤ 1).contOriginalWarrant u.old op u.old := by
    rcases contracted with rfl | rfl | rfl
    · exact radar
    · exact ruler
    · exact measuring
  have step : networkOperation a s ⊤ 1 op u.old = some u.old := warrant.1
  refine ⟨warrant,(cut_old_license_iff a s I z F μ J' law op _).mpr ⟨u.old,step,rfl⟩,?_⟩
  intro question
  rw [live_call_answers,old_endpoint]
  change (Option.map (fun v => neutralCompleteObserve a s ⊤ 1 I law v question)
    ((networkOperation a s ⊤ 1 op u.old).map (fun after => {u with old := after}))) = _
  simp only [step,Option.map_some]

/-- Take the metric perturbation in the actual retained operation alphabet.
    Every independently admitted metric is reached by the difference from the
    current operand. The actual network, including its scalar and schedule, is
    updated by the native producer at the metric field alone. -/
theorem independent_metric_reception
    (H : {H : MetricSourceProbe ⊤ // H ∈ wickOriginalMetricNeighborhood ⊤}) :
    let u := Live
    let K := H.val - u.old.data.metric.val
    let v := {u with old := {u.old with data := {u.old.data with metric := H}}}
    neutralExecute a s ⊤ 1 I (.varyMetric K) u = some v ∧
    constructedLicensing Task (⟨u,[.varyMetric K]⟩ : NeutralHistory a s ⊤ 1 I) (some (originalEHActMetric H.val)) ∧
    ∀ question : WholeQuestion ⊤ 1 I, actualAnswers a s ⊤ 1 I law ⟨u,[.varyMetric K]⟩ question =
      some (neutralCompleteObserve a s ⊤ 1 I law v question) := by
  classical
  intro u K v
  have value : u.old.data.metric.val + K = H.val := by dsimp only [K]; abel
  have inside : u.old.data.metric.val + K ∈ wickOriginalMetricNeighborhood ⊤ := value.symm ▸ H.property
  have same : (⟨u.old.data.metric.val + K,inside⟩ : {h : MetricSourceProbe ⊤ // h ∈ wickOriginalMetricNeighborhood ⊤}) = H :=
    Subtype.ext value
  have rawStep : execute a s ⊤ 1 I (.varyMetric K) (neutralToRaw a s ⊤ 1 I u) =
      some {neutralToRaw a s ⊤ 1 I u with old := v.old} := by
    change (if h : u.old.data.metric.val + K ∈ wickOriginalMetricNeighborhood ⊤ then
        some {neutralToRaw a s ⊤ 1 I u with old := {u.old with data := {u.old.data with metric := ⟨_,h⟩}}}
      else none) = _
    rw [dif_pos inside,same]
  have step : neutralExecute a s ⊤ 1 I (.varyMetric K) u = some v := by
    unfold neutralExecute
    exact congrArg (Option.map (fun y => {u with native := y.native,old := y.old})) rawStep
  refine ⟨step,(live_one_call_license a s I z F μ J law (.varyMetric K) _).mpr ⟨v,step,rfl⟩,?_⟩
  intro question
  rw [live_call_answers]
  change (neutralExecute a s ⊤ 1 I (.varyMetric K) u).map _ = _
  simp only [step,Option.map_some]

/-- Test the registered request at index zero with correction zero. Its actual
    delay is two. The elected call has no endpoint, licence or neutral answer. -/
theorem registered_wrong_correction :
    let u := Live
    let op : NetworkOperation 1 := .certifyRadar 0 0
    networkOperation a s ⊤ 1 op u.old = none ∧
    (∀ m, ¬constructedLicensing Task (⟨u,[.old op]⟩ : NeutralHistory a s ⊤ 1 I) m) ∧
    ∀ question : WholeQuestion ⊤ 1 I, actualAnswers a s ⊤ 1 I law ⟨u,[.old op]⟩ question = none := by
  classical
  intro u op
  have outside : ¬requestDomain a s ⊤ 1 u.old.data 0 0 := by
    rintro ⟨r,registered,_,_,_,_,_,_,_,correction,_⟩
    have same : protocolRequest = r := Option.some.inj (show some protocolRequest = some r from registered)
    cases same
    norm_num [protocolRequest] at correction
  have step : networkOperation a s ⊤ 1 op u.old = none := by
    change (if requestDomain a s ⊤ 1 u.old.data 0 0 then some u.old.data else none).map _ = none
    simp only [if_neg outside,Option.map_none]
  refine ⟨step,?_,?_⟩
  · intro m licence
    obtain ⟨after,returned,_⟩ := (cut_old_license_iff a s I z F μ J law op m).mp licence
    rw [step] at returned
    cases returned
  · intro question
    rw [live_call_answers,old_endpoint]
    change (Option.map _ ((networkOperation a s ⊤ 1 op u.old).map _)) = _
    simp only [step,Option.map_none]

end AASC.SMOriginalJointLedger159

#check AASC.SMOriginalJointLedger159.liveNeutral
#print axioms AASC.SMOriginalJointLedger159.liveNeutral
#check AASC.SMOriginalJointLedger159.live_source_keys
#print axioms AASC.SMOriginalJointLedger159.live_source_keys
#check AASC.SMOriginalJointLedger159.massFromField
#print axioms AASC.SMOriginalJointLedger159.massFromField
#check AASC.SMOriginalJointLedger159.live_mass_readback
#print axioms AASC.SMOriginalJointLedger159.live_mass_readback
#check AASC.SMOriginalJointLedger159.live_structural_ledger
#print axioms AASC.SMOriginalJointLedger159.live_structural_ledger
#check AASC.SMOriginalJointLedger159.charged_transport_profile
#print axioms AASC.SMOriginalJointLedger159.charged_transport_profile
#check AASC.SMOriginalJointLedger159.occupied_instrument_and_family_cut
#print axioms AASC.SMOriginalJointLedger159.occupied_instrument_and_family_cut
#check AASC.SMOriginalJointLedger159.live_gate_from_preparation
#print axioms AASC.SMOriginalJointLedger159.live_gate_from_preparation
#check AASC.SMOriginalJointLedger159.live_network_receiver_ports
#print axioms AASC.SMOriginalJointLedger159.live_network_receiver_ports
#check AASC.SMOriginalJointLedger159.live_enriched_kernel_license
#print axioms AASC.SMOriginalJointLedger159.live_enriched_kernel_license
#check AASC.SMOriginalJointLedger159.live_one_call_license
#print axioms AASC.SMOriginalJointLedger159.live_one_call_license
#check AASC.SMOriginalJointLedger159.live_call_answers
#print axioms AASC.SMOriginalJointLedger159.live_call_answers
#check AASC.SMOriginalJointLedger159.cut_old_license_iff
#print axioms AASC.SMOriginalJointLedger159.cut_old_license_iff
#check AASC.SMOriginalJointLedger159.same_cut_enriched_certificates
#print axioms AASC.SMOriginalJointLedger159.same_cut_enriched_certificates
#check AASC.SMOriginalJointLedger159.independent_metric_reception
#print axioms AASC.SMOriginalJointLedger159.independent_metric_reception
#check AASC.SMOriginalJointLedger159.registered_wrong_correction
#print axioms AASC.SMOriginalJointLedger159.registered_wrong_correction
