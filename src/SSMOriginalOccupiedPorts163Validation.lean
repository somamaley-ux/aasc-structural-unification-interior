import SSMOriginalVacuum162Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalOccupiedPorts163

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.SourceOrderMetric AASCKleinGordon.StructuralSM.SourceOrderOriginal
open AASCKleinGordon.StructuralSM.NativeOrderDeformation
open SourceQualified.Stabilizer
open SSMOriginalReceivingNeutralHistories SSMOriginalReceivingRetainedPhaseInterpreter
open SSMOriginalReceivingNeutralBasisHistories SSMOriginalReceivingA1BasisPorts
open AASC.SMOriginalJointLedger159 AASC.SMOriginalLiveOrder160 AASC.SMOriginalFullField161
open AASC.SMOriginalNetworkInterface147 (currentNeutral)

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]
  (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
  (J : Opens CoordinatePoint) (H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint))

local notation "initialCut" => liveNeutral a s I z F μ J
local notation "inputDiagram" => liveRaw a s I z F μ J
local notation "originalMode" => SSMOriginalSourceConcretePreparedWitness.mode
local notation "orderCalls" => orderFirst a s ⊤ 1 I inputDiagram H originalMode 1
local notation "deformCalls" => metricFirst a s ⊤ 1 I inputDiagram H originalMode 1
local notation "finalCut" => currentNeutral a s ⊤ 1 I (fullFinal a s I z F μ J H)
local notation "BasisHistory" => AdmittedPresentation a s ⊤ 1 I

/-- The admitted A1 receiving presentations come from executing each ordered programme
    at the same original two-site input and applying the original gate equivalence. -/
def orderedBasisPresentations : BasisHistory × BasisHistory := by
  let gates := live_order_histories_qualified a s I z F μ J H
  let left : NeutralHistory a s ⊤ 1 I := ⟨initialCut, orderCalls⟩
  let right : NeutralHistory a s ⊤ 1 I := ⟨initialCut, deformCalls⟩
  exact ⟨⟨left,(actual_history_gate_raw_square a s ⊤ 1 I left).mpr gates.1⟩,
    ⟨right,(actual_history_gate_raw_square a s ⊤ 1 I right).mpr gates.2.1⟩⟩

local notation "pOrder" => Prod.fst (orderedBasisPresentations a s I z F μ J H)
local notation "pDeform" => Prod.snd (orderedBasisPresentations a s I z F μ J H)

theorem ordered_presentations_source_keys :
    (pOrder).val.original = initialCut ∧ (pOrder).val.program = orderCalls ∧
    (pDeform).val.original = initialCut ∧ (pDeform).val.program = deformCalls ∧
    neutralRun a s ⊤ 1 I (pOrder).val.program (pOrder).val.original = some finalCut ∧
    neutralRun a s ⊤ 1 I (pDeform).val.program (pDeform).val.original = some finalCut := by
  have runs := live_neutral_order_runs a s I z F μ J H
  exact ⟨rfl,rfl,rfl,rfl,runs.1,runs.2⟩

/-- Original basis changes leave the complete pre-evaluation programme intact. -/
theorem ordered_presentations_separated (g : FiveUnitaryCoefficientGroup I) :
    admittedBasisEquiv a s ⊤ 1 I g pOrder ≠ pDeform ∧ pOrder ≠ pDeform := by
  have split : orderCalls ≠ deformCalls := by
    intro same
    exact (live_order_histories_qualified a s I z F μ J H).2.2
      (congrArg (word a ⊤ 1) same)
  exact ⟨fun same => split (congrArg (fun p : BasisHistory => p.val.program) same),
    fun same => split (congrArg (fun p : BasisHistory => p.val.program) same)⟩

/-- The first failure in any later word is reported at its original absolute index. -/
private theorem after_two_successful_calls
    (first second : SourceOperation ⊤ 1) (more : List (SourceOperation ⊤ 1))
    (u v : NeutralSource a s ⊤ 1 I) (run : neutralRun a s ⊤ 1 I [first,second] u = some v) :
    neutralFirstFailure a s ⊤ 1 I ([first,second] ++ more) u =
      ((neutralFirstFailure a s ⊤ 1 I more v).map Nat.succ).map Nat.succ := by
  cases h₁ : neutralExecute a s ⊤ 1 I first u with
  | none => simp [neutralRun,h₁] at run
  | some mid =>
    cases h₂ : neutralExecute a s ⊤ 1 I second mid with
    | none => simp [neutralRun,h₁,h₂] at run
    | some out =>
      have reached : out = v := by simpa [neutralRun,h₁,h₂] using run
      subst v
      simp only [List.cons_append,List.nil_append,neutralFirstFailure,h₁,h₂]

theorem ordered_boundary_at_each_continuation (law : LocalLaw.LocalLawParameters)
    (more : List (SourceOperation ⊤ 1)) :
    (ports a s ⊤ 1 I law (pOrder).val).boundary more =
      ((neutralFirstFailure a s ⊤ 1 I more finalCut).map Nat.succ).map Nat.succ ∧
    (ports a s ⊤ 1 I law (pDeform).val).boundary more =
      ((neutralFirstFailure a s ⊤ 1 I more finalCut).map Nat.succ).map Nat.succ := by
  have runs := live_neutral_order_runs a s I z F μ J H
  exact ⟨after_two_successful_calls a s I _ _ more initialCut finalCut runs.1,
    after_two_successful_calls a s I _ _ more initialCut finalCut runs.2⟩

/-- The original comparison tuple reads only the result of native execution:
    the old network receiver, native preparation class and family response class. -/
private theorem basis_comparison_of_run
    (law : LocalLaw.LocalLawParameters) (h k : NeutralHistory a s ⊤ 1 I)
    (same : neutralRun a s ⊤ 1 I h.program h.original = neutralRun a s ⊤ 1 I k.program k.original) :
    SSMOriginalReceivingA1BasisPorts.comparison a s ⊤ 1 I law h =
      SSMOriginalReceivingA1BasisPorts.comparison a s ⊤ 1 I law k := by
  have old : oldComparison a s ⊤ 1 I h = oldComparison a s ⊤ 1 I k := by
    unfold oldComparison
    rw [same]
  have quantum : quantumPreparation a s ⊤ 1 I h = quantumPreparation a s ⊤ 1 I k := by
    unfold quantumPreparation
    rw [same]
  have obs : observedFamilyUse a s ⊤ 1 I law h = observedFamilyUse a s ⊤ 1 I law k := by
    funext e
    unfold observedFamilyUse
    rw [same]
  have family : fieldResponses a s ⊤ 1 I law h = fieldResponses a s ⊤ 1 I law k :=
    congrArg (Quotient.mk (responseSetoid I)) obs
  unfold SSMOriginalReceivingA1BasisPorts.comparison
  rw [old,quantum,family]

/-- All seven original A1 receiving ports agree on these two presented histories.
    The transport and boundary ports retain their complete continuation arguments. -/
theorem ordered_presentations_same_ports (law : LocalLaw.LocalLawParameters) :
    ports a s ⊤ 1 I law (pOrder).val = ports a s ⊤ 1 I law (pDeform).val := by
  let h := (pOrder).val
  let k := (pDeform).val
  have runs := live_neutral_order_runs a s I z F μ J H
  have sameResult : neutralRun a s ⊤ 1 I h.program h.original =
      neutralRun a s ⊤ 1 I k.program k.original := runs.1.trans runs.2.symm
  have cmp := basis_comparison_of_run a s I law h k sameResult
  have fam : fieldResponses a s ⊤ 1 I law h = fieldResponses a s ⊤ 1 I law k :=
    congrArg (fun v : SSMOriginalReceivingA1BasisPorts.Comparison a s ⊤ 1 I => v.2.2) cmp
  have boundary (more : List (SourceOperation ⊤ 1)) :
      enrichedFirstFailure a s ⊤ 1 I (append a s ⊤ 1 I h more) =
        enrichedFirstFailure a s ⊤ 1 I (append a s ⊤ 1 I k more) := by
    have b := ordered_boundary_at_each_continuation a s I z F μ J H law more
    exact b.1.trans b.2.symm
  have gates (more : List (SourceOperation ⊤ 1)) :
      enrichedGate a s ⊤ 1 I (append a s ⊤ 1 I h more) =
        enrichedGate a s ⊤ 1 I (append a s ⊤ 1 I k more) := by
    change (neutralSourceGate a s ⊤ 1 I initialCut ∧
      enrichedFirstFailure a s ⊤ 1 I (append a s ⊤ 1 I h more) = none) =
      (neutralSourceGate a s ⊤ 1 I initialCut ∧
      enrichedFirstFailure a s ⊤ 1 I (append a s ⊤ 1 I k more) = none)
    rw [boundary more]
  have transportEq : SSMOriginalReceivingA1BasisPorts.transport a s ⊤ 1 I law h =
      SSMOriginalReceivingA1BasisPorts.transport a s ⊤ 1 I law k := by
    funext more
    have after : neutralRun a s ⊤ 1 I (h.program ++ more) h.original =
        neutralRun a s ⊤ 1 I (k.program ++ more) k.original :=
      (neutral_history_append_run a s I h.program more h.original).trans
        ((congrArg (fun res => Option.bind res (neutralRun a s ⊤ 1 I more)) sameResult).trans
          (neutral_history_append_run a s I k.program more k.original).symm)
    have cmpLater := basis_comparison_of_run a s I law
      (append a s ⊤ 1 I h more) (append a s ⊤ 1 I k more) after
    unfold SSMOriginalReceivingA1BasisPorts.transport
    rw [gates more,cmpLater]
  have refs : boundaryReference a s ⊤ 1 I h = boundaryReference a s ⊤ 1 I k := by
    funext more
    unfold boundaryReference
    apply congrArg₂ BoundaryReference.mk (boundary more)
    exact congrArg (fun p : Prop => @decide p (Classical.propDecidable p)) (gates more)
  have status : enrichedGate a s ⊤ 1 I h = enrichedGate a s ⊤ 1 I k :=
    propext ⟨fun _ => (pDeform).property, fun _ => (pOrder).property⟩
  change ports a s ⊤ 1 I law h = ports a s ⊤ 1 I law k
  unfold ports
  rw [fam,cmp,transportEq,funext boundary,refs,status]

end AASC.SMOriginalOccupiedPorts163

namespace AASC.SMOriginalOccupiedPorts163

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace Matrix
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.PhysicalConnection AASCKleinGordon.StructuralSM.ActualGauge
open AASCKleinGordon.StructuralSM.ActualLawReception
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
open AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.OperationalSR AASC.KernelReference
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction
open SSMOriginalReceivingNeutralHistories SSMOriginalReceivingNeutralMetricTask
open AASC.SMOriginalJointLedger159 AASC.SMOriginalLiveOrder160 AASC.SMOriginalFullField161
open AASC.SMOriginalVacuum162
open scoped Matrix.Norms.Operator

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]

/-- The weak fundamental and integer hypercharge-three connection on the
    declared doublet, formed from the two retained functions at their own point. -/
def doubletConnectionAt (X : RawFormedFieldSource a s ⊤ 1 I) (j : Fin 4) : WeakMatrix :=
  X.potential.weak j X.point + ((3 : ℂ) * X.potential.abelian j X.point) • (1 : WeakMatrix)

variable (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
  (J : Opens CoordinatePoint) (H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint))
  (law : LocalLaw.LocalLawParameters)

local notation "fullY" => fullFinal a s I z F μ J H
local notation "currentY" => AASC.SMOriginalNetworkInterface147.currentNeutral a s ⊤ 1 I fullY

/-- The original physical gauge operation changes the connection by its
    affine law, including the derivative of the charge-three character. -/
theorem marked_doublet_connection_gauge (g : GlobalPhysicalGaugeFunction) (j : Fin 4) :
    let X := fullY
    let k := g.value X.point
    let dW := fderiv ℝ (weakFunction g.value) X.point (originalCoordinateDirection j)
    let dz := fderiv ℝ (abelianFunction g.value) X.point (originalCoordinateDirection j)
    let phase := (k.2.2 : ℂ) ^ (3 : ℤ)
    let Q := phase • k.2.1.val
    let Qinv := star phase • k.2.1.valᴴ
    let V := characterVelocity 3 (k.2.2 : ℂ) dz • k.2.1.val + phase • dW
    rawFieldExecute a s ⊤ 1 I (.gauge g) X = some (rawFieldGauge a s ⊤ 1 I g X) ∧
    doubletConnectionAt a s I (rawFieldGauge a s ⊤ 1 I g X) j =
      Q * doubletConnectionAt a s I X j * Qinv - V * Qinv := by
  intro X k dW dz phase Q Qinv V
  refine ⟨rfl,?_⟩
  change (transformedFormedConnection X.point X.potential g).weak j X.point +
    ((3 : ℂ) * (transformedFormedConnection X.point X.potential g).abelian j X.point) •
    (1 : WeakMatrix) = _
  rw [actual_formed_weak_value_update,actual_formed_phase_value_update]
  exact weighted_fundamental_connection_image k.2.2 3 (specialToUnitary 2 k.2.1)
    (X.potential.weak j X.point) dW (X.potential.abelian j X.point) dz

/-- The actual marked connection sends the declared lower background to
    nonzero upper and lower components in two of its original directions. -/
theorem marked_doublet_connection_components :
    let v := (fixedFamilyParameters a s ⊤ 1 I law currentY).vacuum
    let c : ℂ := ((v / Real.sqrt 2 : ℝ) : ℂ)
    let h := realizedHiggsBackground v
    (doubletConnectionAt a s I fullY 0).mulVec h = ![c,0] ∧
    (doubletConnectionAt a s I fullY 1).mulVec h = ![0,-Complex.I*c] ∧
    c ≠ 0 ∧ -Complex.I*c ≠ 0 := by
  intro v c h
  have mat₀ : doubletConnectionAt a s I fullY 0 = weakX := by
    change weakX + ((3 : ℂ) * 0) • (1 : WeakMatrix) = weakX
    simp
  have mat₁ : doubletConnectionAt a s I fullY 1 = weakY := by
    change weakY + ((3 : ℂ) * 0) • (1 : WeakMatrix) = weakY
    simp
  have hc : c ≠ 0 := by
    change (((law.higgsV / Real.sqrt 2 : ℝ) : ℂ)) ≠ 0
    exact_mod_cast div_ne_zero (ne_of_gt law.higgsV_pos) LocalLaw.Higgs.sqrt_two_nonzero
  refine ⟨?_,?_,hc,mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hc⟩
  · rw [mat₀]
    change weakX.mulVec ![0,c] = ![c,0]
    funext i
    fin_cases i <;> simp [weakX,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · rw [mat₁]
    change weakY.mulVec ![0,c] = ![0,-Complex.I*c]
    funext i
    fin_cases i <;> simp [weakY,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

/-- The two distinct images produced by the actual connection both give
    zero when queried through the reached endpoint's registered potential. -/
theorem marked_doublet_connection_shell_answers :
    let h := realizedHiggsBackground (fixedFamilyParameters a s ⊤ 1 I law currentY).vacuum
    let x := (doubletConnectionAt a s I fullY 0).mulVec h
    let y := (doubletConnectionAt a s I fullY 1).mulVec h
    let f : NeutralHistory a s ⊤ 1 I := ⟨currentY,[]⟩
    x ≠ y ∧ actualAnswers a s ⊤ 1 I law f (registeredPotentialQuestion I (higgsCoordinates.symm x)) =
      some (0 : ℝ) ∧
    actualAnswers a s ⊤ 1 I law f (registeredPotentialQuestion I (higgsCoordinates.symm y)) =
      some (0 : ℝ) := by
  intro h x y f
  let c : ℂ := ((law.higgsV / Real.sqrt 2 : ℝ) : ℂ)
  obtain ⟨hx,hy,hc,_⟩ := marked_doublet_connection_components a s I z F μ J H law
  have one : x = ![c,0] := hx
  have two : y = ![0,-Complex.I*c] := hy
  have radius : Complex.normSq c = law.higgsV^2/2 := by
    simpa only [LocalLaw.Higgs.normSquared,LocalLaw.Higgs.background,Complex.normSq_zero,zero_add]
      using LocalLaw.Higgs.background_norm law.higgsV
  have shell := (full_endpoint_radial_contrast a s I z F μ J H law).2.2.2
  refine ⟨?_,(shell _).2 ?_,(shell _).2 ?_⟩
  · intro same
    have row := congrFun (one.symm.trans (same.trans two)) 0
    exact hc row
  · rw [one]
    change Complex.normSq c + Complex.normSq 0 = law.higgsV^2/2
    simpa only [Complex.normSq_zero,add_zero] using radius
  · rw [two]
    change Complex.normSq 0 + Complex.normSq (-Complex.I*c) = law.higgsV^2/2
    simpa only [Complex.normSq_zero,zero_add,Complex.normSq_mul,Complex.normSq_neg,
      Complex.normSq_I,one_mul] using radius

/-- The declared quotient action fixes this same source's represented Higgs
    background precisely on the weak/phase stabilizer. -/
theorem marked_law_background_stabilizer (g : SMGroup) :
    let v := (fixedFamilyParameters a s ⊤ 1 I law currentY).vacuum
    lawHiggsAction law (QuotientGroup.mk g) (realizedHiggsBackground v) =
      realizedHiggsBackground v ↔
      g.2.1.val = Matrix.diagonal ![(g.2.2 : ℂ)^3,((g.2.2 : ℂ)^3)⁻¹] := by
  intro v
  change smHiggs g (realizedHiggsBackground v) = realizedHiggsBackground v ↔ _
  exact realized_background_stabilizer v law.higgsV_pos g

/-- On that stabilizer the upper component has character six and the lower
    component is fixed, independently of the colour component. -/
theorem marked_residual_doublet_action (g : SMGroup) (φ : LocalLaw.Higgs.Doublet)
    (fixes : lawHiggsAction law (QuotientGroup.mk g)
      (realizedHiggsBackground (fixedFamilyParameters a s ⊤ 1 I law currentY).vacuum) =
      realizedHiggsBackground (fixedFamilyParameters a s ⊤ 1 I law currentY).vacuum) :
    lawHiggsAction law (QuotientGroup.mk g) (higgsCoordinates φ) =
      higgsCoordinates ((g.2.2 : ℂ)^6 * φ.1,φ.2) := by
  have diagonal := (marked_law_background_stabilizer a s I z F μ J H law g).mp fixes
  let t : ℂ := g.2.2
  have ht : t ≠ 0 := (Unitary.toUnits g.2.2).ne_zero
  change t^3 • (g.2.1.val.mulVec (higgsCoordinates φ)) = _
  rw [diagonal]
  funext i
  fin_cases i
  · change t^3 * ((Matrix.diagonal ![t^3,(t^3)⁻¹]).mulVec (higgsCoordinates φ) 0) = t^6 * φ.1
    simp only [Matrix.mulVec_diagonal]
    change t^3*(t^3*φ.1) = t^6*φ.1
    ring
  · change t^3 * ((Matrix.diagonal ![t^3,(t^3)⁻¹]).mulVec (higgsCoordinates φ) 1) = φ.2
    simp only [Matrix.mulVec_diagonal]
    change t^3*((t^3)⁻¹*φ.2) = φ.2
    rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 3 ht),one_mul]

/-- The abelian charge-current derivative is read from the same reached
    neutral receiver, at the marked point and the installed EH metric. -/
theorem marked_eh_higgs_current :
    let p := (fullFinal a s I z F μ J H).point
    let x := currentY
    let r := neutralPresent a s ⊤ 1 I law x
    let response := sameReceiverHiggsCurrent a s ⊤ 1 I law r p 0 higgsCurrentProbeDirection
      higgsCurrentProbeField higgsCurrentProbeJet
    let G := originalEHActMetric H.val p
    response = 6 * nativeRealClockVolume G * G⁻¹ 0 0 ∧
    HasDerivAt (fun t : ℝ => sameSourceHiggsDensity a s ⊤ 1 I law x p
      (fun j => (0 : AbelianConnectionJet) j + t * higgsCurrentProbeDirection j)
      higgsCurrentProbeField higgsCurrentProbeJet) response 0 := by
  intro p x r response G
  have square := actual_same_source_current_receiver_square a s ⊤ 1 I law x p
    0 higgsCurrentProbeDirection higgsCurrentProbeField higgsCurrentProbeJet
  change response = _ at square
  rw [square]
  exact ⟨actual_current_probe_value G,
    actual_same_source_current_is_density_derivative a s ⊤ 1 I law x p 0 higgsCurrentProbeDirection
      higgsCurrentProbeField higgsCurrentProbeJet⟩

/-- At the original two-site preparation's own admitted flat EH target the
    measured current is minus six. The independent metric remains explicit. -/
theorem marked_flat_eh_higgs_current :
    let T := (liveRaw a s I z F μ J).old.data.metric
    let Y := fullFinal a s I z F μ J T
    let x := AASC.SMOriginalNetworkInterface147.currentNeutral a s ⊤ 1 I Y
    sameReceiverHiggsCurrent a s ⊤ 1 I law (neutralPresent a s ⊤ 1 I law x) Y.point
      0 higgsCurrentProbeDirection higgsCurrentProbeField higgsCurrentProbeJet = -6 := by
  intro T Y x
  have read :
      sameReceiverHiggsCurrent a s ⊤ 1 I law (neutralPresent a s ⊤ 1 I law x) Y.point
        0 higgsCurrentProbeDirection higgsCurrentProbeField higgsCurrentProbeJet =
      higgsGaugeCurrent (originalEHActMetric T.val Y.point) 0 higgsCurrentProbeDirection
        higgsCurrentProbeField higgsCurrentProbeJet :=
    actual_same_source_current_receiver_square a s ⊤ 1 I law x Y.point 0
      higgsCurrentProbeDirection higgsCurrentProbeField higgsCurrentProbeJet
  have flat : originalEHActMetric T.val Y.point = metric := by
    change originalEHActMetric (0 : MetricSourceProbe (⊤ : Opens CoordinatePoint)) Y.point = metric
    rw [sr_zero_operand_is_same_flat_metric,original_eh_native_flat_value]
  rw [read,actual_current_probe_value,flat,canonical_metric_inverse,nativeRealClockVolume,
    canonical_lorentz_metric_det]
  norm_num [metric,Matrix.diagonal]

end AASC.SMOriginalOccupiedPorts163

namespace AASC.SMOriginalOccupiedPorts163

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.SourceOrderOriginal
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction
open SSMOriginalReceivingNeutralHistories SSMOriginalReceivingNeutralMetricTask
open AASC.SMOriginalJointLedger159 AASC.SMOriginalLiveOrder160 AASC.SMOriginalFullField161
open AASC.SMOriginalVacuum162

/-- An affine input to the original two-component complex potential reader.
The line parameter varies the probe sent to that reader. -/
def doubletPoint (line : LocalLaw.Higgs.Doublet × LocalLaw.Higgs.Doublet) (t : ℝ) :
    LocalLaw.Higgs.Doublet :=
  (line.1.1 + (t : ℂ)*line.2.1, line.1.2 + (t : ℂ)*line.2.2)

/-- The mixed coefficient uses all four real coordinates of the complex direction. -/
def lineCrossTerm (b d : LocalLaw.Higgs.Doublet) : ℝ :=
  2*(b.1.re*d.1.re + b.1.im*d.1.im + b.2.re*d.2.re + b.2.im*d.2.im)

theorem original_doublet_line_norm (b d : LocalLaw.Higgs.Doublet) (t : ℝ) :
    LocalLaw.Higgs.normSquared (doubletPoint (b,d) t) =
      LocalLaw.Higgs.normSquared b + t*lineCrossTerm b d + t^2*LocalLaw.Higgs.normSquared d := by
  simp only [doubletPoint, LocalLaw.Higgs.normSquared, lineCrossTerm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]
  (z : EdgePhases I) (F : OriginalFamilyBasis I) (ε : {r : ℝ // 0 < r})
  (J : Opens CoordinatePoint) (H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint))
  (law : LocalLaw.LocalLawParameters)

local notation "fieldEnd" => AASC.SMOriginalNetworkInterface147.currentNeutral a s ⊤ 1 I
  (fullFinal a s I z F ε J H)
local notation "fieldStart" => liveNeutral a s I z F ε J
local notation "rawStart" => liveRaw a s I z F ε J
local notation "markedMode" => SSMOriginalSourceConcretePreparedWitness.mode

/-- Evaluate the original registered coordinate at every point of the specified line. -/
def reachedDoubletCurve (line : LocalLaw.Higgs.Doublet × LocalLaw.Higgs.Doublet) (t : ℝ) : ℝ :=
  neutralCompleteObserve a s ⊤ 1 I law fieldEnd
    (registeredPotentialQuestion I (doubletPoint line t))

local notation "response" => reachedDoubletCurve a s I z F ε J H law

theorem reached_doublet_line_readback (w : List (SourceOperation ⊤ 1))
    (branch : w = orderFirst a s ⊤ 1 I rawStart H markedMode 1 ∨
      w = metricFirst a s ⊤ 1 I rawStart H markedMode 1)
    (line : LocalLaw.Higgs.Doublet × LocalLaw.Higgs.Doublet) (t : ℝ) :
    let h : NeutralHistory a s ⊤ 1 I := ⟨fieldStart,w⟩
    let f : NeutralHistory a s ⊤ 1 I := ⟨fieldEnd,[]⟩
    let q := registeredPotentialQuestion I (doubletPoint line t)
    constructedLicensing (SSMOriginalReceivingNeutralMetricTask.task a s ⊤ 1 I law) h
      (some (originalEHActMetric H.val)) ∧
    constructedLicensing (SSMOriginalReceivingNeutralMetricTask.task a s ⊤ 1 I law) f
      (some (originalEHActMetric H.val)) ∧
    actualAnswers a s ⊤ 1 I law h q = some (response line t) ∧
    actualAnswers a s ⊤ 1 I law f q = some (response line t) := by
  intro h f q
  have rd := full_endpoint_potential_answers a s I z F ε J H law w branch
  exact ⟨rd.1,rd.2.1,rd.2.2.2 (doubletPoint line t)⟩

/-- The algebraic lower-doublet example in BCRS-2EWH is realized by this
registered potential reader at the law's original radius and coefficient. -/
theorem registered_one_doublet_example (w : List (SourceOperation ⊤ 1))
    (branch : w = orderFirst a s ⊤ 1 I rawStart H markedMode 1 ∨
      w = metricFirst a s ⊤ 1 I rawStart H markedMode 1) :
    let r := law.higgsV / Real.sqrt 2
    let h : NeutralHistory a s ⊤ 1 I := ⟨fieldStart,w⟩
    let f : NeutralHistory a s ⊤ 1 I := ⟨fieldEnd,[]⟩
    0 < r ∧ 0 < law.higgsLambda ∧
    LocalLaw.Higgs.background law.higgsV = ((0 : ℂ), (r : ℂ)) ∧
    ∀ φ : LocalLaw.Higgs.Doublet,
      actualAnswers a s ⊤ 1 I law h (registeredPotentialQuestion I φ) =
        some (law.higgsLambda * (LocalLaw.Higgs.normSquared φ - r^2)^2) ∧
      actualAnswers a s ⊤ 1 I law f (registeredPotentialQuestion I φ) =
        some (law.higgsLambda * (LocalLaw.Higgs.normSquared φ - r^2)^2) := by
  intro r h f
  have hr : r^2 = law.higgsV^2 / 2 := by
    dsimp only [r]
    rw [div_pow,Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  refine ⟨div_pos law.higgsV_pos (Real.sqrt_pos.2 (by norm_num)),law.higgsLambda_pos,rfl,?_⟩
  intro φ
  rw [hr]
  exact (full_endpoint_potential_answers a s I z F ε J H law w branch).2.2.2 φ

theorem reached_doublet_quartic (b d : LocalLaw.Higgs.Doublet) (t : ℝ) :
    response (b,d) t = law.higgsLambda *
      (LocalLaw.Higgs.normSquared b - law.higgsV^2/2 +
       t*lineCrossTerm b d + t^2*LocalLaw.Higgs.normSquared d)^2 := by
  change LocalLaw.Higgs.potential law.higgsLambda law.higgsV (doubletPoint (b,d) t) = _
  rw [LocalLaw.Higgs.potential, original_doublet_line_norm]
  ring

/-- The original vacuum doublet supplies the lower component. Translating the
real upper component gives actual registered input curves for the span. -/
def transverseProbe (v shift : ℝ) : LocalLaw.Higgs.Doublet × LocalLaw.Higgs.Doublet :=
  (((shift : ℂ), (LocalLaw.Higgs.background v).2), (1,0))

local notation "basisAt" => fun j : ℝ => response (transverseProbe law.higgsV j)

theorem transverse_probe_answer (shift t : ℝ) :
    response (transverseProbe law.higgsV shift) t = law.higgsLambda*(t+shift)^4 := by
  have lower : Complex.normSq (LocalLaw.Higgs.background law.higgsV).2 = law.higgsV^2/2 := by
    simpa only [LocalLaw.Higgs.normSquared, LocalLaw.Higgs.background,
      Complex.normSq_zero,zero_add] using LocalLaw.Higgs.background_norm law.higgsV
  have atPoint : doubletPoint (transverseProbe law.higgsV shift) t =
      (((shift + t : ℝ) : ℂ), (LocalLaw.Higgs.background law.higgsV).2) := by
    simp [doubletPoint,transverseProbe]
  change LocalLaw.Higgs.potential law.higgsLambda law.higgsV _ = _
  rw [atPoint,LocalLaw.Higgs.potential,LocalLaw.Higgs.normSquared]
  simp only [Complex.normSq_ofReal,lower]
  ring

/-- Recover the whole observed response from five attained curves. -/
theorem five_attained_doublet_curves_suffice (b d : LocalLaw.Higgs.Doublet) :
    ∃ a₀ a₁ a₂ a₃ a₄ : ℝ,
      response (b,d) = a₀ • basisAt 0 + a₁ • basisAt 1 + a₂ • basisAt (-1) +
        a₃ • basisAt 2 + a₄ • basisAt (-2) := by
  let k := LocalLaw.Higgs.normSquared b - law.higgsV^2/2
  let l := lineCrossTerm b d
  let n := LocalLaw.Higgs.normSquared d
  let e₂ := (k^2 - (l^2+2*k*n)/6)/12
  let e₁ := (l^2+2*k*n)/6 - 4*e₂
  let o₂ := (2*k*l-2*l*n)/24
  let o₁ := 2*l*n/4 - 2*o₂
  refine ⟨n^2-e₁-e₂,(e₁+o₁)/2,(e₁-o₁)/2,(e₂+o₂)/2,(e₂-o₂)/2,?_⟩
  funext t
  change response (b,d) t = (n^2-e₁-e₂)*basisAt 0 t + ((e₁+o₁)/2)*basisAt 1 t +
    ((e₁-o₁)/2)*basisAt (-1) t + ((e₂+o₂)/2)*basisAt 2 t + ((e₂-o₂)/2)*basisAt (-2) t
  rw [reached_doublet_quartic]
  simp only [transverse_probe_answer]
  change law.higgsLambda*(k + t*l + t^2*n)^2 = _
  dsimp only [e₁,e₂,o₁,o₂]
  ring

theorem reached_doublet_span :
    Submodule.span ℝ (Set.range response) = Submodule.span ℝ
      ({basisAt 0,basisAt 1,basisAt (-1),basisAt 2,basisAt (-2)} : Set (ℝ → ℝ)) := by
  let gen : Set (ℝ → ℝ) := {basisAt 0,basisAt 1,basisAt (-1),basisAt 2,basisAt (-2)}
  let space := Submodule.span ℝ gen
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨b,d⟩,rfl⟩
    obtain ⟨c₀,c₁,c₂,c₃,c₄,repr⟩ := five_attained_doublet_curves_suffice a s I z F ε J H law b d
    have member (j : ℝ) (hj : j = 0 ∨ j = 1 ∨ j = -1 ∨ j = 2 ∨ j = -2) : basisAt j ∈ space := by
      apply Submodule.subset_span
      rcases hj with h | h | h | h | h <;> subst j <;> simp [gen]
    rw [repr]
    exact space.add_mem (space.add_mem (space.add_mem (space.add_mem
      (space.smul_mem c₀ (member 0 (by simp))) (space.smul_mem c₁ (member 1 (by simp))))
      (space.smul_mem c₂ (member (-1) (by simp)))) (space.smul_mem c₃ (member 2 (by simp))))
      (space.smul_mem c₄ (member (-2) (by simp)))
  · apply Submodule.span_mono
    intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with h | h | h | h | h <;> exact ⟨_,h.symm⟩

theorem five_attained_doublet_curves_independent :
    LinearIndependent ℝ ![basisAt 0,basisAt 1,basisAt (-1),basisAt 2,basisAt (-2)] := by
  apply Fintype.linearIndependent_iff.mpr
  intro c rel i
  rw [Fin.sum_univ_five] at rel
  have sample (x : ℝ) :
      c 0*x^4 + c 1*(x+1)^4 + c 2*(x-1)^4 + c 3*(x+2)^4 + c 4*(x-2)^4 = 0 := by
    have v := congrFun rel x
    change c 0*basisAt 0 x + c 1*basisAt 1 x + c 2*basisAt (-1) x +
      c 3*basisAt 2 x + c 4*basisAt (-2) x = 0 at v
    simp only [transverse_probe_answer] at v
    have scaled : law.higgsLambda * (c 0*x^4 + c 1*(x+1)^4 + c 2*(x-1)^4 +
        c 3*(x+2)^4 + c 4*(x-2)^4) = 0 := by
      convert v using 1
      ring
    exact (mul_eq_zero.mp scaled).resolve_left (ne_of_gt law.higgsLambda_pos)
  have p₀ := sample 0
  have p₁ := sample 1
  have n₁ := sample (-1)
  have p₂ := sample 2
  have n₂ := sample (-2)
  norm_num at p₀ p₁ n₁ p₂ n₂
  have allZero : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ c 4 = 0 := by
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [p₀,p₁,n₁,p₂,n₂]
  fin_cases i
  · exact allZero.1
  · exact allZero.2.1
  · exact allZero.2.2.1
  · exact allZero.2.2.2.1
  · exact allZero.2.2.2.2

end AASC.SMOriginalOccupiedPorts163

#check AASC.SMOriginalOccupiedPorts163.orderedBasisPresentations
#print axioms AASC.SMOriginalOccupiedPorts163.orderedBasisPresentations
#check AASC.SMOriginalOccupiedPorts163.ordered_presentations_source_keys
#print axioms AASC.SMOriginalOccupiedPorts163.ordered_presentations_source_keys
#check AASC.SMOriginalOccupiedPorts163.ordered_presentations_separated
#print axioms AASC.SMOriginalOccupiedPorts163.ordered_presentations_separated
#check AASC.SMOriginalOccupiedPorts163.ordered_boundary_at_each_continuation
#print axioms AASC.SMOriginalOccupiedPorts163.ordered_boundary_at_each_continuation
#check AASC.SMOriginalOccupiedPorts163.ordered_presentations_same_ports
#print axioms AASC.SMOriginalOccupiedPorts163.ordered_presentations_same_ports
#check AASC.SMOriginalOccupiedPorts163.doubletConnectionAt
#print axioms AASC.SMOriginalOccupiedPorts163.doubletConnectionAt
#check AASC.SMOriginalOccupiedPorts163.marked_doublet_connection_gauge
#print axioms AASC.SMOriginalOccupiedPorts163.marked_doublet_connection_gauge
#check AASC.SMOriginalOccupiedPorts163.marked_doublet_connection_components
#print axioms AASC.SMOriginalOccupiedPorts163.marked_doublet_connection_components
#check AASC.SMOriginalOccupiedPorts163.marked_doublet_connection_shell_answers
#print axioms AASC.SMOriginalOccupiedPorts163.marked_doublet_connection_shell_answers
#check AASC.SMOriginalOccupiedPorts163.marked_law_background_stabilizer
#print axioms AASC.SMOriginalOccupiedPorts163.marked_law_background_stabilizer
#check AASC.SMOriginalOccupiedPorts163.marked_residual_doublet_action
#print axioms AASC.SMOriginalOccupiedPorts163.marked_residual_doublet_action
#check AASC.SMOriginalOccupiedPorts163.marked_eh_higgs_current
#print axioms AASC.SMOriginalOccupiedPorts163.marked_eh_higgs_current
#check AASC.SMOriginalOccupiedPorts163.marked_flat_eh_higgs_current
#print axioms AASC.SMOriginalOccupiedPorts163.marked_flat_eh_higgs_current
#check AASC.SMOriginalOccupiedPorts163.doubletPoint
#print axioms AASC.SMOriginalOccupiedPorts163.doubletPoint
#check AASC.SMOriginalOccupiedPorts163.lineCrossTerm
#print axioms AASC.SMOriginalOccupiedPorts163.lineCrossTerm
#check AASC.SMOriginalOccupiedPorts163.original_doublet_line_norm
#print axioms AASC.SMOriginalOccupiedPorts163.original_doublet_line_norm
#check AASC.SMOriginalOccupiedPorts163.reachedDoubletCurve
#print axioms AASC.SMOriginalOccupiedPorts163.reachedDoubletCurve
#check AASC.SMOriginalOccupiedPorts163.reached_doublet_line_readback
#print axioms AASC.SMOriginalOccupiedPorts163.reached_doublet_line_readback
#check AASC.SMOriginalOccupiedPorts163.registered_one_doublet_example
#print axioms AASC.SMOriginalOccupiedPorts163.registered_one_doublet_example
#check AASC.SMOriginalOccupiedPorts163.reached_doublet_quartic
#print axioms AASC.SMOriginalOccupiedPorts163.reached_doublet_quartic
#check AASC.SMOriginalOccupiedPorts163.transverseProbe
#print axioms AASC.SMOriginalOccupiedPorts163.transverseProbe
#check AASC.SMOriginalOccupiedPorts163.transverse_probe_answer
#print axioms AASC.SMOriginalOccupiedPorts163.transverse_probe_answer
#check AASC.SMOriginalOccupiedPorts163.five_attained_doublet_curves_suffice
#print axioms AASC.SMOriginalOccupiedPorts163.five_attained_doublet_curves_suffice
#check AASC.SMOriginalOccupiedPorts163.reached_doublet_span
#print axioms AASC.SMOriginalOccupiedPorts163.reached_doublet_span
#check AASC.SMOriginalOccupiedPorts163.five_attained_doublet_curves_independent
#print axioms AASC.SMOriginalOccupiedPorts163.five_attained_doublet_curves_independent
