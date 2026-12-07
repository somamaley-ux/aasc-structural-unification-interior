import SSMOriginalFullField161Validation
import SSMOriginalNativeSourceBinding

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalVacuum162

open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
open AASC.SMOriginalNativeSourceBinding

section Structural
variable {I : Type} {D : I} {y : OriginalYD I D}
  {m : SourceModules y} {g : OriginalQualifications m} (q : RepresentationPoint m g)
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  (n : SourceA6Inputs q b vs v assemble)

/-- Original product coverage applies to a retained E/V realization before A6 response. -/
theorem retained_response_has_product_use (z : m.Response q.parent.val.A.val)
    (retained : m.retainedResponse q.parent.val.A.val z) :
    ∃ u : RepresentationUse q, u.response = z ∧
      responseChargeClass q u.response =
        AASC.SMChargeAttachment.chargeClass m.chargeSite (m.responseCharge q.parent.val.A.val z) := by
  obtain ⟨⟨role,applied⟩⟩ := q.originalProductCoverage z retained
  exact ⟨⟨z,retained,role,applied⟩,rfl,rfl⟩

/-- On the representation's own formation and raw charge, the complete original response
    fibre is equivalent as a Type to the two remaining primitive receipts. -/
def canonical_response_fibre (vp : VacuumPresentation v) (f : Formation y)
    (u : RepresentationUse q) :
    let r : SourceRepresentation q := ⟨f,u⟩
    let c := m.responseCharge q.parent.val.A.val u.response
    (sourceReduction q n).response vp.context.profile f r c ≃
      (n.Scope f u × n.nativeResponse vp.context.profile r c) := by
  intro r c
  refine ⟨fun w => ⟨w.2.1,w.2.2.2⟩,fun h => ⟨⟨rfl⟩,h.1,⟨rfl⟩,h.2⟩,?_,?_⟩
  · rintro ⟨⟨_⟩,scope,⟨_⟩,reply⟩
    rfl
  · rintro ⟨scope,reply⟩
    rfl

/-- Form the original A6 occurrence from operation-level support. The actual charge comes
    from the retained native response, before any quotient or residual comparison. -/
def source_vacuum_occurrence (vp : VacuumPresentation v) (f : Formation y)
    (u : RepresentationUse q) (scope : n.Scope f u)
    (reply : n.nativeResponse vp.context.profile ⟨f,u⟩
      (m.responseCharge q.parent.val.A.val u.response)) : Occurrence (sourceReduction q n) where
  vacuum := vp
  input := f
  representation := ⟨f,u⟩
  charge := m.responseCharge q.parent.val.A.val u.response
  witness := (canonical_response_fibre q n vp f u).symm ⟨scope,reply⟩

theorem canonical_occurrence_source_readback (vp : VacuumPresentation v) (f : Formation y)
    (u : RepresentationUse q) (scope : n.Scope f u)
    (reply : n.nativeResponse vp.context.profile ⟨f,u⟩
      (m.responseCharge q.parent.val.A.val u.response)) :
    let o := source_vacuum_occurrence q n vp f u scope reply
    o.input.1 = f.1 ∧ HEq o.input.2 f.2 ∧ o.vacuum = vp ∧
      o.representation.use.response = u.response ∧
      o.charge = m.responseCharge q.parent.val.A.val u.response ∧
      HEq o.witness.2.1 scope ∧ HEq o.witness.2.2.2 reply ∧
      (reducedDatum (sourceReduction q n) o).boundary = (assemble f.1 f.2).boundary ∧
      (reducedDatum (sourceReduction q n) o).standing = (assemble f.1 f.2).standing ∧
      (reducedDatum (sourceReduction q n) o).deformation =
        n.deformation vp.context.profile f ⟨f,u⟩
          (m.responseCharge q.parent.val.A.val u.response) o.witness :=
  ⟨rfl,HEq.rfl,rfl,rfl,rfl,HEq.rfl,HEq.rfl,rfl,rfl,rfl⟩

/-- An incompatible source charge class rules out this exact response. -/
theorem mismatched_charge_excludes_response (vp : VacuumPresentation v) (f : Formation y)
    (u : RepresentationUse q) (c : m.chargeSite.Raw)
    (mismatch : AASC.SMChargeAttachment.chargeClass m.chargeSite c ≠ responseChargeClass q u.response) :
    ¬ Nonempty ((sourceReduction q n).response vp.context.profile f ⟨f,u⟩ c) := by
  rintro ⟨receipt⟩
  exact mismatch receipt.2.2.1.down

/-- Apply original SR3 coverage to a retained native realization. On its actual
    covered role the source's own reference vacuum and charge determine the keys
    before the formation licence and primitive response are used. -/
theorem retained_response_reference_lift (f : Formation y) (z : m.Response q.parent.val.A.val)
    (retained : m.retainedResponse q.parent.val.A.val z) :
    ∃ u : RepresentationUse q, u.response = z ∧
      ∀ (scope : n.Scope f u)
        (reply : n.nativeResponse v.profile ⟨f,u⟩ (m.responseCharge q.parent.val.A.val z)),
        ∃ o : Occurrence (sourceReduction q n),
          o.vacuum = referenceVacuumPresentation v ∧ o.input = f ∧
          o.representation.use = u ∧ o.charge = m.responseCharge q.parent.val.A.val z ∧
          HEq o.witness.2.1 scope ∧ HEq o.witness.2.2.2 reply := by
  obtain ⟨⟨role,applied⟩⟩ := q.originalProductCoverage z retained
  let u : RepresentationUse q := ⟨z,retained,role,applied⟩
  refine ⟨u,rfl,?_⟩
  intro scope reply
  exact ⟨source_vacuum_occurrence q n (referenceVacuumPresentation v) f u scope reply,
    rfl,rfl,rfl,rfl,HEq.rfl,HEq.rfl⟩

end Structural
end AASC.SMOriginalVacuum162

namespace AASC.SMOriginalVacuum162

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.PhysicalOperative AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.PhysicalConnection AASCKleinGordon.StructuralSM.SourceOrderMetric
open SSMOriginalSourceOneModeRepair SSMOriginalSourceRawPreparation
open SSMOriginalSourceRawAdmission SSMOriginalSourceRawProfile SSMOriginalReceivingRawResponseGrammar
open AASC.SMOriginalFullField161 AASC.SMOriginalBoundaryOccupation158
open scoped SchwartzMap
attribute [local instance] Classical.propDecidable

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]
  (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
  (J : Opens CoordinatePoint) (H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint))

local notation "reached" => fullFinal a s I z F μ J H
local notation "occupiedMode" => SSMOriginalSourceConcretePreparedWitness.mode

/-- Display the original field endpoint of a successful native call by its retained program. -/
def appendedNative (x : RawFormedFieldSource a s ⊤ 1 I) (w : List SSMOriginalSourceRawPreparation.Operation) :
    RawFormedFieldSource a s ⊤ 1 I :=
  {x with base := {x.base with native := SSMOriginalSourceRawPreparation.append x.base.native w}}

/-- The reached history is the entire original one-mode perturbation, including
    the preparation that was acted on. Its native endpoint is the nonzero vacuum. -/
theorem same_cut_vacuum_history :
    let h := (reached).base.native
    h = perturbedHistory a occupiedMode ∧ endpoint a h = vacuumCore ∧
    endpoint a h ≠ 0 ∧ NativeUseGate a h ∧
    ∀ mode : 𝓢(Momentum,ℂ), annihilationCore a mode (endpoint a h) = 0 := by
  intro h
  have hv : endpoint a h = vacuumCore :=
    perturbation_actual_endpoint a occupiedMode SSMOriginalSourceConcretePreparedWitness.mode_nonzero
  refine ⟨rfl,hv,?_,actual_perturbed_native_gate a occupiedMode
    SSMOriginalSourceConcretePreparedWitness.mode_nonzero,?_⟩
  · rw [hv]
    exact vacuum_nonzero occupiedMode SSMOriginalSourceConcretePreparedWitness.mode_nonzero
  · intro mode
    rw [hv]
    exact annihilationCore_vacuum_zero a mode

/-- The original two-step creation/normalization is licensed from this vacuum.
    A second annihilation at this same history is rejected. -/
theorem same_cut_correction_and_rejection :
    let X := reached
    let w := correction a occupiedMode
    let Y := appendedNative a s I X w
    NativeGuard a X.base.native w ∧
    rawFieldExecute a s ⊤ 1 I (.legacy (.native w)) X = some Y ∧
    endpoint a Y.base.native = X.base.native.original ∧
    NativeUseGate a Y.base.native ∧
    ¬ NativeGuard a X.base.native (perturbation occupiedMode) ∧
    rawFieldExecute a s ⊤ 1 I (.legacy (.native (perturbation occupiedMode))) X = none ∧
    Y.base.old = X.base.old ∧ Y.neutralCargo = X.neutralCargo ∧
    HEq Y.potential X.potential ∧ Y.point = X.point := by
  intro X w Y
  have hm := SSMOriginalSourceConcretePreparedWitness.mode_nonzero
  have gate : NativeUseGate a X.base.native := actual_perturbed_native_gate a occupiedMode hm
  have allow : NativeGuard a X.base.native w := actual_correction_native_guard a occupiedMode hm
  have deny : ¬ NativeGuard a X.base.native (perturbation occupiedMode) :=
    actual_future_annihilation_guard_fails a occupiedMode hm
  refine ⟨allow,?_,corrected_actual_endpoint a occupiedMode hm,
    actual_restored_native_gate a occupiedMode hm,deny,?_,rfl,rfl,HEq.rfl,rfl⟩
  · change (if NativeUseGate a X.base.native ∧ NativeGuard a X.base.native w then
      some {X.base with native := SSMOriginalSourceRawPreparation.append X.base.native w} else none).map
      (fun b => {X with base := b}) = _
    simp only [if_pos (And.intro gate allow),Option.map_some,Y,appendedNative]
  · have outside : ¬ (NativeUseGate a X.base.native ∧ NativeGuard a X.base.native (perturbation occupiedMode)) :=
      fun ready => deny ready.2
    simp only [rawFieldExecute, baseStep, if_neg outside, Option.map_none]

/-- Actual scaling guard on the reached vacuum, with the scale action read back on the full core state. -/
theorem same_cut_scale_domain (c : ℂ) :
    let h := (reached).base.native
    endpoint a (SSMOriginalSourceRawPreparation.append h [.scale c]) = c • vacuumCore ∧
    (NativeGuard a h [.scale c] ↔ c ≠ 0) := by
  intro h
  have vac := same_cut_vacuum_history a s I z F μ J H
  have scaled : endpoint a (SSMOriginalSourceRawPreparation.append h [.scale c]) = c • vacuumCore := by
    change SSMOriginalSourceRawPreparation.run a (h.program ++ [.scale c]) h.original = _
    rw [SSMOriginalSourceRawPreparation.run_append]
    change c • endpoint a h = _
    rw [vac.2.1]
  refine ⟨scaled,?_⟩
  rw [native_guard_actual_endpoint a h vac.2.2.2.1 [.scale c],scaled]
  constructor
  · intro nz zero
    apply nz
    rw [zero,zero_smul]
  · intro nz
    exact smul_ne_zero nz (vacuum_nonzero occupiedMode SSMOriginalSourceConcretePreparedWitness.mode_nonzero)

/-- The complete result of the original chargeNative constructor is determined by
    its own coefficient at this point and potential. The original evaluator keeps
    the input for the field reading and for the native partial operation tied together. -/
theorem same_cut_field_native_operation (form : PhysicalFieldResponse →ₗ[ℂ] ℂ) :
    let X := reached
    let c := form (physicalResponse (formedConnectionJet X.point X.potential))
    let Y := appendedNative a s I X [.scale c]
    rawFieldExecute a s ⊤ 1 I (.chargeNative form) X = (if c = 0 then none else some Y) ∧
    (c ≠ 0 → NativeUseGate a Y.base.native ∧ endpoint a Y.base.native = c • vacuumCore ∧
      Y.base.old = X.base.old ∧ Y.neutralCargo = X.neutralCargo ∧
      Y.point = X.point ∧ HEq Y.originalPoint X.originalPoint ∧ HEq Y.potential X.potential) := by
  intro X c Y
  have gates := same_cut_scale_domain a s I z F μ J H c
  have gate : NativeUseGate a X.base.native := (same_cut_vacuum_history a s I z F μ J H).2.2.2.1
  constructor
  · by_cases zero : c = 0
    · have outside : ¬ (NativeUseGate a X.base.native ∧ NativeGuard a X.base.native [.scale c]) :=
        fun both => gates.2.mp both.2 zero
      change (if NativeUseGate a X.base.native ∧ NativeGuard a X.base.native [.scale c] then
        some {X.base with native := SSMOriginalSourceRawPreparation.append X.base.native [.scale c]} else none).map
        (fun b => {X with base := b}) = _
      rw [if_neg outside,Option.map_none,if_pos zero]
    · have allowed : NativeUseGate a X.base.native ∧ NativeGuard a X.base.native [.scale c] :=
        ⟨gate,gates.2.mpr zero⟩
      change (if NativeUseGate a X.base.native ∧ NativeGuard a X.base.native [.scale c] then
        some {X.base with native := SSMOriginalSourceRawPreparation.append X.base.native [.scale c]} else none).map
        (fun b => {X with base := b}) = _
      simp only [if_pos allowed,Option.map_some,if_neg zero,Y,appendedNative]
  · intro nz
    exact ⟨(native_gate_append_square a X.base.native [.scale c]).mpr ⟨gate,gates.2.mpr nz⟩,
      gates.1,rfl,rfl,rfl,HEq.rfl,HEq.rfl⟩

/-- The original occupied colour-entry probe and the zero functional give distinct
    complete replies on this very same full-field source. The successful native
    history has recorded its unit scaling, although its core endpoint stays the vacuum. -/
theorem same_cut_field_native_positive_negative :
    let X := reached
    let Y := appendedNative a s I X [.scale 1]
    fieldEntryProbe (physicalResponse (formedConnectionJet X.point X.potential)) = 1 ∧
    rawFieldExecute a s ⊤ 1 I (.chargeNative fieldEntryProbe) X = some Y ∧
    endpoint a Y.base.native = vacuumCore ∧ Y.base.native.program = X.base.native.program ++ [.scale 1] ∧
    rawFieldExecute a s ⊤ 1 I (.chargeNative (0 : PhysicalFieldResponse →ₗ[ℂ] ℂ)) X = none := by
  intro X Y
  have visible : fieldEntryProbe (physicalResponse (formedConnectionJet X.point X.potential)) = 1 :=
    actual_occupied_field_entry X.point
  have positive := (same_cut_field_native_operation a s I z F μ J H fieldEntryProbe).1
  have negative := (same_cut_field_native_operation a s I z F μ J H (0 : PhysicalFieldResponse →ₗ[ℂ] ℂ)).1
  refine ⟨visible,?_,?_,rfl,?_⟩
  · let coefficient := fieldEntryProbe (physicalResponse (formedConnectionJet X.point X.potential))
    have coefficientIsOne : coefficient = 1 := visible
    have issue : rawFieldExecute a s ⊤ 1 I (.chargeNative fieldEntryProbe) X =
        (if coefficient = 0 then none else some (appendedNative a s I X [.scale coefficient])) := positive
    rw [coefficientIsOne, if_neg (one_ne_zero : (1 : ℂ) ≠ 0)] at issue
    exact issue
  · simpa only [one_smul] using (same_cut_scale_domain a s I z F μ J H (1 : ℂ)).1
  · simpa only [LinearMap.zero_apply,if_pos rfl] using negative

end AASC.SMOriginalVacuum162

namespace AASC.SMOriginalVacuum162

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.PhysicalConnection AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.SourceOrderOriginal AASCKleinGordon.StructuralSM.NativeOrderDeformation
open AASCKleinGordon.OperationalSR AASC.KernelReference
open SSMOriginalSourceRawPreparation SSMOriginalReceivingRawResponseGrammar
open AASC.SMOriginalSpatial145 AASC.SMOriginalBoundaryOccupation158
open AASC.SMOriginalJointLedger159 AASC.SMOriginalLiveOrder160 AASC.SMOriginalFullField161

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]
  (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})

/-- Trace the two different prefixes through their four actual operations. The failed
    payload is the zero field functional applied at the reached point and potential. -/
theorem mixed_vacuum_program_returns (J : Opens CoordinatePoint)
    (H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint)) :
    let X := cutSource J (instrumentSource a s I z F μ)
    let Y := fullFinal a s I z F μ J H
    let Z := appendedNative a s I Y [.scale 1]
    let O : RawFieldOperation ⊤ 1 := .legacy (.native
      (annihilationWord SSMOriginalSourceConcretePreparedWitness.mode 1))
    let D : RawFieldOperation ⊤ 1 := .legacy (.varyMetric
      (metricJump a s ⊤ 1 I (liveRaw a s I z F μ J) H))
    let deniedOp : RawFieldOperation ⊤ 1 := .chargeNative (0 : PhysicalFieldResponse →ₗ[ℂ] ℂ)
    rawFieldExecute a s ⊤ 1 I deniedOp Y = none ∧
    rawFieldFailure a s ⊤ 1 I [O,D,deniedOp] X = some 2 ∧
    rawFieldFailure a s ⊤ 1 I [D,O,deniedOp] X = some 2 ∧
    rawFieldRun a s ⊤ 1 I [O,D,.chargeNative fieldEntryProbe] X = some Z ∧
    rawFieldRun a s ⊤ 1 I [D,O,.chargeNative fieldEntryProbe] X = some Z := by
  intro X Y Z O D deniedOp
  have edges := original_full_dispatch_edges a s I z F μ J H
  have replies := same_cut_field_native_positive_negative a s I z F μ J H
  have denied : rawFieldExecute a s ⊤ 1 I deniedOp Y = none := replies.2.2.2.2
  have admitted : rawFieldExecute a s ⊤ 1 I (.chargeNative fieldEntryProbe) Y = some Z := replies.2.1
  have atThree (first second : RawFieldOperation ⊤ 1)
      (U : RawFormedFieldSource a s ⊤ 1 I)
      (firstStep : rawFieldExecute a s ⊤ 1 I first X = some U)
      (secondStep : rawFieldExecute a s ⊤ 1 I second U = some Y) :
      rawFieldFailure a s ⊤ 1 I [first,second,deniedOp] X = some 2 ∧
      rawFieldRun a s ⊤ 1 I [first,second,.chargeNative fieldEntryProbe] X = some Z := by
    constructor
    · simp only [rawFieldFailure,firstStep,secondStep,denied,Option.map_some]
    · simp only [rawFieldRun,firstStep,secondStep,admitted,Option.bind_some]
  have left := atThree O D _ edges.1 edges.2.1
  have right := atThree D O _ edges.2.2.1 edges.2.2.2
  exact ⟨denied,left.1,right.1,left.2,right.2⟩

/-- At the registered proper cut the accepted field call retains the original
    network and each original instrument warrant, including the actual measuring query. -/
theorem instruments_after_vacuum_field_call (law : LocalLaw.LocalLawParameters) :
    let marked := instrumentSource a s I z F μ
    ∃ (J : Opens CoordinatePoint) (q : CoordinatePoint), marked.point ∈ J ∧
      q 0 = marked.point 0 ∧ srEventCoordinates.symm q ∈ marked.base.old.data.region ∧
      srEventCoordinates.symm q ∉ (cutSource J marked).base.old.data.region ∧
      ∀ H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint),
        let Y := fullFinal a s I z F μ J H
        let Z := appendedNative a s I Y [.scale 1]
        let Q : MeasuringQuery := ⟨Z.base.old.data.frame,Z.base.old.data.origin,2⟩
        rawFieldExecute a s ⊤ 1 I (.chargeNative fieldEntryProbe) Y = some Z ∧
        Z.base.old = Y.base.old ∧ Z.base.old.data.metric = H ∧
        Z.base.old.data.schedule = [protocolRequest] ∧
        ∀ op : NetworkOperation 1,
          op = .certifyRadar 0 2 ∨ op = .certifyRuler 0 1 2 ∨ op = .certifyMeasuring Q 0 1 →
          (networkTask a s ⊤ 1).contOriginalWarrant Z.base.old op Z.base.old ∧
          rawFieldExecute a s ⊤ 1 I (.legacy (.old op)) Z = some Z := by
  intro marked
  obtain ⟨J,q,inside,time,prior,cut,operations⟩ :=
    instruments_at_reached_full_field a s I z F μ law
  refine ⟨J,q,inside,time,prior,cut,?_⟩
  intro H Y Z Q
  have actual := same_cut_field_native_positive_negative a s I z F μ J H
  refine ⟨actual.2.1,rfl,rfl,rfl,?_⟩
  intro op allowed
  have licence : (networkTask a s ⊤ 1).contOriginalWarrant Z.base.old op Z.base.old :=
    ((operations H).2.2 op allowed).1
  exact ⟨licence,full_network_self_loop a s I Z op licence.1⟩

end AASC.SMOriginalVacuum162

namespace AASC.SMOriginalVacuum162

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.SourceOrderMetric AASCKleinGordon.StructuralSM.SourceOrderOriginal
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction
open SSMOriginalReceivingNeutralHistories SSMOriginalReceivingNeutralMetricTask
open AASC.SMOriginalJointLedger159 AASC.SMOriginalLiveOrder160 AASC.SMOriginalFullField161

/-- The registered potential coordinate, through both original context readers. -/
abbrev registeredPotentialQuestion (I : Type) [Fintype I] [DecidableEq I]
    (φ : LocalLaw.Higgs.Doublet) : WholeQuestion ⊤ 1 I :=
  .original (.base (.original (.potential φ)))

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]
  (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
  (J : Opens CoordinatePoint) (H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint))

local notation "initialNeutral" => liveNeutral a s I z F μ J
local notation "reachedNeutral" => AASC.SMOriginalNetworkInterface147.currentNeutral a s ⊤ 1 I
  (fullFinal a s I z F μ J H)
local notation "initialRaw" => liveRaw a s I z F μ J
local notation "sourceMode" => SSMOriginalSourceConcretePreparedWitness.mode
local notation "orderOne" => orderFirst a s ⊤ 1 I initialRaw H sourceMode 1
local notation "metricOne" => metricFirst a s ⊤ 1 I initialRaw H sourceMode 1

/-- Each admitted order of operations reads the same Higgs family parameters and
    potential as the current neutral projection of the reached full field source.
    Both history licences read the independently admitted EH operand. -/
theorem full_endpoint_potential_answers (law : LocalLaw.LocalLawParameters)
    (w : List (SourceOperation ⊤ 1)) (branch : w = orderOne ∨ w = metricOne) :
    let h : NeutralHistory a s ⊤ 1 I := ⟨initialNeutral,w⟩
    let f : NeutralHistory a s ⊤ 1 I := ⟨reachedNeutral,[]⟩
    constructedLicensing (SSMOriginalReceivingNeutralMetricTask.task a s ⊤ 1 I law) h
      (some (originalEHActMetric H.val)) ∧
    constructedLicensing (SSMOriginalReceivingNeutralMetricTask.task a s ⊤ 1 I law) f
      (some (originalEHActMetric H.val)) ∧
    actualAnswers a s ⊤ 1 I law h (.original .parameters) =
      some (fixedFamilyParameters a s ⊤ 1 I law reachedNeutral) ∧
    ∀ φ : LocalLaw.Higgs.Doublet,
      actualAnswers a s ⊤ 1 I law h (registeredPotentialQuestion I φ) =
        some (LocalLaw.Higgs.potential law.higgsLambda law.higgsV φ) ∧
      actualAnswers a s ⊤ 1 I law f (registeredPotentialQuestion I φ) =
        some (LocalLaw.Higgs.potential law.higgsLambda law.higgsV φ) := by
  intro h f
  have ordered := both_histories_metric_license a s I z F μ J H law w branch
  have standing : neutralSourceGate a s ⊤ 1 I reachedNeutral :=
    ordered_neutral_gate a s I z F μ J H
  have reached := admitted_endpoint_history_license a s I law reachedNeutral reachedNeutral [] standing rfl
  exact ⟨ordered.1,reached.1,ordered.2 (.original .parameters),
    fun φ => ⟨ordered.2 (registeredPotentialQuestion I φ),reached.2 (registeredPotentialQuestion I φ)⟩⟩

/-- The raw potential reader on all radial probes has the original quartic
    profile, on both the history and its reached physical endpoint. -/
theorem full_endpoint_radial_profile (law : LocalLaw.LocalLawParameters)
    (w : List (SourceOperation ⊤ 1)) (branch : w = orderOne ∨ w = metricOne) (τ u : ℝ) :
    let h : NeutralHistory a s ⊤ 1 I := ⟨initialNeutral,w⟩
    let f : NeutralHistory a s ⊤ 1 I := ⟨reachedNeutral,[]⟩
    let q := registeredPotentialQuestion I (LocalLaw.Higgs.radial law.higgsV τ u)
    let value := τ^2*(law.higgsLambda*law.higgsV^2*u^2) +
      τ^3*(law.higgsLambda*law.higgsV*u^3) + τ^4*(law.higgsLambda*u^4/4)
    actualAnswers a s ⊤ 1 I law h q = some value ∧
      actualAnswers a s ⊤ 1 I law f q = some value := by
  intro h f q value
  have packet := full_endpoint_potential_answers a s I z F μ J H law w branch
  simpa only [LocalLaw.Higgs.radial_potential_exact] using
    (packet.2.2.2 (LocalLaw.Higgs.radial law.higgsV τ u))

/-- At the actual endpoint the declared background and the zero doublet
    return different energies. The zero answer characterizes the entire
    vacuum norm shell of the registered potential. -/
theorem full_endpoint_radial_contrast (law : LocalLaw.LocalLawParameters) :
    let f : NeutralHistory a s ⊤ 1 I := ⟨reachedNeutral,[]⟩
    actualAnswers a s ⊤ 1 I law f
      (registeredPotentialQuestion I (LocalLaw.Higgs.background law.higgsV)) = some (0 : ℝ) ∧
    actualAnswers a s ⊤ 1 I law f (registeredPotentialQuestion I 0) =
      some (law.higgsLambda * law.higgsV^4 / 4) ∧
    0 < law.higgsLambda * law.higgsV^4 / 4 ∧
    ∀ φ : LocalLaw.Higgs.Doublet,
      actualAnswers a s ⊤ 1 I law f (registeredPotentialQuestion I φ) = some (0 : ℝ) ↔
        LocalLaw.Higgs.normSquared φ = law.higgsV^2 / 2 := by
  intro f
  have read := (full_endpoint_potential_answers a s I z F μ J H law orderOne (Or.inl rfl)).2.2.2
  have zeroInput : LocalLaw.Higgs.potential law.higgsLambda law.higgsV 0 =
      law.higgsLambda * law.higgsV^4 / 4 := by
    change law.higgsLambda * (Complex.normSq (0 : ℂ) + Complex.normSq (0 : ℂ) -
      law.higgsV^2 / 2)^2 = _
    simp only [Complex.normSq_zero]
    ring
  have strict : 0 < law.higgsLambda * law.higgsV^4 / 4 :=
    div_pos (mul_pos law.higgsLambda_pos (pow_pos law.higgsV_pos 4)) (by norm_num)
  refine ⟨(read _).2.trans (congrArg some (LocalLaw.Higgs.background_minimum _ _)),
    (read _).2.trans (congrArg some zeroInput),strict,?_⟩
  intro φ
  rw [(read φ).2,Option.some.injEq]
  exact LocalLaw.Higgs.potential_zero_iff _ _ law.higgsLambda_pos φ

end AASC.SMOriginalVacuum162

namespace AASC.SMOriginalVacuum162

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.SourceOrderMetric AASCKleinGordon.StructuralSM.SourceOrderOriginal
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction
open SSMOriginalReceivingNeutralHistories SSMOriginalReceivingNeutralMetricTask
open AASC.SMOriginalJointLedger159 AASC.SMOriginalLiveOrder160 AASC.SMOriginalFullField161

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]
  (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
  (J : Opens CoordinatePoint) (H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint))
  (law : LocalLaw.LocalLawParameters)

local notation "sourceEnd" => AASC.SMOriginalNetworkInterface147.currentNeutral a s ⊤ 1 I
  (fullFinal a s I z F μ J H)
local notation "sourceStart" => liveNeutral a s I z F μ J
local notation "rawStart" => liveRaw a s I z F μ J
local notation "markMode" => SSMOriginalSourceConcretePreparedWitness.mode

/-- Read each radial input directly from the registered real coordinate of the
    current neutral source retained in the reached full endpoint. -/
def reachedRadialCurve (u τ : ℝ) : ℝ :=
  neutralCompleteObserve a s ⊤ 1 I law sourceEnd
    (registeredPotentialQuestion I (LocalLaw.Higgs.radial law.higgsV τ u))

local notation "curveAt" => reachedRadialCurve a s I z F μ J H law

/-- The whole optional answer of each original licensed history, including
    the history starting at its actual endpoint, returns this curve value. -/
theorem reached_radial_curve_readback (w : List (SourceOperation ⊤ 1))
    (branch : w = orderFirst a s ⊤ 1 I rawStart H markMode 1 ∨
      w = metricFirst a s ⊤ 1 I rawStart H markMode 1) (u τ : ℝ) :
    let h : NeutralHistory a s ⊤ 1 I := ⟨sourceStart,w⟩
    let f : NeutralHistory a s ⊤ 1 I := ⟨sourceEnd,[]⟩
    let q := registeredPotentialQuestion I (LocalLaw.Higgs.radial law.higgsV τ u)
    constructedLicensing (SSMOriginalReceivingNeutralMetricTask.task a s ⊤ 1 I law) h
      (some (originalEHActMetric H.val)) ∧
    actualAnswers a s ⊤ 1 I law h q = some (curveAt u τ) ∧
    actualAnswers a s ⊤ 1 I law f q = some (curveAt u τ) := by
  intro h f q
  have reads := full_endpoint_potential_answers a s I z F μ J H law w branch
  exact ⟨reads.1,reads.2.2.2 (LocalLaw.Higgs.radial law.higgsV τ u)⟩

theorem reached_radial_curve_polynomial (u τ : ℝ) :
    curveAt u τ = τ^2*(law.higgsLambda*law.higgsV^2*u^2) +
      τ^3*(law.higgsLambda*law.higgsV*u^3) + τ^4*(law.higgsLambda*u^4/4) :=
  LocalLaw.Higgs.radial_potential_exact law.higgsLambda law.higgsV τ u

theorem reached_radial_curve_interpolation (u : ℝ) :
    curveAt u = ((2*u^2 + u^3 - u^4)/2) • curveAt 1 +
      ((2*u^2 - 3*u^3 + u^4)/6) • curveAt (-1) + ((u^4 - u^2)/12) • curveAt 2 := by
  funext τ
  change curveAt u τ = ((2*u^2 + u^3 - u^4)/2) * curveAt 1 τ +
    ((2*u^2 - 3*u^3 + u^4)/6) * curveAt (-1) τ + ((u^4 - u^2)/12) * curveAt 2 τ
  simp only [reached_radial_curve_polynomial]
  ring

theorem reached_radial_curve_span :
    Submodule.span ℝ (Set.range curveAt) =
      Submodule.span ℝ ({curveAt 1,curveAt (-1),curveAt 2} : Set (ℝ → ℝ)) := by
  let generators : Set (ℝ → ℝ) := {curveAt 1,curveAt (-1),curveAt 2}
  let space := Submodule.span ℝ generators
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    have h₁ : curveAt 1 ∈ space := Submodule.subset_span (by simp [generators])
    have h₂ : curveAt (-1) ∈ space := Submodule.subset_span (by simp [generators])
    have h₃ : curveAt 2 ∈ space := Submodule.subset_span (by simp [generators])
    rw [reached_radial_curve_interpolation a s I z F μ J H law u]
    exact space.add_mem (space.add_mem (space.smul_mem _ h₁) (space.smul_mem _ h₂))
      (space.smul_mem _ h₃)
  · apply Submodule.span_mono
    intro g mem
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    rcases mem with h | h | h
    · exact ⟨1,h.symm⟩
    · exact ⟨-1,h.symm⟩
    · exact ⟨2,h.symm⟩

/-- The law's positive quartic coupling and nonzero vacuum scale make the
    three attained response curves independent. Evaluation at amplitudes
    v, -v and 2v gives three equations on the coefficients. -/
theorem reached_radial_curve_independence :
    LinearIndependent ℝ ![curveAt 1,curveAt (-1),curveAt 2] := by
  apply Fintype.linearIndependent_iff.mpr
  intro c relation i
  rw [Fin.sum_univ_three] at relation
  change c 0 • curveAt 1 + c 1 • curveAt (-1) + c 2 • curveAt 2 = 0 at relation
  have scale : law.higgsLambda * law.higgsV^4 ≠ 0 :=
    ne_of_gt (mul_pos law.higgsLambda_pos (pow_pos law.higgsV_pos 4))
  have sampled (r : ℝ) :
      c 0 * (r^2 + r^3 + r^4/4) + c 1 * (r^2 - r^3 + r^4/4) +
        c 2 * (4*r^2 + 8*r^3 + 4*r^4) = 0 := by
    have value := congrFun relation (r*law.higgsV)
    change c 0 * curveAt 1 (r*law.higgsV) + c 1 * curveAt (-1) (r*law.higgsV) +
      c 2 * curveAt 2 (r*law.higgsV) = 0 at value
    simp only [reached_radial_curve_polynomial] at value
    have scaled : (law.higgsLambda * law.higgsV^4) *
        (c 0 * (r^2 + r^3 + r^4/4) + c 1 * (r^2 - r^3 + r^4/4) +
          c 2 * (4*r^2 + 8*r^3 + 4*r^4)) = 0 := by
      convert value using 1
      ring
    exact (mul_eq_zero.mp scaled).resolve_left scale
  have pos := sampled 1
  have neg := sampled (-1)
  have twice := sampled 2
  norm_num at pos neg twice
  have zero : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 :=
    ⟨by linarith only [pos,neg,twice],by linarith only [pos,neg,twice],
      by linarith only [pos,neg,twice]⟩
  fin_cases i
  · exact zero.1
  · exact zero.2.1
  · exact zero.2.2

end AASC.SMOriginalVacuum162

#check AASC.SMOriginalVacuum162.retained_response_has_product_use
#print axioms AASC.SMOriginalVacuum162.retained_response_has_product_use
#check AASC.SMOriginalVacuum162.canonical_response_fibre
#print axioms AASC.SMOriginalVacuum162.canonical_response_fibre
#check AASC.SMOriginalVacuum162.source_vacuum_occurrence
#print axioms AASC.SMOriginalVacuum162.source_vacuum_occurrence
#check AASC.SMOriginalVacuum162.canonical_occurrence_source_readback
#print axioms AASC.SMOriginalVacuum162.canonical_occurrence_source_readback
#check AASC.SMOriginalVacuum162.mismatched_charge_excludes_response
#print axioms AASC.SMOriginalVacuum162.mismatched_charge_excludes_response
#check AASC.SMOriginalVacuum162.retained_response_reference_lift
#print axioms AASC.SMOriginalVacuum162.retained_response_reference_lift
#check AASC.SMOriginalVacuum162.appendedNative
#print axioms AASC.SMOriginalVacuum162.appendedNative
#check AASC.SMOriginalVacuum162.same_cut_vacuum_history
#print axioms AASC.SMOriginalVacuum162.same_cut_vacuum_history
#check AASC.SMOriginalVacuum162.same_cut_correction_and_rejection
#print axioms AASC.SMOriginalVacuum162.same_cut_correction_and_rejection
#check AASC.SMOriginalVacuum162.same_cut_scale_domain
#print axioms AASC.SMOriginalVacuum162.same_cut_scale_domain
#check AASC.SMOriginalVacuum162.same_cut_field_native_operation
#print axioms AASC.SMOriginalVacuum162.same_cut_field_native_operation
#check AASC.SMOriginalVacuum162.same_cut_field_native_positive_negative
#print axioms AASC.SMOriginalVacuum162.same_cut_field_native_positive_negative
#check AASC.SMOriginalVacuum162.mixed_vacuum_program_returns
#print axioms AASC.SMOriginalVacuum162.mixed_vacuum_program_returns
#check AASC.SMOriginalVacuum162.instruments_after_vacuum_field_call
#print axioms AASC.SMOriginalVacuum162.instruments_after_vacuum_field_call
#check AASC.SMOriginalVacuum162.registeredPotentialQuestion
#print axioms AASC.SMOriginalVacuum162.registeredPotentialQuestion
#check AASC.SMOriginalVacuum162.full_endpoint_potential_answers
#print axioms AASC.SMOriginalVacuum162.full_endpoint_potential_answers
#check AASC.SMOriginalVacuum162.full_endpoint_radial_profile
#print axioms AASC.SMOriginalVacuum162.full_endpoint_radial_profile
#check AASC.SMOriginalVacuum162.full_endpoint_radial_contrast
#print axioms AASC.SMOriginalVacuum162.full_endpoint_radial_contrast
#check AASC.SMOriginalVacuum162.reachedRadialCurve
#print axioms AASC.SMOriginalVacuum162.reachedRadialCurve
#check AASC.SMOriginalVacuum162.reached_radial_curve_readback
#print axioms AASC.SMOriginalVacuum162.reached_radial_curve_readback
#check AASC.SMOriginalVacuum162.reached_radial_curve_polynomial
#print axioms AASC.SMOriginalVacuum162.reached_radial_curve_polynomial
#check AASC.SMOriginalVacuum162.reached_radial_curve_interpolation
#print axioms AASC.SMOriginalVacuum162.reached_radial_curve_interpolation
#check AASC.SMOriginalVacuum162.reached_radial_curve_span
#print axioms AASC.SMOriginalVacuum162.reached_radial_curve_span
#check AASC.SMOriginalVacuum162.reached_radial_curve_independence
#print axioms AASC.SMOriginalVacuum162.reached_radial_curve_independence
