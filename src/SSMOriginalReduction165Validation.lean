import SSMOriginalSourceLift164Validation
import SSMOriginalCurrentLawCanonical
import SSMCustodialFamilyKineticReceiving
import SSMSourceQualifiedUniformResidual
import SSMOriginalReceivingNeutralBasisHistories
import SSMCustodialFamilyPhysicalMINV2
import SSMFermionJetGaugeCharges

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalReductionEdge165

open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMOriginalEdgeRestriction164

variable {I : Type} {D : I} {y : OriginalYD I D}

/-- Pull back the edge family along its actual index map. Vertices, their
    ledgers and presentations, the original loop family and load stay fixed. -/
def edgePullback (f : Formation y) (s : Σ n : Nat, Fin n → Fin f.1.edgeCount) : Formation y :=
  let t : OriginalFiniteTest y := {
    localCount := f.1.localCount
    region := f.1.region
    localLedger := f.1.localLedger
    edgeCount := s.1
    start := fun i => f.1.start (s.2 i)
    finish := fun i => f.1.finish (s.2 i)
    interface := fun i => f.1.interface (s.2 i)
    continuation := fun i => f.1.continuation (s.2 i)
    supported := fun i => f.1.supported (s.2 i)
    transition := fun i => f.1.transition (s.2 i)
    comparison := fun i => f.1.comparison (s.2 i)
    comparisonSupported := fun i => f.1.comparisonSupported (s.2 i)
    loopCount := f.1.loopCount
    loopRegion := f.1.loopRegion
    residue := f.1.residue }
  let a : OriginalAssembly t := {
    presentation := f.2.presentation
    fixedBoundary := f.2.fixedBoundary
    inputMatches := f.2.inputMatches
    transition := fun i => f.2.transition (s.2 i)
    continuationMatches := fun i => f.2.continuationMatches (s.2 i)
    interfaceMatches := fun i => f.2.interfaceMatches (s.2 i)
    transitionMatches := fun i => f.2.transitionMatches (s.2 i)
    comparison := fun i => f.2.comparison (s.2 i)
    comparisonMatches := fun i => f.2.comparisonMatches (s.2 i)
    comparisonSupported := fun i => f.2.comparisonSupported (s.2 i)
    load := f.2.load }
  ⟨t,a⟩

theorem edgePullback_identity (f : Formation y) : edgePullback f ⟨f.1.edgeCount,id⟩ = f := rfl

theorem edgePullback_single (f : Formation y) (h : Fin f.1.edgeCount) :
    edgePullback f ⟨1,fun _ => h⟩ = edgeFormation f h := rfl

private theorem singleton_selector (n : Nat) (h : Fin n) (hs : n = 1) :
    (⟨1,fun _ => h⟩ : Σ m : Nat, Fin m → Fin n) = ⟨n,id⟩ := by
  subst n
  have same : (fun _ : Fin 1 => h) = (id : Fin 1 → Fin 1) :=
    funext (fun _ => Subsingleton.elim _ _)
  exact congrArg (fun g : Fin 1 → Fin 1 => (⟨1,g⟩ : Σ m : Nat, Fin m → Fin 1)) same

theorem edgeFormation_eq_iff_single (f : Formation y) (h : Fin f.1.edgeCount) :
    edgeFormation f h = f ↔ f.1.edgeCount = 1 := by
  constructor
  · intro he
    exact (congrArg (fun g : Formation y => g.1.edgeCount) he).symm
  · intro hs
    exact (edgePullback_single f h).symm.trans
      ((congrArg (edgePullback f) (singleton_selector f.1.edgeCount h hs)).trans
        (edgePullback_identity f))

/-- The response comes from the parent's original Type-valued graph at its
    actual vacuum and raw representation and charge. Only the formation
    index is transported, along the proved selector identity. -/
def singletonResponse (d : OriginalPreparation y) (h : Fin d.formation.1.edgeCount)
    (hs : d.formation.1.edgeCount = 1) :
    d.reduction.response d.actual.vacuum.context.profile (edgeFormation d.formation h)
      d.actual.representation d.actual.charge :=
  Eq.mpr (congrArg
    (fun g : Formation y =>
      d.reduction.response d.actual.vacuum.context.profile g d.actual.representation d.actual.charge)
    ((edgeFormation_eq_iff_single d.formation h).mpr hs)) d.actual.witness

def singletonReduction (d : OriginalPreparation y) (h : Fin d.formation.1.edgeCount)
    (hs : d.formation.1.edgeCount = 1) : ReductionAt d.reduction (edgeFormation d.formation h) :=
  ⟨d.actual.vacuum,d.actual.representation,d.actual.charge,singletonResponse d h hs⟩

private theorem occurrence_of_formation_eq (d : OriginalPreparation y)
    (g : Formation y) (he : g = d.formation) :
    (⟨d.actual.vacuum,g,d.actual.representation,d.actual.charge,
      Eq.mpr (congrArg (fun m : Formation y => d.reduction.response d.actual.vacuum.context.profile m
        d.actual.representation d.actual.charge) he) d.actual.witness⟩ : Occurrence d.reduction) =
        d.actual.occurrence := by
  subst g
  rfl

theorem singleton_occurrence (d : OriginalPreparation y) (h : Fin d.formation.1.edgeCount)
    (hs : d.formation.1.edgeCount = 1) :
    (singletonReduction d h hs).occurrence = d.actual.occurrence :=
  occurrence_of_formation_eq d _ ((edgeFormation_eq_iff_single d.formation h).mpr hs)

/-- This is equality of the original dependent residual image, including the
    full source occurrence and witness as well as all reduced data. -/
theorem singleton_residual_image (d : OriginalPreparation y) (h : Fin d.formation.1.edgeCount)
    (hs : d.formation.1.edgeCount = 1) :
    presentResidual d.reduction (singletonReduction d h hs).occurrence =
      presentResidual d.reduction d.actual.occurrence :=
  congrArg (presentResidual d.reduction) (singleton_occurrence d h hs)

def singletonCandidate (d : OriginalPreparation y) (h : Fin d.formation.1.edgeCount)
    (hs : d.formation.1.edgeCount = 1) : RefinedCandidate d.reduction d.schema d.refinement :=
  ⟨presentResidual d.reduction (singletonReduction d h hs).occurrence,
    Eq.mpr (congrArg d.refinement.Retained (singleton_residual_image d h hs)) d.retained⟩

theorem singleton_normal_form (d : OriginalPreparation y) (h : Fin d.formation.1.edgeCount)
    (hs : d.formation.1.edgeCount = 1) :
    normalizeRefined d.reduction d.schema d.refinement (singletonCandidate d h hs) = residual d :=
  congrArg (normalizeRefined d.reduction d.schema d.refinement)
    (show singletonCandidate d h hs = candidate d from Subtype.ext (singleton_residual_image d h hs))

/-- Keep the original partial support receipts as data, in their four
    separate codomains at the occurrence formed on the selected edge. -/
def singletonSupports (d : OriginalPreparation y) (h : Fin d.formation.1.edgeCount)
    (hs : d.formation.1.edgeCount = 1) :
    let o := (singletonReduction d h hs).occurrence
    let x := reducedDatum d.reduction o
    d.reduction.TransitionSupported o.input o.representation o.charge x.transition ×
      d.reduction.TransportSupported o.input o.representation o.charge x.transport ×
      d.reduction.LoopSupported o.input o.representation o.charge x.loop ×
      d.reduction.ChargeSupported o.input (d.assemble o.input.1 o.input.2).charge o.charge :=
  let o := (singletonReduction d h hs).occurrence
  ⟨d.admitted.transitionCompatible o,d.admitted.transportCompatible o,
    d.admitted.loopCompatible o,d.admitted.chargeCompatible o⟩

theorem singleton_reduction_licences (d : OriginalPreparation y) (h : Fin d.formation.1.edgeCount)
    (hs : d.formation.1.edgeCount = 1) :
    let o := (singletonReduction d h hs).occurrence
    let x := reducedDatum d.reduction o
    o.input.2.load = y.baselineLoad ∧
      d.reduction.afterLoad o.vacuum.context.profile o.input o.representation o.charge o.witness =
        y.baselineLoad ∧
      d.reduction.deformationRelation x.deformation (d.vacuum.profile y.target).deformation ∧
      d.reduction.restorationRelation x.restoration (d.vacuum.profile y.target).restoration :=
  let o := (singletonReduction d h hs).occurrence
  ⟨(d.admitted.sameDomain o).1,(d.admitted.sameDomain o).2,
    d.admitted.deformationCompatible o,d.admitted.restorationCompatible o⟩

/-- Applies on a proper edge cut too. The native query is at the cut test;
    compare the two original vacuum reads through that query's source answer.
    A vacuum reading has no slot for a reduction response at a new formation. -/
theorem edge_vacuum_agreement (d : OriginalPreparation y) (h : Fin d.formation.1.edgeCount)
    (r : VacuumRole) (q : d.vacuumSchema.Query (edgeTest d.formation.1 h) r) :
    let t := edgeTest d.formation.1 h
    (d.vacuumSchema.answerEq t r q).r
      (d.vacuumSchema.vacuumRead d.actual.vacuum.context.profile t r q)
      (d.vacuumSchema.vacuumRead d.vacuum.profile t r q) :=
  let t := edgeTest d.formation.1 h
  (d.vacuumSchema.answerEq t r q).trans (d.actual.vacuum.context.compatible t r q)
    ((d.vacuumSchema.answerEq t r q).symm (d.vacuum.compatible t r q))

end AASC.SMOriginalReductionEdge165

namespace AASC.SMOriginalProperResponse165

open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMA4Origin
open AASC.SMOriginalEdgeRestriction164 AASC.SMOriginalReductionEdge165

section Native
open AASC.SMNativeA6Incidence AASC.SMWholeSourceReader

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R) (G : NativeFamily (programme p))
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}

/-- The complete actual native application can be re-presented on the selected edge.
    Both formation-local programmes use this same source frame of the original protocol.
    The two global sites have the same underlying region and particle. -/
def edgeNativeRep (r : NativeRep G) (h : Fin r.formation.1.edgeCount) : NativeRep G where
  formation := edgeFormation r.formation h
  algebra := r.algebra
  index := r.index
  source := r.source
  role := r.role
  query := r.query
  inputRealized := r.inputRealized
  entry := fromApplication p (f := edgeFormation r.formation h) (i := r.index)
    (e := r.source) (toApplication p (f := r.formation) r.entry)
  outputRealized := r.outputRealized
  inputRealization := r.inputRealization
  outputRealization := r.outputRealization

theorem edgeNativeRep_readback (r : NativeRep G) (h : Fin r.formation.1.edgeCount) :
    let e := edgeNativeRep p G r h
    e.formation = edgeFormation r.formation h ∧ e.algebra = r.algebra ∧
    HEq e.index r.index ∧ HEq e.source r.source ∧ e.role = r.role ∧ HEq e.query r.query ∧
    HEq (toApplication p e.entry) (toApplication p r.entry) ∧
    HEq e.inputRealized r.inputRealized ∧ HEq e.outputRealized r.outputRealized ∧
    HEq e.inputRealization r.inputRealization ∧ HEq e.outputRealization r.outputRealization :=
  ⟨rfl,rfl,HEq.rfl,HEq.rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

variable (n : SourceInputs G b vs v assemble)

/-- On this original reduction, the parent representation cannot be the raw
    representation of a response at a genuinely different formation. -/
theorem native_parent_response_excluded (o : Occurrence (reduction G n))
    (h : Fin o.input.1.edgeCount) (many : o.input.1.edgeCount ≠ 1)
    (vp : VacuumPresentation v) (c : n.ChargeRaw) :
    ¬ Nonempty ((reduction G n).response vp.context.profile
      (edgeFormation o.input h) o.representation c) := by
  rintro ⟨receipt⟩
  exact edgeFormation_proper o.input h many
    (receipt.1.down.trans (every_occurrence_keeps_its_own_original_formation G n o).symm)

/-- The native operation invoked at the re-presented application takes one
    additional primitive graph receipt, at the actual old profile and raw charge. -/
def edgeNativeOccurrence (o : Occurrence (reduction G n))
    (h : Fin o.representation.formation.1.edgeCount)
    (support : n.nativeResponse o.vacuum.context.profile
      (edgeNativeRep p G o.representation h) o.charge) : Occurrence (reduction G n) :=
  receiveOccurrence G n o.vacuum (edgeNativeRep p G o.representation h) o.charge support

theorem edgeNativeOccurrence_readback (o : Occurrence (reduction G n))
    (h : Fin o.representation.formation.1.edgeCount)
    (support : n.nativeResponse o.vacuum.context.profile
      (edgeNativeRep p G o.representation h) o.charge) :
    let e := edgeNativeOccurrence p G n o h support
    e.vacuum = o.vacuum ∧ e.input = edgeFormation o.representation.formation h ∧
    e.charge = o.charge ∧ HEq (toApplication p e.representation.entry)
      (toApplication p o.representation.entry) ∧
    HEq (primitiveResponse G n e) support ∧
    (reducedDatum (reduction G n) e).deformation =
      n.deformation e.vacuum.context.profile e.input e.representation e.charge e.witness ∧
    (reducedDatum (reduction G n) e).restoration =
      n.restoration e.vacuum.context.profile e.input e.representation e.charge e.witness :=
  ⟨rfl,rfl,rfl,HEq.rfl,HEq.rfl,rfl,rfl⟩

end Native

section RepresentedUse
open AASC.SMChargeAttachment AASC.SMOriginalNativeSourceBinding

variable {I : Type} {D : I} {y : OriginalYD I D}
  {m : SourceModules y} {g : OriginalQualifications m} (q : RepresentationPoint m g)
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  (n : SourceA6Inputs q b vs v assemble)

theorem represented_parent_response_iff_single (o : Occurrence (sourceReduction q n))
    (h : Fin o.input.1.edgeCount) :
    Nonempty ((sourceReduction q n).response o.vacuum.context.profile
      (edgeFormation o.input h) o.representation o.charge) ↔ o.input.1.edgeCount = 1 := by
  constructor
  · rintro ⟨receipt⟩
    exact (edgeFormation_eq_iff_single o.input h).mp
      (receipt.1.down.trans (source_occurrence_keeps_exact_formation q n o).symm)
  · intro single
    rw [(edgeFormation_eq_iff_single o.input h).mpr single]
    exact ⟨o.witness⟩

/-- Any response on the restricted formation retaining the actual original
    product use has a unique possible raw representation, even with a different
    vacuum or raw charge. This identifies a necessary raw key before response. -/
theorem represented_edge_forces_raw_key (o : Occurrence (sourceReduction q n))
    (h : Fin o.input.1.edgeCount) (vp : VacuumPresentation v) (c : m.chargeSite.Raw)
    (r : SourceRepresentation q) (sameUse : r.use = o.representation.use)
    (receipt : (sourceReduction q n).response vp.context.profile (edgeFormation o.input h) r c) :
    r = ⟨edgeFormation o.input h,o.representation.use⟩ := by
  have form : edgeFormation o.input h = r.formation := receipt.1.down
  cases r with
  | mk f u =>
    change edgeFormation o.input h = f at form
    change u = o.representation.use at sameUse
    subst f
    subst u
    rfl

/-- The cut fixes both representation fields. Reuse the original raw charge and
    its actual equivalence-class receipt, without normalizing the raw charge. -/
def representedEdgeOccurrence (o : Occurrence (sourceReduction q n))
    (h : Fin o.input.1.edgeCount)
    (scope : n.Scope (edgeFormation o.input h) o.representation.use)
    (support : n.nativeResponse o.vacuum.context.profile
      ⟨edgeFormation o.input h,o.representation.use⟩ o.charge) :
    Occurrence (sourceReduction q n) where
  vacuum := o.vacuum
  input := edgeFormation o.input h
  representation := ⟨edgeFormation o.input h,o.representation.use⟩
  charge := o.charge
  witness := ⟨⟨rfl⟩,scope,o.witness.2.2.1,support⟩

theorem represented_edge_response_iff_primitives (o : Occurrence (sourceReduction q n))
    (h : Fin o.input.1.edgeCount) :
    (∃ r : SourceRepresentation q, r.use = o.representation.use ∧
      Nonempty ((sourceReduction q n).response o.vacuum.context.profile (edgeFormation o.input h)
        r o.charge)) ↔
    Nonempty (n.Scope (edgeFormation o.input h) o.representation.use ×
      n.nativeResponse o.vacuum.context.profile
        ⟨edgeFormation o.input h,o.representation.use⟩ o.charge) := by
  constructor
  · rintro ⟨r,hUse,⟨receipt⟩⟩
    have key := represented_edge_forces_raw_key q n o h o.vacuum o.charge r hUse receipt
    subst r
    exact ⟨⟨receipt.2.1,receipt.2.2.2⟩⟩
  · rintro ⟨⟨scope,support⟩⟩
    exact ⟨⟨edgeFormation o.input h,o.representation.use⟩,rfl,
      ⟨(representedEdgeOccurrence q n o h scope support).witness⟩⟩

end RepresentedUse
end AASC.SMOriginalProperResponse165

namespace AASC.SMOriginalCurrentLicense165

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCMetricConstruction AASCMetricityOriginalAssembly
open SSMOriginalCurrentLawCanonical SSMOriginalCurrentLawSource

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "EH" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "MetricLicense" => AASCMetricityOriginalAssembly.constructedLicensing

/-- The raw field uses the native data and formed connection of this very EH source. -/
def preField (x : EH) : RawFormedFieldSource a s Ω n I :=
  ⟨SSMOriginalReceivingRawResponseGrammar.fromRetained a s Ω n
    (neutralToRaw a s Ω n I x.original), x.original, x.point, x.inDomain, x.connection⟩

def changeSource (g : Five) (x : EH) : EH :=
  {x with original := changeNeutralBasis a s Ω n I g x.original}

def changeHistory (g : Five) (h : Hist) : Hist :=
  {h with original := changeSource a s Ω n I g h.original}

local notation "X" => changeSource a s Ω n I
local notation "Hst" => changeHistory a s Ω n I

theorem field_projection (g : Five) (x : EH) :
    preField a s Ω n I (X g x) =
      AASC.SMOriginalSourceLift164.changeFieldBasis a s Ω n I g (preField a s Ω n I x) := rfl

theorem current_preField (x : EH) :
    AASC.SMOriginalNetworkInterface147.currentNeutral a s Ω n I (preField a s Ω n I x) =
      x.original := rfl

theorem history_one (h : Hist) : Hst 1 h = h := by
  simp only [changeHistory, changeSource, change_neutral_basis_one]

theorem history_composition (g j : Five) (h : Hist) : Hst (g*j) h = Hst g (Hst j h) := by
  simp only [changeHistory, changeSource, change_neutral_basis_composition]

theorem whole_run (g : Five) (w : List (SourceOperation Ω n)) (x : EH) :
    SSMOriginalCurrentLawSource.run a s Ω n I w (X g x) =
      (SSMOriginalCurrentLawSource.run a s Ω n I w x).map (X g) := by
  simp only [actual_run_is_original_run]
  change (SSMOriginalReceivingNeutralHistories.neutralRun a s Ω n I w
    (changeNeutralBasis a s Ω n I g x.original)).map _ =
    ((SSMOriginalReceivingNeutralHistories.neutralRun a s Ω n I w x.original).map _).map _
  rw [SSMOriginalReceivingNeutralBasisHistories.actual_changed_neutral_word_square]
  cases SSMOriginalReceivingNeutralHistories.neutralRun a s Ω n I w x.original <;> rfl

theorem changed_metric (g : Five) (h : Hist) :
    actualMetric a s Ω n I (Hst g h) = actualMetric a s Ω n I h := by
  change (SSMOriginalCurrentLawSource.run a s Ω n I h.program (X g h.original)).map _ =
    (SSMOriginalCurrentLawSource.run a s Ω n I h.program h.original).map _
  rw [whole_run]
  cases SSMOriginalCurrentLawSource.run a s Ω n I h.program h.original <;> rfl

theorem changed_gate (g : Five) (h : Hist) :
    historyGate a s Ω n I (Hst g h) ↔ historyGate a s Ω n I h :=
  (actual_history_gate_is_original_gate a s Ω n I _).trans
    ((SSMOriginalReceivingNeutralBasisHistories.changed_history_gate a s Ω n I g
      (forgetHistory a s Ω n I h)).trans (actual_history_gate_is_original_gate a s Ω n I h).symm)

theorem original_metric_license (law : LocalLaw.LocalLawParameters) (g : Five) (h : Hist)
    (m : Option MetricField) :
    MetricLicense (task a s Ω n I law) (Hst g h) m ↔ MetricLicense (task a s Ω n I law) h m := by
  rw [canonical_license_exact_original_metric_projection, canonical_license_exact_original_metric_projection,
    changed_gate, changed_metric]

/-- The equivalence is on the original law's licensed histories for the actual metric. -/
def licensedHistories (law : LocalLaw.LocalLawParameters) (g : Five) (m : Option MetricField) :
    {h : Hist // MetricLicense (task a s Ω n I law) h m} ≃
      {h : Hist // MetricLicense (task a s Ω n I law) h m} where
  toFun h := ⟨Hst g h.1, (original_metric_license a s Ω n I law g h.1 m).mpr h.2⟩
  invFun h := ⟨Hst g⁻¹ h.1, (original_metric_license a s Ω n I law g⁻¹ h.1 m).mpr h.2⟩
  left_inv h := Subtype.ext (by
    change Hst g⁻¹ (Hst g h.1) = h.1
    rw [← history_composition, inv_mul_cancel, history_one])
  right_inv h := Subtype.ext (by
    change Hst g (Hst g⁻¹ h.1) = h.1
    rw [← history_composition, mul_inv_cancel, history_one])

theorem original_preparation_license (law : LocalLaw.LocalLawParameters) (g : Five)
    (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
    (p : CoordinatePoint) (d : p ∈ Ω) (A : FormedConnectionAt p) (φ : BosonicJet.FormedHiggsAt p) :
    let h := preparedHistory a s Ω n I z F μ p d A φ
    MetricLicense (task a s Ω n I law) (Hst g h) (actualMetric a s Ω n I h) :=
  (original_metric_license a s Ω n I law g _ _).mpr
    (actual_prepared_current_law_is_canonically_licensed a s Ω n I law z F μ p d A φ)

theorem declared_edge_keeps_source (law : LocalLaw.LocalLawParameters) {u v : Hist × Bool}
    (edge : ∃ tag, declaredOriginalEdge (task a s Ω n I law) u tag v) :
    u.1.original = v.1.original := by
  obtain ⟨tag, issued⟩ := edge
  cases tag with
  | inl red => exact congrArg (fun h : Hist => h.original) (show u.1 = v.1 from issued)
  | inr word =>
    have runEdge : continuationEdge a s Ω n I u word v := issued
    exact (congrArg (fun h : Hist => h.original) runEdge.1).symm

theorem declared_path_keeps_source (law : LocalLaw.LocalLawParameters) {u v : Hist × Bool}
    (path : Relation.ReflTransGen (fun x y => ∃ tag, declaredOriginalEdge (task a s Ω n I law) x tag y) u v) :
    u.1.original = v.1.original := by
  induction path with
  | refl => rfl
  | tail _ step ih => exact ih.trans (declared_edge_keeps_source a s Ω n I law step)

theorem declared_path_to_changed_history (law : LocalLaw.LocalLawParameters) (g : Five)
    (h : Hist) (flag : Bool) :
    Relation.ReflTransGen (fun x y => ∃ tag, declaredOriginalEdge (task a s Ω n I law) x tag y)
      (h,flag) (Hst g h,flag) ↔ g = 1 := by
  constructor
  · intro path
    have keep : h.original = X g h.original := declared_path_keeps_source a s Ω n I law path
    have same := congrArg (preField a s Ω n I) keep.symm
    rw [field_projection] at same
    exact (AASC.SMOriginalSourceLift164.whole_field_stabilizer a s Ω n I g _).mp same
  · rintro rfl
    rw [history_one]

open AASC.SMOriginalSpatial145 AASC.SMOriginalBoundaryOccupation158 AASC.SMOriginalFullField161
open AASCKleinGordon.StructuralSM.SourceOrderMetric

/-- The new basis is supplied to the original physical two-site constructor before either cut or word. -/
theorem reformed_original_cut (g : Five) (z : EdgePhases I) (F : OriginalFamilyBasis I)
    (μ : {r : ℝ // 0 < r}) (J : Opens CoordinatePoint) :
    let F' := originalFamilyBasisOfFive (g * basisFive I F)
    AASC.SMOriginalSourceLift164.changeFieldBasis a s ⊤ 1 I g
      (cutSource J (instrumentSource a s I z F μ)) = cutSource J (instrumentSource a s I z F' μ) := rfl

theorem reformed_original_endpoint (g : Five) (z : EdgePhases I) (F : OriginalFamilyBasis I)
    (μ : {r : ℝ // 0 < r}) (J : Opens CoordinatePoint) (H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint)) :
    let F' := originalFamilyBasisOfFive (g * basisFive I F)
    AASC.SMOriginalSourceLift164.changeFieldBasis a s ⊤ 1 I g (fullFinal a s I z F μ J H) =
      fullFinal a s I z F' μ J H := rfl

end AASC.SMOriginalCurrentLicense165

namespace AASC.SMOriginalLicensedStabilizer165

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction
open AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASC.SMOriginalSourceLift164

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Field" => RawFormedFieldSource a s Ω n I
local notation "Packet" => fieldCoefficients a s Ω n I
local notation "Basis" => fieldBasis a s Ω n I
local notation "Five" => FiveUnitaryCoefficientGroup I

/-- Read all four original coefficient matrices at the basis of this field. -/
theorem field_packet_is_reexpressed_uniform (law : LocalLaw.LocalLawParameters) (x : Field) :
    Packet law x = Basis x • uniformWeinbergPacket x.neutralCargo.phases
      x.neutralCargo.massScale.val law.higgsV := by
  apply ChargedNeutralPacket.ext
  · rfl
  · apply Subtype.ext
    apply MajoranaPair.ext
    · rfl
    · change transformedWeinbergTensor x.neutralCargo.basis x.neutralCargo.massScale.val law.higgsV =
        neutralCongruence (basisFive I x.neutralCargo.basis).2.1
          (neutralWeinbergTensor x.neutralCargo.massScale.val law.higgsV)
      simpa only [basis_five_roundtrip] using
        (same_five_original_weinberg_square (basisFive I x.neutralCargo.basis)
          x.neutralCargo.massScale.val law.higgsV).symm

/-- Conjugacy in the actual five-unitary coefficient group, at this field's fixed packet. -/
theorem field_packet_stabilizer_conjugacy (law : LocalLaw.LocalLawParameters) (x : Field) :
    MulAction.stabilizer Five (Packet law x) =
      (MulAction.stabilizer Five (uniformWeinbergPacket x.neutralCargo.phases
        x.neutralCargo.massScale.val law.higgsV)).map (MulAut.conj (Basis x)).toMonoidHom := by
  rw [field_packet_is_reexpressed_uniform]
  exact MulAction.stabilizer_smul_eq_stabilizer_map_conj _ _

variable [Nonempty I]

/-- The genuine positive mass and Higgs operands give the original residual group.
    The codomain fixes the measured coefficient packet in its supplied basis. -/
def field_packet_residual_group (law : LocalLaw.LocalLawParameters) (x : Field) :
    unitary ℂ × involutivePhases ≃* MulAction.stabilizer Five (Packet law x) :=
  (uniform_weinberg_residual_group x.neutralCargo.phases x.neutralCargo.massScale.val
    law.higgsV x.neutralCargo.massScale.property (ne_of_gt law.higgsV_pos)).trans
    (MulAction.stabilizerEquivStabilizer (field_packet_is_reexpressed_uniform a s Ω n I law x))

/-- A licence determines an attained original endpoint. Both the authorized metric
    and the stabilizer refer to that endpoint and its retained field operands. -/
theorem licensed_history_reaches_field_residual (law : LocalLaw.LocalLawParameters)
    (h : SSMOriginalCurrentLawSource.History a s Ω n I) (m : Option MetricField)
    (lic : AASCMetricityOriginalAssembly.constructedLicensing
      (SSMOriginalCurrentLawCanonical.task a s Ω n I law) h m) :
    ∃ y, SSMOriginalCurrentLawSource.run a s Ω n I h.program h.original = some y ∧
      m = some (currentMetric a s Ω n I (neutralToRaw a s Ω n I y.original)) ∧
      Nonempty (unitary ℂ × involutivePhases ≃* MulAction.stabilizer Five
        (Packet law (AASC.SMOriginalCurrentLicense165.preField a s Ω n I y))) := by
  obtain ⟨gate, metric⟩ :=
    (SSMOriginalCurrentLawCanonical.canonical_license_exact_original_metric_projection
      a s Ω n I law h m).mp lic
  obtain ⟨y, run⟩ := (SSMOriginalCurrentLawSource.actual_no_failure_iff_endpoint
      a s Ω n I h.program h.original).mp gate.2
  refine ⟨y, run, ?_, ⟨field_packet_residual_group a s Ω n I law
    (AASC.SMOriginalCurrentLicense165.preField a s Ω n I y)⟩⟩
  simpa only [SSMOriginalCurrentLawCanonical.actualMetric, run, Option.map_some] using metric

end AASC.SMOriginalLicensedStabilizer165

namespace AASC.SMOriginalEHFamily165

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.GradedGauge AASCKleinGordon.StructuralSM.CustodialFamilyReception
open AASCKleinGordon.StructuralSM.BosonicJet AASCKleinGordon.StructuralSM.CommonBosonicDensity
open SSMOriginalCurrentLawSource SSMOriginalCurrentLawQuestions

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Act" => AASC.SMOriginalCurrentLicense165.changeSource a s Ω n I
local notation "Y" => representedChargedParameters a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.observe a s Ω n I

/-- The computed source coefficients realize the original Dirac rebase,
    component by component, before any fermion polynomial is evaluated. -/
theorem represented_rebase (g : Five) (x : Src) :
    Y (Act g x).original = physicalDiracFamilyRebase I (originalFamilyBasisOfFive g) (Y x.original) := by
  have e := actual_changed_source_charged_squares a s Ω n I g x.original
  exact dirac_yukawa_parameters_ext I _ _ e.1 e.2.1 e.2.2

theorem source_chiral_row_pullback (g : Five) (x : Src) :
    chiralFamilyTransform I (originalFamilyBasisOfFive g) (diracToChiralYukawa I (Y (Act g x).original)) =
      diracToChiralYukawa I (Y x.original) := by
  rw [represented_rebase]
  exact physical_dirac_chiral_family_square I (originalFamilyBasisOfFive g) (Y x.original)

theorem charged_reader_pullback (law : LocalLaw.LocalLawParameters) (g : Five) (x : Src) :
    familyLawEquiv I (originalFamilyBasisOfFive g) (Read law (Act g x) .chargedPolynomial) =
      Read law x .chargedPolynomial := by
  change familyLawEquiv I (originalFamilyBasisOfFive g) (physicalChargedLaw I (Y (Act g x).original)) =
    physicalChargedLaw I (Y x.original)
  rw [represented_rebase]
  exact physical_charged_field_family_square I (originalFamilyBasisOfFive g) (Y x.original)

theorem formed_connection_commutes (g : Five) (x : Src) (j : Fin 4) :
    fermionFormedConnection I (Act g x).point (Act g x).connection j *
        internalFamilyMatrix I (originalFamilyBasisOfFive g) =
      internalFamilyMatrix I (originalFamilyBasisOfFive g) * fermionFormedConnection I x.point x.connection j :=
  actual_family_formed_connection_commutes I (originalFamilyBasisOfFive g) x.point x.connection j

theorem source_kinetic_density_pullback (g : Five) (x : Src) :
    let z := Act g x
    familyFirstLawEquiv I (originalFamilyBasisOfFive g)
      (fermionEHKineticDensity I z.original.old.data.metric.val z.original.old.data.metric.property
        z.point (fermionFormedConnection I z.point z.connection)) =
      fermionEHKineticDensity I x.original.old.data.metric.val x.original.old.data.metric.property
        x.point (fermionFormedConnection I x.point x.connection) := by
  change familyFirstLawEquiv I (originalFamilyBasisOfFive g)
    (fermionEHKineticDensity I x.original.old.data.metric.val x.original.old.data.metric.property
      x.point (fermionFormedConnection I x.point x.connection)) =
    fermionEHKineticDensity I x.original.old.data.metric.val x.original.old.data.metric.property
      x.point (fermionFormedConnection I x.point x.connection)
  unfold fermionEHKineticDensity
  rw [map_smul,actual_family_formed_real_kinetic]

/-- Pull back the actual registered EH polynomial, with its original volume,
    metric spin convention, full formed connection and charged interaction. -/
theorem fermion_reader_pullback (law : LocalLaw.LocalLawParameters) (g : Five) (x : Src) :
    familyFirstLawEquiv I (originalFamilyBasisOfFive g) (Read law (Act g x) .fermionPolynomial) =
      Read law x .fermionPolynomial := by
  change familyFirstLawEquiv I (originalFamilyBasisOfFive g)
    (sameEHFermionPolynomial a s Ω n I (Act g x)) = sameEHFermionPolynomial a s Ω n I x
  unfold sameEHFermionPolynomial
  rw [map_add]
  apply congrArg₂ (fun u v : FermionJetLaw I => u + v)
  · exact source_kinetic_density_pullback a s Ω n I g x
  · have hc : familyLawEquiv I (originalFamilyBasisOfFive g)
          (physicalChargedLaw I (Y (Act g x).original)) = physicalChargedLaw I (Y x.original) :=
      charged_reader_pullback a s Ω n I law g x
    change familyFirstLawEquiv I (originalFamilyBasisOfFive g)
      ((nativeRealClockVolume (sameEHMetric a s Ω n I x) : ℂ) •
        fermionJetLawInclude I (physicalChargedLaw I (Y (Act g x).original))) =
      (nativeRealClockVolume (sameEHMetric a s Ω n I x) : ℂ) •
        fermionJetLawInclude I (physicalChargedLaw I (Y x.original))
    rw [map_smul,actual_family_first_law_original_square,hc]

/-- The same original metric and original hypercharge generator are read on
    both presentations. Every named chiral/family anchor gives a nonzero
    current there; no choice of an arbitrary matrix direction is required. -/
theorem original_hypercharge_current (law : LocalLaw.LocalLawParameters) (g : Five) (x : Src)
    (f : LocalLaw.ChiralSpecies) (i : I) :
    Read law (Act g x) (.fermionCurrent (fermionHyperchargeGenerator I)) =
        Read law x (.fermionCurrent (fermionHyperchargeGenerator I)) ∧
      Read law x (.fermionCurrent (fermionHyperchargeGenerator I)) ≠ (0 : FermionJetLaw I) := by
  refine ⟨rfl,?_⟩
  exact fermion_eh_current_density_nonzero I x.original.old.data.metric.val x.original.old.data.metric.property
    x.point (fermionHyperchargeGenerator I) (fermion_hypercharge_generator_hermitian I)
    (fermionSpeciesSlot I f i (chiralGaugeAnchor f)) (fermionSpeciesSlot I f i (chiralGaugeAnchor f))
    (fermion_hypercharge_generator_anchor_nonzero I f i)

theorem licensed_history_fermion_readback (law : LocalLaw.LocalLawParameters) (g : Five)
    (H : SSMOriginalCurrentLawSource.History a s Ω n I)
    (licensed : SSMOriginalCurrentLawSource.historyGate a s Ω n I H) :
    ∃ endpoint : Src, SSMOriginalCurrentLawSource.run a s Ω n I H.program H.original = some endpoint ∧
      SSMOriginalCurrentLawQuestions.answers a s Ω n I law H (.original .fermionPolynomial) =
        some (familyFirstLawEquiv I (originalFamilyBasisOfFive g)
          (Read law (Act g endpoint) .fermionPolynomial)) := by
  obtain ⟨endpoint,success⟩ :=
    (actual_no_failure_iff_endpoint a s Ω n I H.program H.original).mp licensed.2
  refine ⟨endpoint,success,?_⟩
  rw [actual_question_response_is_partial_endpoint,success,Option.map_some]
  exact congrArg some (fermion_reader_pullback a s Ω n I law g endpoint).symm

theorem partial_fermion_answer_square (law : LocalLaw.LocalLawParameters) (g : Five)
    (H : SSMOriginalCurrentLawSource.History a s Ω n I) :
    (SSMOriginalCurrentLawQuestions.answers a s Ω n I law
        (AASC.SMOriginalCurrentLicense165.changeHistory a s Ω n I g H) (.original .fermionPolynomial)).map
        (fun q => familyFirstLawEquiv I (originalFamilyBasisOfFive g) q) =
      SSMOriginalCurrentLawQuestions.answers a s Ω n I law H (.original .fermionPolynomial) := by
  change ((SSMOriginalCurrentLawSource.run a s Ω n I H.program (Act g H.original)).map
    (fun z => Read law z .fermionPolynomial)).map _ =
      (SSMOriginalCurrentLawSource.run a s Ω n I H.program H.original).map
        (fun z => Read law z .fermionPolynomial)
  rw [AASC.SMOriginalCurrentLicense165.whole_run]
  cases SSMOriginalCurrentLawSource.run a s Ω n I H.program H.original with
  | none => rfl
  | some z => exact congrArg some (fermion_reader_pullback a s Ω n I law g z)

end AASC.SMOriginalEHFamily165

#check AASC.SMOriginalReductionEdge165.edgePullback
#print axioms AASC.SMOriginalReductionEdge165.edgePullback
#check AASC.SMOriginalReductionEdge165.edgePullback_identity
#print axioms AASC.SMOriginalReductionEdge165.edgePullback_identity
#check AASC.SMOriginalReductionEdge165.edgePullback_single
#print axioms AASC.SMOriginalReductionEdge165.edgePullback_single
#check AASC.SMOriginalReductionEdge165.edgeFormation_eq_iff_single
#print axioms AASC.SMOriginalReductionEdge165.edgeFormation_eq_iff_single
#check AASC.SMOriginalReductionEdge165.singletonResponse
#print axioms AASC.SMOriginalReductionEdge165.singletonResponse
#check AASC.SMOriginalReductionEdge165.singletonReduction
#print axioms AASC.SMOriginalReductionEdge165.singletonReduction
#check AASC.SMOriginalReductionEdge165.singleton_occurrence
#print axioms AASC.SMOriginalReductionEdge165.singleton_occurrence
#check AASC.SMOriginalReductionEdge165.singleton_residual_image
#print axioms AASC.SMOriginalReductionEdge165.singleton_residual_image
#check AASC.SMOriginalReductionEdge165.singletonCandidate
#print axioms AASC.SMOriginalReductionEdge165.singletonCandidate
#check AASC.SMOriginalReductionEdge165.singleton_normal_form
#print axioms AASC.SMOriginalReductionEdge165.singleton_normal_form
#check AASC.SMOriginalReductionEdge165.singletonSupports
#print axioms AASC.SMOriginalReductionEdge165.singletonSupports
#check AASC.SMOriginalReductionEdge165.singleton_reduction_licences
#print axioms AASC.SMOriginalReductionEdge165.singleton_reduction_licences
#check AASC.SMOriginalReductionEdge165.edge_vacuum_agreement
#print axioms AASC.SMOriginalReductionEdge165.edge_vacuum_agreement
#check AASC.SMOriginalProperResponse165.edgeNativeRep
#print axioms AASC.SMOriginalProperResponse165.edgeNativeRep
#check AASC.SMOriginalProperResponse165.edgeNativeRep_readback
#print axioms AASC.SMOriginalProperResponse165.edgeNativeRep_readback
#check AASC.SMOriginalProperResponse165.native_parent_response_excluded
#print axioms AASC.SMOriginalProperResponse165.native_parent_response_excluded
#check AASC.SMOriginalProperResponse165.edgeNativeOccurrence
#print axioms AASC.SMOriginalProperResponse165.edgeNativeOccurrence
#check AASC.SMOriginalProperResponse165.edgeNativeOccurrence_readback
#print axioms AASC.SMOriginalProperResponse165.edgeNativeOccurrence_readback
#check AASC.SMOriginalProperResponse165.represented_parent_response_iff_single
#print axioms AASC.SMOriginalProperResponse165.represented_parent_response_iff_single
#check AASC.SMOriginalProperResponse165.represented_edge_forces_raw_key
#print axioms AASC.SMOriginalProperResponse165.represented_edge_forces_raw_key
#check AASC.SMOriginalProperResponse165.representedEdgeOccurrence
#print axioms AASC.SMOriginalProperResponse165.representedEdgeOccurrence
#check AASC.SMOriginalProperResponse165.represented_edge_response_iff_primitives
#print axioms AASC.SMOriginalProperResponse165.represented_edge_response_iff_primitives
#check AASC.SMOriginalCurrentLicense165.preField
#print axioms AASC.SMOriginalCurrentLicense165.preField
#check AASC.SMOriginalCurrentLicense165.changeSource
#print axioms AASC.SMOriginalCurrentLicense165.changeSource
#check AASC.SMOriginalCurrentLicense165.changeHistory
#print axioms AASC.SMOriginalCurrentLicense165.changeHistory
#check AASC.SMOriginalCurrentLicense165.field_projection
#print axioms AASC.SMOriginalCurrentLicense165.field_projection
#check AASC.SMOriginalCurrentLicense165.current_preField
#print axioms AASC.SMOriginalCurrentLicense165.current_preField
#check AASC.SMOriginalCurrentLicense165.history_one
#print axioms AASC.SMOriginalCurrentLicense165.history_one
#check AASC.SMOriginalCurrentLicense165.history_composition
#print axioms AASC.SMOriginalCurrentLicense165.history_composition
#check AASC.SMOriginalCurrentLicense165.whole_run
#print axioms AASC.SMOriginalCurrentLicense165.whole_run
#check AASC.SMOriginalCurrentLicense165.changed_metric
#print axioms AASC.SMOriginalCurrentLicense165.changed_metric
#check AASC.SMOriginalCurrentLicense165.changed_gate
#print axioms AASC.SMOriginalCurrentLicense165.changed_gate
#check AASC.SMOriginalCurrentLicense165.original_metric_license
#print axioms AASC.SMOriginalCurrentLicense165.original_metric_license
#check AASC.SMOriginalCurrentLicense165.licensedHistories
#print axioms AASC.SMOriginalCurrentLicense165.licensedHistories
#check AASC.SMOriginalCurrentLicense165.original_preparation_license
#print axioms AASC.SMOriginalCurrentLicense165.original_preparation_license
#check AASC.SMOriginalCurrentLicense165.declared_edge_keeps_source
#print axioms AASC.SMOriginalCurrentLicense165.declared_edge_keeps_source
#check AASC.SMOriginalCurrentLicense165.declared_path_keeps_source
#print axioms AASC.SMOriginalCurrentLicense165.declared_path_keeps_source
#check AASC.SMOriginalCurrentLicense165.declared_path_to_changed_history
#print axioms AASC.SMOriginalCurrentLicense165.declared_path_to_changed_history
#check AASC.SMOriginalCurrentLicense165.reformed_original_cut
#print axioms AASC.SMOriginalCurrentLicense165.reformed_original_cut
#check AASC.SMOriginalCurrentLicense165.reformed_original_endpoint
#print axioms AASC.SMOriginalCurrentLicense165.reformed_original_endpoint
#check AASC.SMOriginalLicensedStabilizer165.field_packet_is_reexpressed_uniform
#print axioms AASC.SMOriginalLicensedStabilizer165.field_packet_is_reexpressed_uniform
#check AASC.SMOriginalLicensedStabilizer165.field_packet_stabilizer_conjugacy
#print axioms AASC.SMOriginalLicensedStabilizer165.field_packet_stabilizer_conjugacy
#check AASC.SMOriginalLicensedStabilizer165.field_packet_residual_group
#print axioms AASC.SMOriginalLicensedStabilizer165.field_packet_residual_group
#check AASC.SMOriginalLicensedStabilizer165.licensed_history_reaches_field_residual
#print axioms AASC.SMOriginalLicensedStabilizer165.licensed_history_reaches_field_residual
#check AASC.SMOriginalEHFamily165.represented_rebase
#print axioms AASC.SMOriginalEHFamily165.represented_rebase
#check AASC.SMOriginalEHFamily165.source_chiral_row_pullback
#print axioms AASC.SMOriginalEHFamily165.source_chiral_row_pullback
#check AASC.SMOriginalEHFamily165.charged_reader_pullback
#print axioms AASC.SMOriginalEHFamily165.charged_reader_pullback
#check AASC.SMOriginalEHFamily165.formed_connection_commutes
#print axioms AASC.SMOriginalEHFamily165.formed_connection_commutes
#check AASC.SMOriginalEHFamily165.source_kinetic_density_pullback
#print axioms AASC.SMOriginalEHFamily165.source_kinetic_density_pullback
#check AASC.SMOriginalEHFamily165.fermion_reader_pullback
#print axioms AASC.SMOriginalEHFamily165.fermion_reader_pullback
#check AASC.SMOriginalEHFamily165.original_hypercharge_current
#print axioms AASC.SMOriginalEHFamily165.original_hypercharge_current
#check AASC.SMOriginalEHFamily165.licensed_history_fermion_readback
#print axioms AASC.SMOriginalEHFamily165.licensed_history_fermion_readback
#check AASC.SMOriginalEHFamily165.partial_fermion_answer_square
#print axioms AASC.SMOriginalEHFamily165.partial_fermion_answer_square
