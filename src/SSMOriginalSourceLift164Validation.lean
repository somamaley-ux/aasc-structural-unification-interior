import SSMOriginalOccupiedPorts163Validation
import SSMOriginalWholeDiagramProducer
import SSMOriginalLatticeContinuation
import SSMSourceQualifiedNeutralCoefficientPacket
import SSMSourceQualifiedLiftFamily

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalOwnerReadback164

open AASC.SMA5
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.ActualLawReception AASCKleinGordon.OperationalSR
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.SourceOrderMetric (AdmittedMetricTarget)
open AASC.SMOriginalSpatial145 AASC.SMOriginalBoundaryOccupation158 AASC.SMOriginalFullField161
open AASC.SMOriginalNativeInputBinding (Stage)
open AASC.SMOriginalOccupiedGeometryOwner109 (ownerPoint owner_is_original)

variable {c : TargetContext} {Interior : Type} {D : Interior}
  {A : Type} [Fintype A] [DecidableEq A]
  {phases : EdgePhases A} {parameters : OriginalFamilyParameters}
  (stage : Stage c Interior D A phases parameters)
  (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]
  (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})

/-- The two events returned by the reached source's actual measuring operation have
    distinct original site positions. The Source109 owner-point map sends both to
    its recorded owner. On this proper cut no function on that map's output can
    read back both positions, including at any independently admitted metric. -/
theorem measured_sites_do_not_factor_through_recorded_owner :
    let marked := instrumentSource a s I z F μ
    ∃ (J : Opens CoordinatePoint) (q : CoordinatePoint), marked.point ∈ J ∧
      q 0 = marked.point 0 ∧ srEventCoordinates.symm q ∈ marked.base.old.data.region ∧
      srEventCoordinates.symm q ∉ (cutSource J marked).base.old.data.region ∧
      ∀ H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint),
        let d := (fullFinal a s I z F μ J H).base.old.data
        let query : MeasuringQuery := ⟨d.frame,d.origin,2⟩
        let answer := actualMeasuringAnswer a s ⊤ 1 d query 0 1
        measuringRead a s ⊤ 1 d query 0 1 = some answer ∧
        d.sites.position 1 ≠ d.sites.position 0 ∧
        ownerPoint stage (srEventCoordinates answer.firstEvent) =
          (AASC.SMOriginalNativeInputBinding.Stage.received stage).owner ∧
        ownerPoint stage (srEventCoordinates answer.secondEvent) =
          (AASC.SMOriginalNativeInputBinding.Stage.received stage).owner ∧
        ¬ ∃ readback : (AASC.SMOriginalNativeInputBinding.Stage.core stage).yd.a1.Presentation
              (AASC.SMOriginalNativeInputBinding.Stage.core stage).yd.target → SRSpace,
          readback (ownerPoint stage (srEventCoordinates answer.firstEvent)) = d.sites.position 0 ∧
          readback (ownerPoint stage (srEventCoordinates answer.secondEvent)) = d.sites.position 1 := by
  intro marked
  obtain ⟨J,q,inside,time,original,outside,_,_,_,ruler⟩ := instruments_on_one_spatial_cut a s I z F μ
  refine ⟨J,q,inside,time,original,outside,?_⟩
  intro H d query answer
  have admitted : measuringDomain a s ⊤ 1 d query 0 1 := ruler
  have apart : d.sites.position 1 ≠ d.sites.position 0 := admitted.2.2.2.1
  refine ⟨if_pos admitted,apart,
    owner_is_original stage (srEventCoordinates answer.firstEvent),
    owner_is_original stage (srEventCoordinates answer.secondEvent),?_⟩
  rintro ⟨readback,first,second⟩
  exact apart (second.symm.trans first)

end AASC.SMOriginalOwnerReadback164

namespace AASC.SMOriginalEdgeRestriction164

open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMA4Origin AASC.SMA4Retention
open AASC.SMLatticeSource AASC.SMLatticeComparison AASC.SMLatticeContinuation

variable {I : Type} {D : I} {y : OriginalYD I D}

/-- Retain every original vertex and residue, and restrict the actual edge
    family to the one selected edge, with both original support receipts. -/
def edgeTest (t : OriginalFiniteTest y) (h : Fin t.edgeCount) : OriginalFiniteTest y where
  localCount := t.localCount
  region := t.region
  localLedger := t.localLedger
  edgeCount := 1
  start := fun _ => t.start h
  finish := fun _ => t.finish h
  interface := fun _ => t.interface h
  continuation := fun _ => t.continuation h
  supported := fun _ => t.supported h
  transition := fun _ => t.transition h
  comparison := fun _ => t.comparison h
  comparisonSupported := fun _ => t.comparisonSupported h
  loopCount := t.loopCount
  loopRegion := t.loopRegion
  residue := t.residue

def edgeAssembly {t : OriginalFiniteTest y} (a : OriginalAssembly t) (h : Fin t.edgeCount) :
    OriginalAssembly (edgeTest t h) where
  presentation := a.presentation
  fixedBoundary := a.fixedBoundary
  inputMatches := a.inputMatches
  transition := fun _ => a.transition h
  continuationMatches := fun _ => a.continuationMatches h
  interfaceMatches := fun _ => a.interfaceMatches h
  transitionMatches := fun _ => a.transitionMatches h
  comparison := fun _ => a.comparison h
  comparisonMatches := fun _ => a.comparisonMatches h
  comparisonSupported := fun _ => a.comparisonSupported h
  load := a.load

def edgeFormation (f : Formation y) (h : Fin f.1.edgeCount) : Formation y :=
  ⟨edgeTest f.1 h, edgeAssembly f.2 h⟩

theorem edgeFormation_proper (f : Formation y) (h : Fin f.1.edgeCount)
    (many : f.1.edgeCount ≠ 1) : edgeFormation f h ≠ f := by
  intro eq
  exact many (congrArg (fun m : Formation y => m.1.edgeCount) eq).symm

/-- Both actual gauge-arrow families and baseline-load receipts from the old
    probe produce a probe at a distinct test whenever another edge was removed. -/
def edgeProbe (p : OriginalProbe y) (h : Fin p.test.edgeCount) : OriginalProbe y where
  test := edgeTest p.test h
  left := edgeAssembly p.left h
  right := edgeAssembly p.right h
  gauge := {
    localChange := p.gauge.localChange
    adjustment := fun _ => p.gauge.adjustment h
    adjustmentSupported := fun _ => p.gauge.adjustmentSupported h }
  sameDomain := p.sameDomain

theorem edgeProbe_admitted (p : OriginalProbe y) (h : Fin p.test.edgeCount) :
    originalProbeRelation y (edgeTest p.test h) (edgeAssembly p.left h) (edgeAssembly p.right h) :=
  ⟨⟨(edgeProbe p h).gauge⟩,(edgeProbe p h).sameDomain⟩

theorem prepared_edge_load (d : OriginalPreparation y) (h : Fin d.formation.1.edgeCount) :
    (edgeFormation d.formation h).2.load = y.baselineLoad :=
  (d.admitted.sameDomain d.actual.occurrence).1

variable {k : OriginalParticleInputs y} {f : Formation y} {R : ResponseGraphs k}

/-- ParticleIndex, localDomain, localParticle and actualOrigin of 567/575
    reduce to their original values because all vertices and presentations
    survive. Retain the original pre-answer domain and action, at these keys. -/
def edgeProgramme (p : Programme R f) (h : Fin f.1.edgeCount) :
    Programme R (edgeFormation f h) where
  sourceLedger := p.sourceLedger
  sameSource := p.sameSource
  AD := p.AD
  BoundaryAnswer := p.BoundaryAnswer
  boundaryEq := p.boundaryEq
  Status := p.Status
  statusEq := p.statusEq
  RawAnswer := p.RawAnswer
  answerEq := p.answerEq
  supportsBoundary := p.supportsBoundary
  supportsStatus := p.supportsStatus
  boundarySupportStable := p.boundarySupportStable
  statusSupportStable := p.statusSupportStable
  Domain := p.Domain
  target := p.target
  targetParticle := p.targetParticle
  call := p.call
  boundaryExtraction := p.boundaryExtraction
  StatusGraph := p.StatusGraph

theorem edgeProgramme_domain (p : Programme R f) (h : Fin f.1.edgeCount)
    (i : ParticleIndex k f) (v : NativeE R i) (r : LedgerRole) (q : p.AD r) :
    (edgeProgramme p h).Domain i v r q = p.Domain i v r q := rfl

/-- The complete admission, result, action and keyed extraction are carried in
    both directions. Neither the original call nor its result is selected. -/
def edgeApplications (p : Programme R f) (h : Fin f.1.edgeCount)
    (i : ParticleIndex k f) (v : NativeE R i) (r : LedgerRole) (q : p.AD r) :
    ApplicationEntry p i v r q ≃ ApplicationEntry (edgeProgramme p h) i v r q where
  toFun w := ⟨w.domain,w.result,w.action,w.boundary,w.extraction⟩
  invFun w := ⟨w.domain,w.result,w.action,w.boundary,w.extraction⟩
  left_inv w := by cases w; rfl
  right_inv w := by cases w; rfl

/-- Re-encode an original whole answer using the original application and
    status graphs in both directions. Empty and multiple graphs are permitted. -/
def edgeOutput (p : Programme R f) (h : Fin f.1.edgeCount) (out : OriginalOutput p) :
    OriginalOutput (edgeProgramme p h) where
  wholeReply i v r q := {
    value := (out.wholeReply i v r q).value
    boundaryFidelity := fun b => by
      constructor
      · intro hs
        obtain ⟨⟨w,rel⟩⟩ := ((out.wholeReply i v r q).boundaryFidelity b).mp hs
        exact ⟨⟨(edgeApplications p h i v r q) w,rel⟩⟩
      · rintro ⟨⟨w,rel⟩⟩
        exact ((out.wholeReply i v r q).boundaryFidelity b).mpr
          ⟨⟨(edgeApplications p h i v r q).symm w,rel⟩⟩
    statusFidelity := fun b => by
      constructor
      · intro hs
        obtain ⟨⟨w,rel⟩⟩ := ((out.wholeReply i v r q).statusFidelity b).mp hs
        exact ⟨⟨⟨w.status,w.witness⟩,rel⟩⟩
      · rintro ⟨⟨w,rel⟩⟩
        exact ((out.wholeReply i v r q).statusFidelity b).mpr
          ⟨⟨⟨w.status,w.witness⟩,rel⟩⟩ }

theorem edge_original_read (p : Programme R f) (h : Fin f.1.edgeCount)
    (out : OriginalOutput p) (i : ParticleIndex k f) (v : NativeE R i)
    (r : LedgerRole) (q : p.AD r) :
    originalRead (edgeProgramme p h) (edgeOutput p h out) i v r q =
      originalRead p out i v r q := rfl

theorem edge_charge_equality_iff (p : Programme R f) (h : Fin f.1.edgeCount)
    (out : OriginalOutput p) (x z : RawResponse (f := f) R) :
    sourceCharge (edgeProgramme p h) (edgeOutput p h out) x =
        sourceCharge (edgeProgramme p h) (edgeOutput p h out) z ↔
      sourceCharge p out x = sourceCharge p out z :=
  (native_charge_equality_iff_original_full_AD (edgeProgramme p h) (edgeOutput p h out) x z).trans
    (native_charge_equality_iff_original_full_AD p out x z).symm

def edgeNodes (t : OriginalFiniteTest y) (h : Fin t.edgeCount)
    (n : (i : Fin t.localCount) → PathNode R t i) (i : Fin t.localCount) :
    PathNode R (edgeTest t h) i := ⟨(n i).particle,(n i).context,(n i).response⟩

theorem edge_transport_call (t : OriginalFiniteTest y) (h : Fin t.edgeCount)
    (n : (i : Fin t.localCount) → PathNode R t i) :
    edgeCall R (edgeTest t h) (edgeNodes t h n) ⟨0,Nat.zero_lt_one⟩ = edgeCall R t n h := rfl

/-- A licensed parent transport and particle-persistence receipt at the chosen
    edge act on the cut with literally the same source frames and response. -/
def edgeTransportWalk (p : Programme R f) (J : OriginalSourceRelations p)
    (t : OriginalFiniteTest y) (h : Fin t.edgeCount)
    (n : (i : Fin t.localCount) → PathNode R t i)
    (a : actionGraph R (edgeCall R t n h) (n (t.start h)).response (n (t.finish h)).response)
    (c : J.particleCorrespondence (nodeFrame R (n (t.start h))) (nodeFrame R (n (t.finish h)))
      ⟨edgeCall R t n h,a⟩) :
    SourceWalk R p J (edgeTest t h) (edgeNodes t h n) (t.start h) (t.finish h) :=
  transportEdge R p J (edgeTest t h) (edgeNodes t h n) ⟨0,Nat.zero_lt_one⟩ a c

def includeEdgeWalk (p : Programme R f) (J : OriginalSourceRelations p)
    (t : OriginalFiniteTest y) (h : Fin t.edgeCount)
    (n : (i : Fin t.localCount) → PathNode R t i)
    {u v : Fin t.localCount} (w : SourceWalk R p J (edgeTest t h) (edgeNodes t h n) u v) :
    SourceWalk R p J t n u v := by
  exact @AASC.SMLatticeContinuation.SourceWalk.rec
    I D y k R f p J (edgeTest t h) (edgeNodes t h n)
    (fun (i j : Fin t.localCount)
      (_ : SourceWalk R p J (edgeTest t h) (edgeNodes t h n) i j) =>
        SourceWalk R p J t n i j)
    (fun i => @AASC.SMLatticeContinuation.SourceWalk.identity I D y k R f p J t n i)
    (fun _ step persistence =>
      @AASC.SMLatticeContinuation.SourceWalk.edge I D y k R f p J t n h step persistence)
    (fun {i j l} _ _ ihLeft ihRight =>
      @AASC.SMLatticeContinuation.SourceWalk.compose I D y k R f p J t n i j l ihLeft ihRight)
    u v w

theorem include_actual_transport_walk (p : Programme R f) (J : OriginalSourceRelations p)
    (t : OriginalFiniteTest y) (h : Fin t.edgeCount)
    (n : (i : Fin t.localCount) → PathNode R t i)
    (a : actionGraph R (edgeCall R t n h) (n (t.start h)).response (n (t.finish h)).response)
    (c : J.particleCorrespondence (nodeFrame R (n (t.start h))) (nodeFrame R (n (t.finish h)))
      ⟨edgeCall R t n h,a⟩) :
    includeEdgeWalk p J t h n (edgeTransportWalk p J t h n a c) =
      transportEdge R p J t n h a c := rfl

end AASC.SMOriginalEdgeRestriction164

namespace AASC.SMOriginalSourceLift164

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.PhysicalOperative AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Field" => RawFormedFieldSource a s Ω n I
local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Current" => AASC.SMOriginalNetworkInterface147.currentNeutral a s Ω n I

/-- Retain the entire function-bearing source, replacing only its linked family basis. -/
def atBasis (F : OriginalFamilyBasis I) (x : Field) : Field :=
  {x with neutralCargo := {x.neutralCargo with basis := F}}

def fieldBasis (x : Field) : Five := basisFive I x.neutralCargo.basis

def changeFieldBasis (g : Five) (x : Field) : Field :=
  {x with neutralCargo := changeNeutralBasis a s Ω n I g x.neutralCargo}

local notation "B" => fieldBasis a s Ω n I
local notation "Act" => changeFieldBasis a s Ω n I
local notation "At" => atBasis a s Ω n I

/-- Remove the choice of linked basis while retaining every other original operand. -/
def normalizedField (x : Field) : Field := At (originalFamilyBasisOfFive (1 : Five)) x

local notation "Normed" => normalizedField a s Ω n I

theorem read_changed_basis (g : Five) (x : Field) : B (Act g x) = g * B x :=
  five_basis_roundtrip I _

theorem original_basis_recovers (x : Field) :
    At (originalFamilyBasisOfFive (B x)) (Normed x) = x := by
  simp only [fieldBasis, basis_five_roundtrip, atBasis, normalizedField]

theorem exact_field_lift (g : Five) (x y : Field) :
    Act g x = y ↔ Normed x = Normed y ∧ g = B y * (B x)⁻¹ := by
  constructor
  · rintro rfl
    refine ⟨rfl, ?_⟩
    rw [read_changed_basis]
    simp [mul_assoc]
  · rintro ⟨same, rfl⟩
    have product : (B y * (B x)⁻¹) * B x = B y := by simp [mul_assoc]
    change At (originalFamilyBasisOfFive ((B y * (B x)⁻¹) * B x)) (Normed x) = y
    rw [product, same, original_basis_recovers]

theorem complete_field_lift_unique (x y : Field) :
    (∃! g : Five, Act g x = y) ↔ Normed x = Normed y := by
  constructor
  · rintro ⟨g, hg, _⟩
    exact ((exact_field_lift a s Ω n I g x y).mp hg).1
  · intro same
    exact ⟨B y * (B x)⁻¹, (exact_field_lift a s Ω n I _ x y).mpr ⟨same, rfl⟩,
      fun g hg => ((exact_field_lift a s Ω n I g x y).mp hg).2⟩

theorem whole_field_stabilizer (g : Five) (x : Field) : Act g x = x ↔ g = 1 := by
  rw [exact_field_lift]
  simp

theorem change_field_composition (g h : Five) (x : Field) : Act (g*h) x = Act g (Act h x) := by
  simp only [changeFieldBasis, change_neutral_basis_composition]

theorem change_field_step (g : Five) (op : RawFieldOperation Ω n) (x : Field) :
    rawFieldExecute a s Ω n I op (Act g x) = (rawFieldExecute a s Ω n I op x).map (Act g) := by
  cases op with
  | gauge _ => rfl
  | legacy _ | compare _ _ | chargeNative _ =>
    simp only [rawFieldExecute, Option.map_map]
    rfl

theorem change_field_word (g : Five) (word : List (RawFieldOperation Ω n)) (x : Field) :
    rawFieldRun a s Ω n I word (Act g x) = (rawFieldRun a s Ω n I word x).map (Act g) := by
  induction word generalizing x with
  | nil => rfl
  | cons op tail ih =>
    simp only [rawFieldRun, change_field_step]
    cases step : rawFieldExecute a s Ω n I op x with
    | none => rfl
    | some y => exact ih y

theorem change_field_first_failure (g : Five) (word : List (RawFieldOperation Ω n)) (x : Field) :
    rawFieldFailure a s Ω n I word (Act g x) = rawFieldFailure a s Ω n I word x := by
  induction word generalizing x with
  | nil => rfl
  | cons op tail ih =>
    simp only [rawFieldFailure, change_field_step]
    cases step : rawFieldExecute a s Ω n I op x with
    | none => rfl
    | some y => exact congrArg (Option.map Nat.succ) (ih y)

theorem current_basis_readback (g : Five) (x : Field) :
    Current (Act g x) = changeNeutralBasis a s Ω n I g (Current x) := rfl

def fieldCoefficients (law : LocalLaw.LocalLawParameters) (x : Field) : ChargedNeutralPacket I :=
  actualNeutralCoefficientPacket a s Ω n I law (Current x)

local notation "Packet" => fieldCoefficients a s Ω n I

theorem actual_field_packet_square (law : LocalLaw.LocalLawParameters) (g : Five) (x : Field) :
    Packet law (Act g x) = g • Packet law x :=
  actual_neutral_packet_basis_square a s Ω n I law g (Current x)

theorem exact_attached_implementer (law : LocalLaw.LocalLawParameters) (g : Five) (x y : Field) :
    (g ∈ SourceQualified.LiftFamily.implementingMaps (Packet law x) (Packet law y) ∧ Act g x = y) ↔
      Normed x = Normed y ∧ g = B y * (B x)⁻¹ := by
  rw [← exact_field_lift]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    change g • Packet law x = Packet law y
    rw [← actual_field_packet_square, h]

open AASCKleinGordon.StructuralSM.SourceOrderMetric AASCKleinGordon.StructuralSM.SourceOrderOriginal
open AASCKleinGordon.StructuralSM.NativeOrderDeformation
open AASC.SMOriginalSpatial145 AASC.SMOriginalBoundaryOccupation158 AASC.SMOriginalJointLedger159
open AASC.SMOriginalLiveOrder160 AASC.SMOriginalFullField161

/-- Both registered programmes on the original cut remain executable after re-expressing
    its retained family basis. The endpoint is the re-expression of the whole attained record. -/
theorem two_site_lifted_runs (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
    (J : Opens CoordinatePoint) (H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint))
    (g : FiveUnitaryCoefficientGroup I) :
    let x := liveRaw a s I z F μ J
    let X := changeFieldBasis a s ⊤ 1 I g (cutSource J (instrumentSource a s I z F μ))
    let Z := changeFieldBasis a s ⊤ 1 I g (fullFinal a s I z F μ J H)
    let m := SSMOriginalSourceConcretePreparedWitness.mode
    rawFieldRun a s ⊤ 1 I ((orderFirst a s ⊤ 1 I x H m 1).map RawFieldOperation.legacy) X = some Z ∧
    rawFieldRun a s ⊤ 1 I ((metricFirst a s ⊤ 1 I x H m 1).map RawFieldOperation.legacy) X = some Z := by
  dsimp only
  have runs := original_full_ordered_runs a s I z F μ J H
  constructor
  · rw [change_field_word, runs.1]
    rfl
  · rw [change_field_word, runs.2]
    rfl

end AASC.SMOriginalSourceLift164

#check AASC.SMOriginalOwnerReadback164.measured_sites_do_not_factor_through_recorded_owner
#print axioms AASC.SMOriginalOwnerReadback164.measured_sites_do_not_factor_through_recorded_owner
#check AASC.SMOriginalEdgeRestriction164.edgeTest
#print axioms AASC.SMOriginalEdgeRestriction164.edgeTest
#check AASC.SMOriginalEdgeRestriction164.edgeAssembly
#print axioms AASC.SMOriginalEdgeRestriction164.edgeAssembly
#check AASC.SMOriginalEdgeRestriction164.edgeFormation
#print axioms AASC.SMOriginalEdgeRestriction164.edgeFormation
#check AASC.SMOriginalEdgeRestriction164.edgeFormation_proper
#print axioms AASC.SMOriginalEdgeRestriction164.edgeFormation_proper
#check AASC.SMOriginalEdgeRestriction164.edgeProbe
#print axioms AASC.SMOriginalEdgeRestriction164.edgeProbe
#check AASC.SMOriginalEdgeRestriction164.edgeProbe_admitted
#print axioms AASC.SMOriginalEdgeRestriction164.edgeProbe_admitted
#check AASC.SMOriginalEdgeRestriction164.prepared_edge_load
#print axioms AASC.SMOriginalEdgeRestriction164.prepared_edge_load
#check AASC.SMOriginalEdgeRestriction164.edgeProgramme
#print axioms AASC.SMOriginalEdgeRestriction164.edgeProgramme
#check AASC.SMOriginalEdgeRestriction164.edgeProgramme_domain
#print axioms AASC.SMOriginalEdgeRestriction164.edgeProgramme_domain
#check AASC.SMOriginalEdgeRestriction164.edgeApplications
#print axioms AASC.SMOriginalEdgeRestriction164.edgeApplications
#check AASC.SMOriginalEdgeRestriction164.edgeOutput
#print axioms AASC.SMOriginalEdgeRestriction164.edgeOutput
#check AASC.SMOriginalEdgeRestriction164.edge_original_read
#print axioms AASC.SMOriginalEdgeRestriction164.edge_original_read
#check AASC.SMOriginalEdgeRestriction164.edge_charge_equality_iff
#print axioms AASC.SMOriginalEdgeRestriction164.edge_charge_equality_iff
#check AASC.SMOriginalEdgeRestriction164.edgeNodes
#print axioms AASC.SMOriginalEdgeRestriction164.edgeNodes
#check AASC.SMOriginalEdgeRestriction164.edge_transport_call
#print axioms AASC.SMOriginalEdgeRestriction164.edge_transport_call
#check AASC.SMOriginalEdgeRestriction164.edgeTransportWalk
#print axioms AASC.SMOriginalEdgeRestriction164.edgeTransportWalk
#check AASC.SMOriginalEdgeRestriction164.includeEdgeWalk
#print axioms AASC.SMOriginalEdgeRestriction164.includeEdgeWalk
#check AASC.SMOriginalEdgeRestriction164.include_actual_transport_walk
#print axioms AASC.SMOriginalEdgeRestriction164.include_actual_transport_walk
#check AASC.SMOriginalSourceLift164.atBasis
#print axioms AASC.SMOriginalSourceLift164.atBasis
#check AASC.SMOriginalSourceLift164.fieldBasis
#print axioms AASC.SMOriginalSourceLift164.fieldBasis
#check AASC.SMOriginalSourceLift164.changeFieldBasis
#print axioms AASC.SMOriginalSourceLift164.changeFieldBasis
#check AASC.SMOriginalSourceLift164.normalizedField
#print axioms AASC.SMOriginalSourceLift164.normalizedField
#check AASC.SMOriginalSourceLift164.read_changed_basis
#print axioms AASC.SMOriginalSourceLift164.read_changed_basis
#check AASC.SMOriginalSourceLift164.original_basis_recovers
#print axioms AASC.SMOriginalSourceLift164.original_basis_recovers
#check AASC.SMOriginalSourceLift164.exact_field_lift
#print axioms AASC.SMOriginalSourceLift164.exact_field_lift
#check AASC.SMOriginalSourceLift164.complete_field_lift_unique
#print axioms AASC.SMOriginalSourceLift164.complete_field_lift_unique
#check AASC.SMOriginalSourceLift164.whole_field_stabilizer
#print axioms AASC.SMOriginalSourceLift164.whole_field_stabilizer
#check AASC.SMOriginalSourceLift164.change_field_composition
#print axioms AASC.SMOriginalSourceLift164.change_field_composition
#check AASC.SMOriginalSourceLift164.change_field_step
#print axioms AASC.SMOriginalSourceLift164.change_field_step
#check AASC.SMOriginalSourceLift164.change_field_word
#print axioms AASC.SMOriginalSourceLift164.change_field_word
#check AASC.SMOriginalSourceLift164.change_field_first_failure
#print axioms AASC.SMOriginalSourceLift164.change_field_first_failure
#check AASC.SMOriginalSourceLift164.current_basis_readback
#print axioms AASC.SMOriginalSourceLift164.current_basis_readback
#check AASC.SMOriginalSourceLift164.fieldCoefficients
#print axioms AASC.SMOriginalSourceLift164.fieldCoefficients
#check AASC.SMOriginalSourceLift164.actual_field_packet_square
#print axioms AASC.SMOriginalSourceLift164.actual_field_packet_square
#check AASC.SMOriginalSourceLift164.exact_attached_implementer
#print axioms AASC.SMOriginalSourceLift164.exact_attached_implementer
#check AASC.SMOriginalSourceLift164.two_site_lifted_runs
#print axioms AASC.SMOriginalSourceLift164.two_site_lifted_runs
