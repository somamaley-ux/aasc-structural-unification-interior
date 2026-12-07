import SSMOriginalAttainment169Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalQuarkBasis170

open AASCKleinGordon AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.GenerationPacket AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open scoped ComplexOrder MatrixOrder

variable (I : Type) [Fintype I] [DecidableEq I]

local notation "Quark" => Flavor.YukawaPair I
local notation "Basis" => Flavor.FlavorGroup I

/-- Each of the original three unitary matrices is conjugated entrywise. -/
def conjugateQuarkBasis (g : Basis) : Basis := (linkedDual g.1, linkedDual g.2.1, linkedDual g.2.2)

theorem conjugate_pair_on_basis (g : Basis) (Y : Quark) :
    conjugateDiracPair (g • Y) = conjugateQuarkBasis I g • conjugateDiracPair Y := by
  have row (L R : unitary (Matrix I I ℂ)) (M : Matrix I I ℂ) :
      TraceSeparation.entryConj ((L : Matrix I I ℂ) * M * star (R : Matrix I I ℂ)) =
        (linkedDual L : Matrix I I ℂ) * TraceSeparation.entryConj M * star (linkedDual R : Matrix I I ℂ) := by
    change _ = TraceSeparation.entryConj (L : Matrix I I ℂ) * TraceSeparation.entryConj M *
      star (TraceSeparation.entryConj (R : Matrix I I ℂ))
    rw [TraceSeparation.entryConj_mul, TraceSeparation.entryConj_mul, GenerationPacket.entryConj_star]
  exact congrArg₂ Flavor.YukawaPair.mk (row g.1 g.2.1 Y.up) (row g.1 g.2.2 Y.down)

/-- Carry the actual witness of the quark orbit equation to the new chart,
    with the same left basis on both rows and their original right bases. -/
theorem transport_quark_witness (g w : Basis) (Y : Quark) (issued : w • Y = conjugateDiracPair Y) :
    ((conjugateQuarkBasis I g * w) * g⁻¹) • (g • Y) = conjugateDiracPair (g • Y) := by
  rw [mul_smul, inv_smul_smul, mul_smul, issued, conjugate_pair_on_basis]

theorem acted_weakCP_iff (g : Basis) (Y : Quark) :
    YukawaWeakCP (g • Y) ↔ YukawaWeakCP Y := by
  have forward (k : Basis) (P : Quark) (cp : YukawaWeakCP P) : YukawaWeakCP (k • P) := by
    obtain ⟨w, issued⟩ := cp
    exact ⟨_, transport_quark_witness I k w P issued⟩
  exact ⟨fun cp => by simpa only [inv_smul_smul] using forward g⁻¹ (g • Y) cp, forward g Y⟩

/-- Auxiliary coefficient representative; the physical history retains its
    original raw phase record, including the ignored diagonal entries. -/
def unitDiagonal (z : EdgePhases I) : EdgePhases I where
  value i j := if i = j then 1 else z.value i j
  unit_norm i j := by
    by_cases same : i = j
    · exact (congrArg norm (if_pos same)).trans norm_one
    · exact (congrArg norm (if_neg same)).trans (z.unit_norm i j)
  reversal i j := by
    by_cases same : i = j
    · subst j
      simp
    · exact (if_neg (Ne.symm same)).trans ((z.reversal i j).trans (congrArg star (if_neg same).symm))

omit [Fintype I] in
theorem unit_diagonal_entry (z : EdgePhases I) (i : I) : (unitDiagonal I z).value i i = 1 := if_pos rfl

omit [Fintype I] in
theorem unit_diagonal_triangle (z : EdgePhases I) {i j k : I} (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    trianglePhase (unitDiagonal I z) i j k = trianglePhase z i j k := by
  simp only [trianglePhase, unitDiagonal, if_neg ij, if_neg jk, if_neg ki]

theorem unit_diagonal_dirac (z : EdgePhases I) : uniformDiracPair (unitDiagonal I z) = uniformDiracPair z := by
  have response : uniformChargedResponse (unitDiagonal I z) = uniformChargedResponse z := by
    apply Matrix.ext
    intro i j
    by_cases same : i = j
    · subst j
      exact (phaseResponse_diag _ separatedDiagonal i).trans (phaseResponse_diag _ separatedDiagonal i).symm
    · exact (phaseResponse_off _ separatedDiagonal same).trans
        ((if_neg same).trans (phaseResponse_off z separatedDiagonal same).symm)
  have down : uniformChargedFactor (unitDiagonal I z) = uniformChargedFactor z :=
    congrArg (fun M : Matrix I I ℂ => CFC.sqrt M) response
  exact congrArg (fun M : Matrix I I ℂ => Flavor.YukawaPair.mk upYukawa M) down

/-- Apply the native simple-anchor stabilizer theorem at its actual normalized
    input and compare the traces formed from three distinct labelled projectors. -/
theorem normalized_distinct_criterion [Nonempty I] (z : EdgePhases I) (diag : ∀ i, z.value i i = 1) :
    YukawaWeakCP (uniformDiracPair z) ↔
      ∀ i j k : I, i ≠ j → j ≠ k → k ≠ i → (trianglePhase z i j k).im = 0 := by
  have conjugateDiag (i : I) : (conjugatePhases z).value i i = 1 := by
    change star (z.value i i) = 1
    rw [diag, star_one]
  rw [uniformDiracPair_weakCP_iff_response, responseWeakCP_iff_vertexGauge z diag,
    vertexGauge_iff_actual_triangle_readouts z (conjugatePhases z) diag conjugateDiag]
  constructor
  · intro traced i j k ij jk ki
    have triangle : trianglePhase z i j k = trianglePhase (conjugatePhases z) i j k :=
      (uniform_triangle_readout z ij jk ki).symm.trans
        ((traced i j k ij jk ki).trans (uniform_triangle_readout (conjugatePhases z) ij jk ki))
    exact Complex.conj_eq_iff_im.mp (triangle.trans (conjugatePhases_triangle z i j k)).symm
  · intro real i j k ij jk ki
    have fixed : star (trianglePhase z i j k) = trianglePhase z i j k :=
      Complex.conj_eq_iff_im.mpr (real i j k ij jk ki)
    exact (uniform_triangle_readout z ij jk ki).trans
      ((fixed.symm.trans (conjugatePhases_triangle z i j k).symm).trans
        (uniform_triangle_readout (conjugatePhases z) ij jk ki).symm)

/-- The empty family has an actual identity witness. On a nonempty family,
    normalization takes place on the coefficient image before the distinct
    triangle criterion is returned to the unmodified labelled phase data. -/
theorem quark_distinct_criterion (g : Basis) (z : EdgePhases I) :
    YukawaWeakCP (g • uniformDiracPair z) ↔
      ∀ i j k : I, i ≠ j → j ≠ k → k ≠ i → (trianglePhase z i j k).im = 0 := by
  rw [acted_weakCP_iff]
  rcases isEmpty_or_nonempty I with empty | occupied
  · letI : IsEmpty I := empty
    have fixed (M : Matrix I I ℂ) : M = TraceSeparation.entryConj M := by
      apply Matrix.ext
      intro i j
      exact isEmptyElim i
    constructor
    · intro _ i
      exact isEmptyElim i
    · intro _
      refine ⟨1, ?_⟩
      rw [one_smul]
      exact congrArg₂ Flavor.YukawaPair.mk (fixed (uniformDiracPair z).up) (fixed (uniformDiracPair z).down)
  · letI : Nonempty I := occupied
    have normalized := normalized_distinct_criterion I (unitDiagonal I z) (unit_diagonal_entry I z)
    rw [unit_diagonal_dirac] at normalized
    constructor
    · intro cp i j k ij jk ki
      rw [← unit_diagonal_triangle I z ij jk ki]
      exact normalized.mp cp i j k ij jk ki
    · intro real
      apply normalized.mpr
      intro i j k ij jk ki
      rw [unit_diagonal_triangle I z ij jk ki]
      exact real i j k ij jk ki

theorem reexpressed_uniform_weakCP_iff (law : LocalLaw.LocalLawParameters) (z : EdgePhases I)
    (μ : {r : ℝ // 0 < r}) (g : FiveUnitaryCoefficientGroup I) :
    YukawaWeakCP (g • uniformWeinbergPacket z μ.val law.higgsV).quark ↔
      ∀ i j k : I, i ≠ j → j ≠ k → k ≠ i → (trianglePhase z i j k).im = 0 :=
  quark_distinct_criterion I g.1 z

end AASC.SMOriginalQuarkBasis170

namespace AASC.SMOriginalTriangle170

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricityOriginalAssembly AASC.KernelReference
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.GradedGauge
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASCKleinGordon.StructuralSM.CustodialFamilyReception
open AASCKleinGordon.StructuralSM.BosonicJet AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open AASC.SMOriginalAttainment169

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.observe a s Ω n I
local notation "Ans" => SSMOriginalCurrentLawQuestions.answers a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Packet" => actualNeutralCoefficientPacket a s Ω n I

/-- The triangle word in the actually displayed quark frame. Its response
    matrix is computed from the down coefficient of the measured packet. -/
def measuredTriangle (F : OriginalFamilyBasis I) (P : ChargedNeutralPacket I) (i j k : I) : ℂ :=
  let Q := fun t : I => Flavor.conjugate F.quarkLeft (lineProjector t)
  let B := P.quark.down * star P.quark.down
  (Q i * B * Q j * B * Q k * B).trace

/-- Each projector used above has its own native family question, in this
    endpoint's stored frame. -/
theorem endpoint_root_projector (law : LocalLaw.LocalLawParameters) (y : Src) (i : I) :
    Read law y (.old (.original (.family (.generator (.quarkProjection (quarkRootEquiv i)))))) =
      .ok (.arrow .quarkLeft .quarkLeft
        (Flavor.conjugate y.original.basis.quarkLeft (lineProjector i))) := by
  let e : OriginalFamilyUse I := .generator (.quarkProjection (quarkRootEquiv i))
  exact (original_family_coordinate_covariance y.original.phases
    (fixedFamilyParameters a s Ω n I law y.original) y.original.basis.familyBasis e).trans (by rfl)

/-- Scalar basis covariance of the actual triangle leaf requires no
    distinctness assumption. -/
theorem endpoint_triangle_trace (law : LocalLaw.LocalLawParameters) (y : Src) (i j k : I) :
    Read law y (.old (.original (.family (.generator (.triangle i j k))))) =
      .ok (.scalar ((lineProjector i * uniformChargedResponse y.original.phases *
        lineProjector j * uniformChargedResponse y.original.phases * lineProjector k *
        uniformChargedResponse y.original.phases).trace)) := by
  exact (original_family_coordinate_covariance y.original.phases
    (fixedFamilyParameters a s Ω n I law y.original) y.original.basis.familyBasis
    (.generator (.triangle i j k))).trans (by rfl)

/-- The registered answer reduces to the oriented phase product on three
    distinct roots of the same reached original source. -/
theorem endpoint_triangle_phase (law : LocalLaw.LocalLawParameters) (y : Src) (i j k : I)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    Read law y (.old (.original (.family (.generator (.triangle i j k))))) =
      .ok (.scalar (trianglePhase y.original.phases i j k)) := by
  exact (endpoint_triangle_trace a s Ω n I law y i j k).trans
    (congrArg (fun c : ℂ => (Except.ok (FamilyValue.scalar c) : FamilyResult I))
      (uniform_triangle_readout y.original.phases hij hjk hki))

/-- On the actual packet, the transported-projector word reads the same
    trace for every choice of labels, including repeated ones. -/
theorem measured_triangle_at_endpoint (law : LocalLaw.LocalLawParameters) (y : Src) (i j k : I) :
    measuredTriangle I y.original.basis (Packet law y.original) i j k =
      (lineProjector i * uniformChargedResponse y.original.phases *
        lineProjector j * uniformChargedResponse y.original.phases * lineProjector k *
        uniformChargedResponse y.original.phases).trace := by
  let F := y.original.basis
  let z := y.original.phases
  let D := (Packet law y.original).quark.down
  have gram : D * star D = Flavor.conjugate F.quarkLeft (uniformChargedResponse z) := by
    change ((F.quarkLeft : Matrix I I ℂ) * uniformChargedFactor z * star (F.downRight : Matrix I I ℂ)) *
      star ((F.quarkLeft : Matrix I I ℂ) * uniformChargedFactor z * star (F.downRight : Matrix I I ℂ)) =
      Flavor.conjugate F.quarkLeft (uniformChargedResponse z)
    rw [actual_presented_yukawa_left_gram, uniformChargedFactor_receipt]
  change (Flavor.conjugate F.quarkLeft (lineProjector i) * (D * star D) *
    Flavor.conjugate F.quarkLeft (lineProjector j) * (D * star D) *
    Flavor.conjugate F.quarkLeft (lineProjector k) * (D * star D)).trace = _
  simp only [gram]
  exact actual_triangle_word_trace F.quarkLeft (lineProjector i)
    (uniformChargedResponse z) (lineProjector j) (lineProjector k)

theorem reached_triangle_phase (law : LocalLaw.LocalLawParameters) (h : Hist) (y : Src)
    (reached : Run h.program h.original = some y) (i j k : I)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    Ans law h (.original (.old (.original (.family (.generator (.triangle i j k)))))) =
      some (.ok (.scalar (trianglePhase y.original.phases i j k))) := by
  calc
    _ = some (Read law y (.old (.original (.family (.generator (.triangle i j k)))))) := by
      rw [SSMOriginalCurrentLawQuestions.actual_question_response_is_partial_endpoint, reached, Option.map_some]
    _ = _ := congrArg some (endpoint_triangle_phase a s Ω n I law y i j k hij hjk hki)

/-- Identify the triangle answer directly with the measured charged
    packet's word at the same original endpoint and in its stored basis. -/
theorem reached_measured_triangle (law : LocalLaw.LocalLawParameters) (h : Hist) (y : Src)
    (reached : Run h.program h.original = some y) (P : ChargedNeutralPacket I)
    (measured : JointAnswers a s Ω n I law h P) (i j k : I) :
    Ans law h (.original (.old (.original (.family (.generator (.triangle i j k)))))) =
      some (.ok (.scalar (measuredTriangle I y.original.basis P i j k))) := by
  have packet := (joint_answers_iff_endpoint a s Ω n I law h y reached P).mp measured
  have trace := (congrArg (fun p => measuredTriangle I y.original.basis p i j k) packet).trans
    (measured_triangle_at_endpoint a s Ω n I law y i j k)
  calc
    _ = some (Read law y (.old (.original (.family (.generator (.triangle i j k)))))) := by
      rw [SSMOriginalCurrentLawQuestions.actual_question_response_is_partial_endpoint, reached, Option.map_some]
    _ = _ := congrArg some ((endpoint_triangle_trace a s Ω n I law y i j k).trans
      (congrArg (fun c : ℂ => (Except.ok (FamilyValue.scalar c) : FamilyResult I)) trace.symm))

theorem reached_joint_triangle (law : LocalLaw.LocalLawParameters) (h : Hist) (y : Src)
    (reached : Run h.program h.original = some y) (P : ChargedNeutralPacket I)
    (measured : JointAnswers a s Ω n I law h P) (i j k : I)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    Ans law h (.original .chargedPolynomial) = some (Read law y .chargedPolynomial) ∧
    P = Packet law y.original ∧
    Ans law h (.original (.old (.original .weinberg))) = some P.lepton.val.neutral ∧
    Ans law h (.original (.old (.original (.family (.generator (.triangle i j k)))))) =
      some (.ok (.scalar (trianglePhase y.original.phases i j k))) := by
  exact ⟨(joint_registrations_at_endpoint a s Ω n I law h y reached).1,
    (joint_answers_iff_endpoint a s Ω n I law h y reached P).mp measured, measured.2,
    reached_triangle_phase a s Ω n I law h y reached i j k hij hjk hki⟩

end AASC.SMOriginalTriangle170

namespace AASC.SMOriginalWeakCPPreparations170

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration AASCMetricityOriginalAssembly
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.PhysicalOperative AASCKleinGordon.StructuralSM.BosonicJet
open AASC.SMOriginalAttainment169 AASC.SMOriginalMetricRange169
open AASC.SMOriginalTriangle170 AASC.SMOriginalQuarkBasis170
open SSMOriginalCurrentLawCanonical
open scoped ComplexOrder MatrixOrder

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Ans" => SSMOriginalCurrentLawQuestions.answers a s Ω n I
local notation "FirstFail" => SSMOriginalCurrentLawCanonical.historyFirstFailure a s Ω n I

omit [Fintype I] in
/-- For the original single-edge family a real edge weight makes every triangle real. -/
theorem real_edge_all_triangles (i j : I) (hij : i ≠ j) (w : ℂ) (hw : ‖w‖ = 1)
    (realWeight : w.im = 0) (u v t : I) :
    (trianglePhase (singleEdgePhases i j hij w hw) u v t).im = 0 := by
  let z := singleEdgePhases i j hij w hw
  have edgeReal (b c : I) : (z.value b c).im = 0 := by
    change (if b = i ∧ c = j then w else if b = j ∧ c = i then star w else 1).im = 0
    by_cases f : b = i ∧ c = j
    · simpa only [if_pos f] using realWeight
    · rw [if_neg f]
      by_cases r : b = j ∧ c = i
      · rw [if_pos r, Complex.star_def, Complex.conj_im, realWeight, neg_zero]
      · simpa only [if_neg r] using Complex.one_im
  change ((z.value u v * z.value v t) * z.value t u).im = 0
  simp only [Complex.mul_im, edgeReal, mul_zero, zero_mul, add_zero]

/-- The measured one-edge family has a distinguished distinct triple. Its reality
    decides the original three-unitary orbit condition in every stored family basis. -/
theorem single_edge_weakCP_iff (law : LocalLaw.LocalLawParameters) (i j k : I)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (w : ℂ) (hw : ‖w‖ = 1)
    (μ : {r : ℝ // 0 < r}) (g : FiveUnitaryCoefficientGroup I) :
    YukawaWeakCP (g • uniformWeinbergPacket (singleEdgePhases i j hij w hw) μ.val law.higgsV).quark
      ↔ w.im = 0 := by
  rw [reexpressed_uniform_weakCP_iff I law (singleEdgePhases i j hij w hw) μ g]
  constructor
  · intro allReal
    have atTriangle := allReal i j k hij hjk hki
    have weight : trianglePhase (singleEdgePhases i j hij w hw) i j k = w :=
      singleEdgePhases_triangle i j k hij hjk hki w hw
    exact (congrArg Complex.im weight).symm.trans atTriangle
  · intro realWeight u v t _ _ _
    exact real_edge_all_triangles I i j hij w hw realWeight u v t

def testedHistory (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p)
    (H : FormedHiggsAt p) (target : AdmittedMetricTarget Ω) (z : EdgePhases I)
    (μ : {r : ℝ // 0 < r}) (g : FiveUnitaryCoefficientGroup I) : Hist :=
  let base := preparedHistory a s Ω n I z (originalFamilyBasisOfFive g) μ p hp A H
  let raw := neutralToRaw a s Ω n I base.original.original
  SSMOriginalCurrentLawSource.append a s Ω n I base
    [.varyMetric (metricJump a s Ω n I raw target)]

/-- The history, retained target and endpoint, decoded packet, and registered scalar together. -/
def MeasuredAt (law : LocalLaw.LocalLawParameters) (h : Hist) (p : CoordinatePoint)
    (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p) (target : AdmittedMetricTarget Ω)
    (P : ChargedNeutralPacket I) (i j k : I) (w : ℂ) : Prop :=
  ∃ y : Src, Run h.program h.original = some y ∧ FirstFail h = none ∧
    constructedLicensing (task a s Ω n I law) h (some (originalEHActMetric target.val)) ∧
    y.original.old.data.metric = target ∧ y.point = p ∧ HEq y.inDomain hp ∧
    HEq y.connection A ∧ HEq y.higgs H ∧ JointAnswers a s Ω n I law h P ∧
    Ans law h (.original (.old (.original (.family (.generator (.triangle i j k)))))) =
      some (.ok (.scalar w))

theorem licensed_single_edge_measurement (law : LocalLaw.LocalLawParameters)
    (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
    (target : AdmittedMetricTarget Ω) (μ : {r : ℝ // 0 < r}) (g : FiveUnitaryCoefficientGroup I)
    (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (w : ℂ) (hw : ‖w‖ = 1) :
    let z := singleEdgePhases i j hij w hw
    let P := g • uniformWeinbergPacket z μ.val law.higgsV
    let h := testedHistory a s Ω n I p hp A H target z μ g
    MeasuredAt a s Ω n I law h p hp A H target P i j k w ∧ (YukawaWeakCP P.quark ↔ w.im = 0) := by
  intro z P h
  let base := preparedHistory a s Ω n I z (originalFamilyBasisOfFive g) μ p hp A H
  let y := metricEndpoint a s Ω n I base.original target
  obtain ⟨reached, noFailure, licensed, sameTarget, answers⟩ :=
    prepared_target_history a s Ω n I law p hp A H target z μ g
  refine ⟨⟨y, reached, noFailure, licensed, sameTarget, rfl, HEq.rfl, HEq.rfl, HEq.rfl, answers, ?_⟩,
    single_edge_weakCP_iff I law i j k hij hjk hki w hw μ g⟩
  have read := reached_triangle_phase a s Ω n I law h y reached i j k hij hjk hki
  have weight : trianglePhase y.original.phases i j k = w :=
    singleEdgePhases_triangle i j k hij hjk hki w hw
  rw [weight] at read
  exact read

/-- Original source nondegeneracy at the phases used in these licensed preparations. -/
theorem source_spectra (z : EdgePhases I) :
    Function.Injective (upEigenvalue (I := I)) ∧ (uniformChargedResponse z).PosDef ∧
      Function.Injective (phaseResponse_isHermitian z (separatedDiagonal (I := I))).eigenvalues :=
  ⟨upEigenvalue_injective, uniformChargedResponse_posDef z, uniformChargedResponse_simpleSpectrum z⟩

/-- On three labelled generations there are only two orientations of a distinct triangle. -/
theorem three_triangles_real_iff (z : EdgePhases (Fin 3)) :
    (∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i → (trianglePhase z i j k).im = 0) ↔
      (trianglePhase z 0 1 2).im = 0 := by
  constructor
  · intro allReal
    exact allReal 0 1 2 (by decide) (by decide) (by decide)
  · intro anchor
    have rotate (i j k : Fin 3) : trianglePhase z j k i = trianglePhase z i j k := by
      unfold trianglePhase
      ring
    have reverse : trianglePhase z 0 2 1 = star (trianglePhase z 0 1 2) := by
      unfold trianglePhase
      rw [z.reversal 2 0, z.reversal 1 2, z.reversal 0 1]
      simp only [StarMul.star_mul]
      ring
    have fromRotate (i j k : Fin 3) (h : (trianglePhase z i j k).im = 0) :
        (trianglePhase z j k i).im = 0 := (congrArg Complex.im (rotate i j k)).trans h
    have back : (trianglePhase z 0 2 1).im = 0 := by
      rw [reverse, Complex.star_def, Complex.conj_im, anchor, neg_zero]
    have h120 := fromRotate 0 1 2 anchor
    have h201 := fromRotate 1 2 0 h120
    have h210 := fromRotate 0 2 1 back
    have h102 := fromRotate 2 1 0 h210
    intro i j k hij hjk hki
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact (hij rfl).elim | exact (hjk rfl).elim | exact (hki rfl).elim |
        exact anchor | exact back | exact h120 | exact h201 | exact h210 | exact h102

/-- For an arbitrary reached three-generation packet in this source, the returned scalar
    at (0,1,2) decides weak CP in every original family basis. -/
theorem measured_three_weakCP_iff_real (law : LocalLaw.LocalLawParameters)
    (h : SSMOriginalCurrentLawSource.History a s Ω n (Fin 3))
    (y : SSMOriginalCurrentLawSource.Source a s Ω n (Fin 3))
    (reached : SSMOriginalCurrentLawSource.run a s Ω n (Fin 3) h.program h.original = some y)
    (P : ChargedNeutralPacket (Fin 3)) (joint : JointAnswers a s Ω n (Fin 3) law h P)
    (w : ℂ) (returned : SSMOriginalCurrentLawQuestions.answers a s Ω n (Fin 3) law h
      (.original (.old (.original (.family (.generator (.triangle 0 1 2)))))) = some (.ok (.scalar w))) :
    YukawaWeakCP P.quark ↔ w.im = 0 := by
  have registered := reached_triangle_phase a s Ω n (Fin 3) law h y reached
    0 1 2 (by decide) (by decide) (by decide)
  have weight : trianglePhase y.original.phases 0 1 2 = w :=
    FamilyValue.scalar.inj (Except.ok.inj (Option.some.inj (registered.symm.trans returned)))
  have packet := ((joint_answers_iff_endpoint a s Ω n (Fin 3) law h y reached P).mp joint).trans
    (endpoint_uniform_packet a s Ω n (Fin 3) law y)
  rw [packet, reexpressed_uniform_weakCP_iff (Fin 3) law y.original.phases y.original.massScale
    (basisFive (Fin 3) y.original.basis), three_triangles_real_iff, weight]

/-- Two concrete three-generation preparations on the same marked fields, raw metric,
    positive mass and stored basis, with opposite results for the quark orbit condition. -/
theorem imaginary_and_real_preparations (law : LocalLaw.LocalLawParameters)
    (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
    (target : AdmittedMetricTarget Ω) (μ : {r : ℝ // 0 < r}) (g : FiveUnitaryCoefficientGroup (Fin 3)) :
    let zI := singleEdgePhases (0 : Fin 3) 1 (by decide) Complex.I Complex.norm_I
    let zR := singleEdgePhases (0 : Fin 3) 1 (by decide) (1 : ℂ) (by simp)
    let PI := g • uniformWeinbergPacket zI μ.val law.higgsV
    let PR := g • uniformWeinbergPacket zR μ.val law.higgsV
    let hI := testedHistory a s Ω n (Fin 3) p hp A H target zI μ g
    let hR := testedHistory a s Ω n (Fin 3) p hp A H target zR μ g
    MeasuredAt a s Ω n (Fin 3) law hI p hp A H target PI 0 1 2 Complex.I ∧
      MeasuredAt a s Ω n (Fin 3) law hR p hp A H target PR 0 1 2 1 ∧
      ¬YukawaWeakCP PI.quark ∧ YukawaWeakCP PR.quark := by
  intro zI zR PI PR hI hR
  obtain ⟨measI, weakI⟩ := licensed_single_edge_measurement a s Ω n (Fin 3) law p hp A H target μ g
    0 1 2 (by decide) (by decide) (by decide) Complex.I Complex.norm_I
  obtain ⟨measR, weakR⟩ := licensed_single_edge_measurement a s Ω n (Fin 3) law p hp A H target μ g
    0 1 2 (by decide) (by decide) (by decide) 1 (by simp)
  exact ⟨measI, measR, fun cp => one_ne_zero ((show Complex.I.im = 0 from weakI.mp cp)),
    weakR.mpr Complex.one_im⟩

theorem first_failure_blocks_triangle (law : LocalLaw.LocalLawParameters) (h : Hist)
    (q : ℕ) (failed : FirstFail h = some q) (suffix : SSMOriginalCurrentLawSource.Word Ω n)
    (m : Option MetricField) (i j k : I) :
    let extended := SSMOriginalCurrentLawSource.append a s Ω n I h suffix
    FirstFail extended = some q ∧
      Ans law extended (.original (.old (.original (.family (.generator (.triangle i j k)))))) = none ∧
      Ans law extended (.original .chargedPolynomial) = none ∧
      Ans law extended (.original (.old (.original .weinberg))) = none ∧
      ¬constructedLicensing (task a s Ω n I law) extended m := by
  intro extended
  obtain ⟨kept, charged, neutral, _, unlicensed⟩ :=
    first_failure_excludes_joint_measurement a s Ω n I law h q failed suffix m
  refine ⟨kept, ?_, charged, neutral, unlicensed⟩
  have stopped : Run extended.program extended.original = none := by
    cases reached : Run extended.program extended.original with
    | none => rfl
    | some y =>
      have ok : FirstFail extended = none :=
        (SSMOriginalCurrentLawSource.actual_no_failure_iff_endpoint a s Ω n I _ _).mpr ⟨y,reached⟩
      have impossible : (some q : Option ℕ) = none := kept.symm.trans ok
      cases impossible
  simp only [SSMOriginalCurrentLawQuestions.answers, stopped, Option.map_none]

end AASC.SMOriginalWeakCPPreparations170

#check AASC.SMOriginalQuarkBasis170.conjugateQuarkBasis
#print axioms AASC.SMOriginalQuarkBasis170.conjugateQuarkBasis
#check AASC.SMOriginalQuarkBasis170.conjugate_pair_on_basis
#print axioms AASC.SMOriginalQuarkBasis170.conjugate_pair_on_basis
#check AASC.SMOriginalQuarkBasis170.transport_quark_witness
#print axioms AASC.SMOriginalQuarkBasis170.transport_quark_witness
#check AASC.SMOriginalQuarkBasis170.acted_weakCP_iff
#print axioms AASC.SMOriginalQuarkBasis170.acted_weakCP_iff
#check AASC.SMOriginalQuarkBasis170.unitDiagonal
#print axioms AASC.SMOriginalQuarkBasis170.unitDiagonal
#check AASC.SMOriginalQuarkBasis170.unit_diagonal_entry
#print axioms AASC.SMOriginalQuarkBasis170.unit_diagonal_entry
#check AASC.SMOriginalQuarkBasis170.unit_diagonal_triangle
#print axioms AASC.SMOriginalQuarkBasis170.unit_diagonal_triangle
#check AASC.SMOriginalQuarkBasis170.unit_diagonal_dirac
#print axioms AASC.SMOriginalQuarkBasis170.unit_diagonal_dirac
#check AASC.SMOriginalQuarkBasis170.normalized_distinct_criterion
#print axioms AASC.SMOriginalQuarkBasis170.normalized_distinct_criterion
#check AASC.SMOriginalQuarkBasis170.quark_distinct_criterion
#print axioms AASC.SMOriginalQuarkBasis170.quark_distinct_criterion
#check AASC.SMOriginalQuarkBasis170.reexpressed_uniform_weakCP_iff
#print axioms AASC.SMOriginalQuarkBasis170.reexpressed_uniform_weakCP_iff
#check AASC.SMOriginalTriangle170.measuredTriangle
#print axioms AASC.SMOriginalTriangle170.measuredTriangle
#check AASC.SMOriginalTriangle170.endpoint_root_projector
#print axioms AASC.SMOriginalTriangle170.endpoint_root_projector
#check AASC.SMOriginalTriangle170.endpoint_triangle_trace
#print axioms AASC.SMOriginalTriangle170.endpoint_triangle_trace
#check AASC.SMOriginalTriangle170.endpoint_triangle_phase
#print axioms AASC.SMOriginalTriangle170.endpoint_triangle_phase
#check AASC.SMOriginalTriangle170.measured_triangle_at_endpoint
#print axioms AASC.SMOriginalTriangle170.measured_triangle_at_endpoint
#check AASC.SMOriginalTriangle170.reached_triangle_phase
#print axioms AASC.SMOriginalTriangle170.reached_triangle_phase
#check AASC.SMOriginalTriangle170.reached_measured_triangle
#print axioms AASC.SMOriginalTriangle170.reached_measured_triangle
#check AASC.SMOriginalTriangle170.reached_joint_triangle
#print axioms AASC.SMOriginalTriangle170.reached_joint_triangle
#check AASC.SMOriginalWeakCPPreparations170.real_edge_all_triangles
#print axioms AASC.SMOriginalWeakCPPreparations170.real_edge_all_triangles
#check AASC.SMOriginalWeakCPPreparations170.single_edge_weakCP_iff
#print axioms AASC.SMOriginalWeakCPPreparations170.single_edge_weakCP_iff
#check AASC.SMOriginalWeakCPPreparations170.testedHistory
#print axioms AASC.SMOriginalWeakCPPreparations170.testedHistory
#check AASC.SMOriginalWeakCPPreparations170.MeasuredAt
#print axioms AASC.SMOriginalWeakCPPreparations170.MeasuredAt
#check AASC.SMOriginalWeakCPPreparations170.licensed_single_edge_measurement
#print axioms AASC.SMOriginalWeakCPPreparations170.licensed_single_edge_measurement
#check AASC.SMOriginalWeakCPPreparations170.source_spectra
#print axioms AASC.SMOriginalWeakCPPreparations170.source_spectra
#check AASC.SMOriginalWeakCPPreparations170.three_triangles_real_iff
#print axioms AASC.SMOriginalWeakCPPreparations170.three_triangles_real_iff
#check AASC.SMOriginalWeakCPPreparations170.measured_three_weakCP_iff_real
#print axioms AASC.SMOriginalWeakCPPreparations170.measured_three_weakCP_iff_real
#check AASC.SMOriginalWeakCPPreparations170.imaginary_and_real_preparations
#print axioms AASC.SMOriginalWeakCPPreparations170.imaginary_and_real_preparations
#check AASC.SMOriginalWeakCPPreparations170.first_failure_blocks_triangle
#print axioms AASC.SMOriginalWeakCPPreparations170.first_failure_blocks_triangle
