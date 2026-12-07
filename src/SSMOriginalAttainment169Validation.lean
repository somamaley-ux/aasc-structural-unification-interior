import SSMOriginalCommon168Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalAttainment169

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricityOriginalAssembly AASC.KernelReference
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.GradedGauge
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASCKleinGordon.StructuralSM.CustodialFamilyReception
open AASCKleinGordon.StructuralSM.BosonicJet AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open SSMOriginalCurrentLawCanonical

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Ans" => SSMOriginalCurrentLawQuestions.answers a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.observe a s Ω n I
local notation "Packet" => actualNeutralCoefficientPacket a s Ω n I

def chargedPart (P : ChargedNeutralPacket I) : ChargedSM.YukawaParameters I where
  up := P.quark.up
  down := P.quark.down
  chargedLepton := P.lepton.val.charged

/-- Both optional registered answers must succeed on this one original history. -/
def JointAnswers (law : LocalLaw.LocalLawParameters) (h : Hist) (P : ChargedNeutralPacket I) : Prop :=
  (Ans law h (.original .chargedPolynomial)).map (physicalDiracCoefficients I) =
      some (chargedPart I P) ∧
    Ans law h (.original (.old (.original .weinberg))) = some P.lepton.val.neutral

def AttainedAt (law : LocalLaw.LocalLawParameters) (p : CoordinatePoint) (hp : p ∈ Ω)
    (A : FormedConnectionAt p) (H : FormedHiggsAt p) (P : ChargedNeutralPacket I) : Prop :=
  ∃ (h : Hist) (metric : Option MetricField) (y : Src),
    constructedLicensing (task a s Ω n I law) h metric ∧
    Run h.program h.original = some y ∧
    metric = some (currentMetric a s Ω n I (neutralToRaw a s Ω n I y.original)) ∧
    y.point = p ∧ HEq y.inDomain hp ∧ HEq y.connection A ∧ HEq y.higgs H ∧
    JointAnswers a s Ω n I law h P

/-- One phase assignment, one positive mass scale, and one linked basis
    jointly supply all four coefficient matrices at the original Higgs vacuum. -/
def UniformImage (law : LocalLaw.LocalLawParameters) (P : ChargedNeutralPacket I) : Prop :=
  ∃ (z : EdgePhases I) (μ : {r : ℝ // 0 < r}) (g : Five),
    P = g • uniformWeinbergPacket z μ.val law.higgsV

/-- Retain the original full polynomial response as well as its typed
    three-matrix readback and the simultaneous Weinberg response. -/
theorem joint_registrations_at_endpoint (law : LocalLaw.LocalLawParameters) (h : Hist) (y : Src)
    (reached : Run h.program h.original = some y) :
    Ans law h (.original .chargedPolynomial) = some (Read law y .chargedPolynomial) ∧
      JointAnswers a s Ω n I law h (Packet law y.original) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [SSMOriginalCurrentLawQuestions.actual_question_response_is_partial_endpoint, reached,
      Option.map_some]
  · change (Ans law h (.original .chargedPolynomial)).map (physicalDiracCoefficients I) =
      some (representedChargedParameters a s Ω n I y.original)
    exact (SSMOriginalCurrentLawQuestions.actual_charged_coefficient_recovery_after_every_partial_program
      a s Ω n I law h).trans (by rw [reached, Option.map_some])
  · change (Run h.program h.original).map
        (fun t => sourceWeinberg a s Ω n I law t.original) = some (sourceWeinberg a s Ω n I law y.original)
    rw [reached, Option.map_some]

/-- The two registered answers identify the complete symmetric packet at this
    reached source. The proof reads each matrix from its own native slot. -/
theorem joint_answers_iff_endpoint (law : LocalLaw.LocalLawParameters) (h : Hist) (y : Src)
    (reached : Run h.program h.original = some y) (P : ChargedNeutralPacket I) :
    JointAnswers a s Ω n I law h P ↔ P = Packet law y.original := by
  have actual := (joint_registrations_at_endpoint a s Ω n I law h y reached).2
  constructor
  · intro observed
    have charged : chargedPart I P = chargedPart I (Packet law y.original) :=
      Option.some.inj (observed.1.symm.trans actual.1)
    have neutral : P.lepton.val.neutral = (Packet law y.original).lepton.val.neutral :=
      Option.some.inj (observed.2.symm.trans actual.2)
    apply ChargedNeutralPacket.ext
    · exact congrArg (fun Y : ChargedSM.YukawaParameters I => (⟨Y.up, Y.down⟩ : Flavor.YukawaPair I)) charged
    · apply Subtype.ext
      apply MajoranaPair.ext
      · exact congrArg ChargedSM.YukawaParameters.chargedLepton charged
      · exact neutral
  · rintro rfl
    exact actual

theorem endpoint_uniform_packet (law : LocalLaw.LocalLawParameters) (y : Src) :
    Packet law y.original = basisFive I y.original.basis •
      uniformWeinbergPacket y.original.phases y.original.massScale.val law.higgsV :=
  AASC.SMOriginalLicensedStabilizer165.field_packet_is_reexpressed_uniform a s Ω n I law
    (AASC.SMOriginalCurrentLicense165.preField a s Ω n I y)

theorem prepared_endpoint_packet (law : LocalLaw.LocalLawParameters) (p : CoordinatePoint)
    (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
    (z : EdgePhases I) (μ : {r : ℝ // 0 < r}) (g : Five) :
    let h := preparedHistory a s Ω n I z (originalFamilyBasisOfFive g) μ p hp A H
    Packet law h.original.original = g • uniformWeinbergPacket z μ.val law.higgsV := by
  intro h
  have formed := endpoint_uniform_packet a s Ω n I law h.original
  change Packet law h.original.original = basisFive I (originalFamilyBasisOfFive g) •
    uniformWeinbergPacket z μ.val law.higgsV at formed
  rw [five_basis_roundtrip] at formed
  exact formed

/-- The preparation's own licence, descriptor, endpoint and both registered
    answers realize every member of the displayed parameterized image. -/
theorem prepared_joint_realizes (law : LocalLaw.LocalLawParameters) (p : CoordinatePoint)
    (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
    (z : EdgePhases I) (μ : {r : ℝ // 0 < r}) (g : Five) :
    let h := preparedHistory a s Ω n I z (originalFamilyBasisOfFive g) μ p hp A H
    let metric := actualMetric a s Ω n I h
    constructedLicensing (task a s Ω n I law) h metric ∧
      Run h.program h.original = some h.original ∧
      metric = some (currentMetric a s Ω n I (neutralToRaw a s Ω n I h.original.original)) ∧
      JointAnswers a s Ω n I law h (g • uniformWeinbergPacket z μ.val law.higgsV) := by
  intro h metric
  have reached : Run h.program h.original = some h.original := rfl
  refine ⟨actual_prepared_current_law_is_canonically_licensed a s Ω n I law
    z (originalFamilyBasisOfFive g) μ p hp A H, reached, rfl, ?_⟩
  apply (joint_answers_iff_endpoint a s Ω n I law h h.original reached _).mpr
  exact (prepared_endpoint_packet a s Ω n I law p hp A H z μ g).symm

theorem attained_iff_uniform (law : LocalLaw.LocalLawParameters) (p : CoordinatePoint)
    (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p) (P : ChargedNeutralPacket I) :
    AttainedAt a s Ω n I law p hp A H P ↔ UniformImage I law P := by
  constructor
  · rintro ⟨h, _, y, _, reached, _, _, _, _, _, observed⟩
    exact ⟨y.original.phases, y.original.massScale, basisFive I y.original.basis,
      ((joint_answers_iff_endpoint a s Ω n I law h y reached P).mp observed).trans
        (endpoint_uniform_packet a s Ω n I law y)⟩
  · rintro ⟨z, μ, g, rfl⟩
    let h := preparedHistory a s Ω n I z (originalFamilyBasisOfFive g) μ p hp A H
    obtain ⟨licence, reached, descriptor, observed⟩ :=
      prepared_joint_realizes a s Ω n I law p hp A H z μ g
    exact ⟨h, actualMetric a s Ω n I h, h.original, licence, reached, descriptor,
      rfl, HEq.rfl, HEq.rfl, HEq.rfl, observed⟩

end AASC.SMOriginalAttainment169

namespace AASC.SMOriginalMetricRange169

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration AASCMetricityOriginalAssembly
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.PhysicalOperative AASCKleinGordon.StructuralSM.BosonicJet
open SSMOriginalCurrentLawCanonical AASC.SMOriginalAttainment169

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Raw" => neutralToRaw a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Step" => SSMOriginalCurrentLawSource.execute a s Ω n I
local notation "Jump" => metricJump a s Ω n I
local notation "Packet" => actualNeutralCoefficientPacket a s Ω n I
local notation "FirstFail" => SSMOriginalCurrentLawCanonical.historyFirstFailure a s Ω n I
local notation "Ans" => SSMOriginalCurrentLawQuestions.answers a s Ω n I

/-- Lift the original raw retarget through the original neutral and formed-field constructors. -/
def metricEndpoint (x : Src) (target : AdmittedMetricTarget Ω) : Src :=
  {x with original := {x.original with old := (retarget a s Ω n I (Raw x.original) target).old}}

theorem targeted_step (x : Src) (target : AdmittedMetricTarget Ω) :
    Step (.varyMetric (Jump (Raw x.original) target)) x = some (metricEndpoint a s Ω n I x target) := by
  exact congrArg (fun q : Option (RawDiagramSource a s Ω n I) =>
    (q.map (fun raw => {x.original with native := raw.native, old := raw.old})).map
      (SSMOriginalCurrentLawSource.replaceOriginal a s Ω n I x))
    (actual_metric_target_step a s Ω n I (Raw x.original) target)

theorem target_preserves_fields_and_packet (law : LocalLaw.LocalLawParameters) (x : Src)
    (target : AdmittedMetricTarget Ω) :
    let y := metricEndpoint a s Ω n I x target
    y.point = x.point ∧ HEq y.inDomain x.inDomain ∧ HEq y.connection x.connection ∧
      HEq y.higgs x.higgs ∧ y.original.native = x.original.native ∧
      y.original.old.data.metric = target ∧ Packet law y.original = Packet law x.original := by
  exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, rfl, rfl⟩

/-- Both registrations, with the actual target operand retained before its interpretation as a metric. -/
def AttainedAtMetric (law : LocalLaw.LocalLawParameters) (p : CoordinatePoint) (hp : p ∈ Ω)
    (A : FormedConnectionAt p) (H : FormedHiggsAt p) (target : AdmittedMetricTarget Ω)
    (P : ChargedNeutralPacket I) : Prop :=
  ∃ (h : Hist) (y : Src),
    constructedLicensing (task a s Ω n I law) h (some (originalEHActMetric target.val)) ∧
    Run h.program h.original = some y ∧ y.original.old.data.metric = target ∧
    y.point = p ∧ HEq y.inDomain hp ∧ HEq y.connection A ∧ HEq y.higgs H ∧
    JointAnswers a s Ω n I law h P

/-- Append the source's metric jump to its original preparation and check the new canonical licence. -/
theorem prepared_target_history (law : LocalLaw.LocalLawParameters) (p : CoordinatePoint)
    (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p) (target : AdmittedMetricTarget Ω)
    (z : EdgePhases I) (μ : {r : ℝ // 0 < r}) (g : FiveUnitaryCoefficientGroup I) :
    let base := preparedHistory a s Ω n I z (originalFamilyBasisOfFive g) μ p hp A H
    let h := SSMOriginalCurrentLawSource.append a s Ω n I base
      [.varyMetric (Jump (Raw base.original.original) target)]
    let y := metricEndpoint a s Ω n I base.original target
    Run h.program h.original = some y ∧ FirstFail h = none ∧
      constructedLicensing (task a s Ω n I law) h (some (originalEHActMetric target.val)) ∧
      y.original.old.data.metric = target ∧ JointAnswers a s Ω n I law h
        (g • uniformWeinbergPacket z μ.val law.higgsV) := by
  intro base h y
  have reached : Run h.program h.original = some y := by
    exact congrArg (fun q : Option Src => q.bind (Run []))
      (targeted_step a s Ω n I base.original target)
  have noFailure : FirstFail h = none :=
    (SSMOriginalCurrentLawSource.actual_no_failure_iff_endpoint a s Ω n I _ _).mpr ⟨y, reached⟩
  have gate := (actual_prepared_current_law_gate a s Ω n I z (originalFamilyBasisOfFive g)
    μ p hp A H).1
  have descriptor : actualMetric a s Ω n I h = some (originalEHActMetric target.val) := by
    exact congrArg (fun q : Option Src => q.map (fun t => currentMetric a s Ω n I (Raw t.original))) reached
  refine ⟨reached, noFailure, ?_, rfl, ?_⟩
  · apply (canonical_license_exact_original_metric_projection a s Ω n I law h _).mpr
    exact ⟨⟨gate, noFailure⟩, descriptor.symm⟩
  · apply (joint_answers_iff_endpoint a s Ω n I law h y reached _).mpr
    exact (prepared_endpoint_packet a s Ω n I law p hp A H z μ g).symm

theorem attained_at_metric_iff_uniform (law : LocalLaw.LocalLawParameters) (p : CoordinatePoint)
    (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p) (target : AdmittedMetricTarget Ω)
    (P : ChargedNeutralPacket I) :
    AttainedAtMetric a s Ω n I law p hp A H target P ↔ UniformImage I law P := by
  constructor
  · rintro ⟨h, y, _, reached, _, _, _, _, _, answers⟩
    exact ⟨y.original.phases, y.original.massScale, basisFive I y.original.basis,
      ((joint_answers_iff_endpoint a s Ω n I law h y reached P).mp answers).trans
        (endpoint_uniform_packet a s Ω n I law y)⟩
  · rintro ⟨z, μ, g, rfl⟩
    obtain ⟨reached, _, licensed, same, observed⟩ :=
      prepared_target_history a s Ω n I law p hp A H target z μ g
    exact ⟨_, _, licensed, reached, same, rfl, HEq.rfl, HEq.rfl, HEq.rfl, observed⟩

theorem first_failure_excludes_joint_measurement (law : LocalLaw.LocalLawParameters) (h : Hist)
    (j : ℕ) (failed : FirstFail h = some j) (suffix : SSMOriginalCurrentLawSource.Word Ω n)
    (m : Option MetricField) :
    let k := SSMOriginalCurrentLawSource.append a s Ω n I h suffix
    FirstFail k = some j ∧ Ans law k (.original .chargedPolynomial) = none ∧
      Ans law k (.original (.old (.original .weinberg))) = none ∧
      (∀ P : ChargedNeutralPacket I, ¬JointAnswers a s Ω n I law k P) ∧
      ¬constructedLicensing (task a s Ω n I law) k m := by
  intro k
  have retained : FirstFail k = some j :=
    (SSMOriginalCurrentLawSource.actual_failed_occurrence_is_not_relicensed a s Ω n I h j failed suffix).1
  have stopped : Run k.program k.original = none := by
    cases found : Run k.program k.original with
    | none => rfl
    | some y =>
      have ok : FirstFail k = none :=
        (SSMOriginalCurrentLawSource.actual_no_failure_iff_endpoint a s Ω n I _ _).mpr ⟨y, found⟩
      have impossible : (some j : Option ℕ) = none := retained.symm.trans ok
      cases impossible
  have noNeutral : Ans law k (.original (.old (.original .weinberg))) = none := by
    simp only [SSMOriginalCurrentLawQuestions.answers, stopped, Option.map_none]
  refine ⟨retained, ?_, noNeutral, ?_,
    failed_mixed_occurrence_has_no_metric_license a s Ω n I law h j failed suffix m⟩
  · simp only [SSMOriginalCurrentLawQuestions.answers, stopped, Option.map_none]
  · intro P issued
    have impossible := noNeutral.symm.trans issued.2
    cases impossible

end AASC.SMOriginalMetricRange169

namespace AASC.SMOriginalOrbit169

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer AASCKleinGordon.StructuralSM.BosonicJet
open AASC.SMOriginalAttainment169
open scoped ComplexOrder MatrixOrder

variable (I : Type) [Fintype I] [DecidableEq I]

local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Packet" => ChargedNeutralPacket I
local notation "Scale" => {r : ℝ // 0 < r}

/-- Rank restrictions on the four matrices in one original presentation;
    the lepton-left basis supplies both its charged row and the dual neutral row. -/
theorem four_units (law : LocalLaw.LocalLawParameters) (z : EdgePhases I) (μ : Scale) (g : Five) :
    let P := g • uniformWeinbergPacket z μ.val law.higgsV
    IsUnit P.quark.up ∧ IsUnit P.quark.down ∧ IsUnit P.lepton.val.charged ∧ IsUnit P.lepton.val.neutral := by
  intro P
  let F := (originalFamilyBasisOfFive g).familyBasis
  have scalarUnit (t : ℂ) (tn : t ≠ 0) (M : Matrix I I ℂ) (hu : IsUnit M) : IsUnit (t • M) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr tn).pow _).mul ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have massUnit : IsUnit (neutralMajoranaMass (I := I) μ.val) :=
    scalarUnit _ (Complex.ofReal_ne_zero.mpr (ne_of_gt μ.property)) _ neutralMajoranaFactor_isUnit
  have neutralUnit : IsUnit (neutralWeinbergTensor (I := I) μ.val law.higgsV) :=
    scalarUnit _ (weinberg_conversion_nonzero _ (ne_of_gt law.higgsV_pos)) _ massUnit
  have weinberg : P.lepton.val.neutral = transformedWeinbergTensor (originalFamilyBasisOfFive g)
      μ.val law.higgsV := same_five_original_weinberg_square g μ.val law.higgsV
  rw [weinberg]
  exact ⟨(reexpressFamilyArrow_isUnit F .upRight .quarkLeft _).mpr upYukawa_isUnit,
    (reexpressFamilyArrow_isUnit F .downRight .quarkLeft _).mpr (uniformChargedFactor_isUnit z),
    (reexpressFamilyArrow_isUnit F .chargedRight .leptonLeft _).mpr leptonYukawa_isUnit,
    (reexpressFamilyArrow_isUnit F .leptonLeft .leptonDual _).mpr neutralUnit⟩

/-- Convert the measured Weinberg tensor with this same law's vacuum before
    taking its source Gram on the lepton-left carrier. -/
def massTrace (law : LocalLaw.LocalLawParameters) (K : Matrix I I ℂ) : ℂ :=
  let M := (((law.higgsV : ℂ) ^ 2) / 2) • K
  (star M * M).trace

theorem neutral_mass_trace (law : LocalLaw.LocalLawParameters) (z : EdgePhases I) (μ : Scale) (g : Five) :
    massTrace I law (g • uniformWeinbergPacket z μ.val law.higgsV).lepton.val.neutral =
      (μ.val ^ 2 : ℝ) • (neutralResponse (I := I)).trace := by
  let F := originalFamilyBasisOfFive g
  have measured : (g • uniformWeinbergPacket z μ.val law.higgsV).lepton.val.neutral =
      transformedWeinbergTensor F μ.val law.higgsV := same_five_original_weinberg_square g μ.val law.higgsV
  rw [massTrace, measured, transformedWeinbergTensor_mass_receipt F μ.val law.higgsV (ne_of_gt law.higgsV_pos),
    transformedNeutralMass_right_response]
  exact (reexpressFamilyArrow_trace F.familyBasis .leptonLeft
    ((μ.val ^ 2 : ℝ) • (neutralResponse (I := I)))).trans (Matrix.trace_smul _ _)

/-- The physical response ignores the diagonal phase slots of the raw phase record. -/
def flipDiagonal (z : EdgePhases I) : EdgePhases I where
  value i j := if i = j then -z.value i j else z.value i j
  unit_norm i j := by by_cases h : i = j <;> simp [h, z.unit_norm]
  reversal i j := by
    by_cases h : i = j
    · subst j
      suffices -z.value i i = -(star (z.value i i)) by simpa using this
      exact congrArg Neg.neg (z.reversal i i)
    · simp only [if_neg h, if_neg (Ne.symm h)]
      exact z.reversal i j

variable [Nonempty I]

theorem neutral_determines_positive_scale (law : LocalLaw.LocalLawParameters)
    (z w : EdgePhases I) (μ ν : Scale) (g h : Five)
    (same : (g • uniformWeinbergPacket z μ.val law.higgsV).lepton.val.neutral =
      (h • uniformWeinbergPacket w ν.val law.higgsV).lepton.val.neutral) : μ = ν := by
  have tr := (neutral_mass_trace I law z μ g).symm.trans
    ((congrArg (massTrace I law) same).trans (neutral_mass_trace I law w ν h))
  have nz : (neutralResponse (I := I)).trace ≠ 0 := ne_of_gt (neutralResponse_posDef (I := I)).trace_pos
  have realEq : μ.val ^ 2 = ν.val ^ 2 :=
    Complex.ofReal_injective (mul_right_cancel₀ nz (by simpa only [Complex.real_smul] using tr))
  exact Subtype.ext ((sq_eq_sq₀ (le_of_lt μ.property) (le_of_lt ν.property)).mp realEq)

/-- At a fixed original basis equality detects exactly the positive mass and
    the labelled off-diagonal phase entries. -/
theorem fixed_basis_fibre (law : LocalLaw.LocalLawParameters) (z w : EdgePhases I)
    (μ ν : Scale) (g : Five) :
    g • uniformWeinbergPacket z μ.val law.higgsV = g • uniformWeinbergPacket w ν.val law.higgsV ↔
      μ = ν ∧ ∀ i j, i ≠ j → z.value i j = w.value i j := by
  constructor
  · intro same
    refine ⟨neutral_determines_positive_scale I law z w μ ν g g
      (congrArg (fun p : Packet => p.lepton.val.neutral) same), ?_⟩
    have raw : uniformWeinbergPacket z μ.val law.higgsV = uniformWeinbergPacket w ν.val law.higgsV := by
      simpa only [inv_smul_smul] using congrArg (fun P : Packet => g⁻¹ • P) same
    have down : uniformChargedFactor z = uniformChargedFactor w := congrArg (fun P : Packet => P.quark.down) raw
    have responses : uniformChargedResponse z = uniformChargedResponse w := by
      simpa only [uniformChargedFactor_receipt] using congrArg (fun M : Matrix I I ℂ => M * star M) down
    intro i j different
    exact (phaseResponse_off z separatedDiagonal different).symm.trans
      ((congrArg (fun M : Matrix I I ℂ => M i j) responses).trans (phaseResponse_off w separatedDiagonal different))
  · rintro ⟨rfl, phases⟩
    have responses : uniformChargedResponse z = uniformChargedResponse w := by
      apply Matrix.ext
      intro i j
      by_cases diagonal : i = j
      · subst j
        exact (phaseResponse_diag z separatedDiagonal i).trans (phaseResponse_diag w separatedDiagonal i).symm
      · exact (phaseResponse_off z separatedDiagonal diagonal).trans
          ((phases i j diagonal).trans (phaseResponse_off w separatedDiagonal diagonal).symm)
    have down : uniformChargedFactor z = uniformChargedFactor w := congrArg (fun M : Matrix I I ℂ => CFC.sqrt M) responses
    apply congrArg (fun P : Packet => g • P)
    exact ChargedNeutralPacket.ext (congrArg (fun M : Matrix I I ℂ => Flavor.YukawaPair.mk upYukawa M) down) rfl

theorem distinct_phase_same_packet (law : LocalLaw.LocalLawParameters) (z : EdgePhases I)
    (μ : Scale) (g : Five) :
    flipDiagonal I z ≠ z ∧ g • uniformWeinbergPacket (flipDiagonal I z) μ.val law.higgsV =
      g • uniformWeinbergPacket z μ.val law.higgsV := by
  constructor
  · intro eq
    let i : I := Classical.choice inferInstance
    have negSame : -z.value i i = z.value i i := by
      simpa only [flipDiagonal, if_pos rfl] using congrArg (fun p : EdgePhases I => p.value i i) eq
    have hz := CharZero.neg_eq_self_iff.mp negSame
    have norm := z.unit_norm i i
    rw [hz, norm_zero] at norm
    exact zero_ne_one norm
  · apply (fixed_basis_fibre I law _ _ μ μ g).mpr
    exact ⟨rfl, fun i j off => if_neg off⟩

/-- At fixed original phases and scale, precisely the right translates of
    the native residual phase/sign embedding yield the same displayed packet. -/
theorem fixed_parameters_basis_fibre (law : LocalLaw.LocalLawParameters) (z : EdgePhases I)
    (μ : Scale) (g h : Five) :
    g • uniformWeinbergPacket z μ.val law.higgsV = h • uniformWeinbergPacket z μ.val law.higgsV ↔
      ∃ r : unitary ℂ × involutivePhases, g = h * fiveResidualEmbedding r := by
  let P := uniformWeinbergPacket z μ.val law.higgsV
  constructor
  · intro same
    have fixed : (h⁻¹ * g) • P = P := by
      rw [mul_smul]
      exact (congrArg (fun Q : Packet => h⁻¹ • Q) same).trans (inv_smul_smul h P)
    obtain ⟨q,l,relative,sign⟩ := (uniform_weinberg_five_unitary_stabilizer z μ.val law.higgsV
      μ.property (ne_of_gt law.higgsV_pos) (h⁻¹ * g)).mp fixed
    let r : unitary ℂ × involutivePhases := (q,⟨l,sign⟩)
    have key : h⁻¹ * g = fiveResidualEmbedding r := relative
    exact ⟨r, (mul_inv_cancel_left h g).symm.trans (congrArg (fun k : Five => h * k) key)⟩
  · rintro ⟨r,rfl⟩
    rw [mul_smul, every_residual_element_fixes_packet]

theorem nontrivial_basis_fibre (law : LocalLaw.LocalLawParameters) (z : EdgePhases I) (μ : Scale) (g : Five) :
    ∃ h : Five, h ≠ g ∧ h • uniformWeinbergPacket z μ.val law.higgsV =
      g • uniformWeinbergPacket z μ.val law.higgsV := by
  let r : unitary ℂ × involutivePhases := (-1,1)
  have rne : r ≠ 1 := by
    intro same
    have bad := congrArg (fun t : unitary ℂ × involutivePhases => (t.1 : ℂ)) same
    change (-1 : ℂ) = 1 at bad
    norm_num at bad
  have emb : fiveResidualEmbedding (I := I) r ≠ 1 := by
    intro same
    exact rne (fiveResidualEmbedding_injective (I := I) (same.trans (fiveResidualEmbedding (I := I)).map_one.symm))
  refine ⟨g * fiveResidualEmbedding r, ?_, (fixed_parameters_basis_fibre I law z μ _ _).mpr ⟨r,rfl⟩⟩
  intro same
  exact emb (mul_left_cancel (same.trans (mul_one g).symm))

/-- Changing only the up row of an arbitrary ambient packet to zero yields a
    concrete excluded packet, even with all the same marked source inputs. -/
def eraseUp (P : Packet) : Packet := {P with quark := {P.quark with up := 0}}

theorem zero_up_excluded (law : LocalLaw.LocalLawParameters) (P : Packet) (zeroUp : P.quark.up = 0) :
    ¬ UniformImage I law P := by
  rintro ⟨z,μ,g,eq⟩
  have unit := (four_units I law z μ g).1
  exact unit.ne_zero ((congrArg (fun Q : Packet => Q.quark.up) eq).symm.trans zeroUp)

theorem erased_packet_unattainable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
    (law : LocalLaw.LocalLawParameters) (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p)
    (H : FormedHiggsAt p) (P : Packet) : ¬ AttainedAt a s Ω n I law p hp A H (eraseUp I P) :=
  fun obs => zero_up_excluded I law (eraseUp I P) rfl ((attained_iff_uniform a s Ω n I law p hp A H _).mp obs)

end AASC.SMOriginalOrbit169

#check AASC.SMOriginalAttainment169.chargedPart
#print axioms AASC.SMOriginalAttainment169.chargedPart
#check AASC.SMOriginalAttainment169.JointAnswers
#print axioms AASC.SMOriginalAttainment169.JointAnswers
#check AASC.SMOriginalAttainment169.AttainedAt
#print axioms AASC.SMOriginalAttainment169.AttainedAt
#check AASC.SMOriginalAttainment169.UniformImage
#print axioms AASC.SMOriginalAttainment169.UniformImage
#check AASC.SMOriginalAttainment169.joint_registrations_at_endpoint
#print axioms AASC.SMOriginalAttainment169.joint_registrations_at_endpoint
#check AASC.SMOriginalAttainment169.joint_answers_iff_endpoint
#print axioms AASC.SMOriginalAttainment169.joint_answers_iff_endpoint
#check AASC.SMOriginalAttainment169.endpoint_uniform_packet
#print axioms AASC.SMOriginalAttainment169.endpoint_uniform_packet
#check AASC.SMOriginalAttainment169.prepared_endpoint_packet
#print axioms AASC.SMOriginalAttainment169.prepared_endpoint_packet
#check AASC.SMOriginalAttainment169.prepared_joint_realizes
#print axioms AASC.SMOriginalAttainment169.prepared_joint_realizes
#check AASC.SMOriginalAttainment169.attained_iff_uniform
#print axioms AASC.SMOriginalAttainment169.attained_iff_uniform
#check AASC.SMOriginalMetricRange169.metricEndpoint
#print axioms AASC.SMOriginalMetricRange169.metricEndpoint
#check AASC.SMOriginalMetricRange169.targeted_step
#print axioms AASC.SMOriginalMetricRange169.targeted_step
#check AASC.SMOriginalMetricRange169.target_preserves_fields_and_packet
#print axioms AASC.SMOriginalMetricRange169.target_preserves_fields_and_packet
#check AASC.SMOriginalMetricRange169.AttainedAtMetric
#print axioms AASC.SMOriginalMetricRange169.AttainedAtMetric
#check AASC.SMOriginalMetricRange169.prepared_target_history
#print axioms AASC.SMOriginalMetricRange169.prepared_target_history
#check AASC.SMOriginalMetricRange169.attained_at_metric_iff_uniform
#print axioms AASC.SMOriginalMetricRange169.attained_at_metric_iff_uniform
#check AASC.SMOriginalMetricRange169.first_failure_excludes_joint_measurement
#print axioms AASC.SMOriginalMetricRange169.first_failure_excludes_joint_measurement
#check AASC.SMOriginalOrbit169.four_units
#print axioms AASC.SMOriginalOrbit169.four_units
#check AASC.SMOriginalOrbit169.massTrace
#print axioms AASC.SMOriginalOrbit169.massTrace
#check AASC.SMOriginalOrbit169.neutral_mass_trace
#print axioms AASC.SMOriginalOrbit169.neutral_mass_trace
#check AASC.SMOriginalOrbit169.flipDiagonal
#print axioms AASC.SMOriginalOrbit169.flipDiagonal
#check AASC.SMOriginalOrbit169.neutral_determines_positive_scale
#print axioms AASC.SMOriginalOrbit169.neutral_determines_positive_scale
#check AASC.SMOriginalOrbit169.fixed_basis_fibre
#print axioms AASC.SMOriginalOrbit169.fixed_basis_fibre
#check AASC.SMOriginalOrbit169.distinct_phase_same_packet
#print axioms AASC.SMOriginalOrbit169.distinct_phase_same_packet
#check AASC.SMOriginalOrbit169.fixed_parameters_basis_fibre
#print axioms AASC.SMOriginalOrbit169.fixed_parameters_basis_fibre
#check AASC.SMOriginalOrbit169.nontrivial_basis_fibre
#print axioms AASC.SMOriginalOrbit169.nontrivial_basis_fibre
#check AASC.SMOriginalOrbit169.eraseUp
#print axioms AASC.SMOriginalOrbit169.eraseUp
#check AASC.SMOriginalOrbit169.zero_up_excluded
#print axioms AASC.SMOriginalOrbit169.zero_up_excluded
#check AASC.SMOriginalOrbit169.erased_packet_unattainable
#print axioms AASC.SMOriginalOrbit169.erased_packet_unattainable
