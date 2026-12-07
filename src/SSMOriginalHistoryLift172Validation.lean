import SSMOriginalLeptonCP171Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalHistoryFibre172

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.BosonicJet
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASC.SMOriginalCurrentLicense165

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "X" => changeSource a s Ω n I
local notation "Act" => changeHistory a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Packet" => actualNeutralCoefficientPacket a s Ω n I

/-- The candidate is computed from the two retained bases before evaluation. -/
def relativeBasis (x y : Src) : Five :=
  basisFive I y.original.basis * (basisFive I x.original.basis)⁻¹

/-- Compare the raw records and the complete fields at their marked points. -/
def SourceFieldsAgree (x y : Src) : Prop :=
  x.original.native = y.original.native ∧ x.original.old = y.original.old ∧
  x.original.phases = y.original.phases ∧ x.original.massScale = y.original.massScale ∧
  x.point = y.point ∧ HEq x.inDomain y.inDomain ∧
  HEq x.connection y.connection ∧ HEq x.higgs y.higgs

def HistoryFieldsAgree (h k : Hist) : Prop :=
  h.program = k.program ∧ SourceFieldsAgree a s Ω n I h.original k.original

/-- Reassemble the source at the forced chart after identifying its original
    point, using equality of the two formed fields in that point's fibres. -/
theorem relative_changes_source (x y : Src) (keep : SourceFieldsAgree a s Ω n I x y) :
    X (relativeBasis a s Ω n I x y) x = y := by
  rcases x with ⟨⟨xn, xo, xz, xb, xm⟩, xp, xd, xc, xh⟩
  rcases y with ⟨⟨yn, yo, yz, yb, ym⟩, yp, yd, yc, yh⟩
  change xn = yn ∧ xo = yo ∧ xz = yz ∧ xm = ym ∧ xp = yp ∧
    HEq xd yd ∧ HEq xc yc ∧ HEq xh yh at keep
  obtain ⟨hn, ho, hz, hm, hp, _, hc, hh⟩ := keep
  subst yn
  subst yo
  subst yz
  subst ym
  subst yp
  have ec : xc = yc := eq_of_heq hc
  have eh : xh = yh := eq_of_heq hh
  subst yc
  subst yh
  have basis : originalFamilyBasisOfFive
      ((basisFive I yb * (basisFive I xb)⁻¹) * basisFive I xb) = yb := by
    rw [mul_assoc, inv_mul_cancel, mul_one, basis_five_roundtrip]
  exact congrArg (fun b : OriginalFamilyBasis I =>
    (⟨⟨xn, xo, xz, b, xm⟩, xp, xd, xc, xh⟩ : Src)) basis

theorem source_change_iff (g : Five) (x y : Src) :
    X g x = y ↔ SourceFieldsAgree a s Ω n I x y ∧ g = relativeBasis a s Ω n I x y := by
  constructor
  · rintro rfl
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩, ?_⟩
    change g = basisFive I (originalFamilyBasisOfFive (g * basisFive I x.original.basis)) *
      (basisFive I x.original.basis)⁻¹
    rw [five_basis_roundtrip, mul_assoc, mul_inv_cancel, mul_one]
  · rintro ⟨keep, rfl⟩
    exact relative_changes_source a s Ω n I x y keep

theorem history_change_iff (g : Five) (h k : Hist) :
    Act g h = k ↔ HistoryFieldsAgree a s Ω n I h k ∧
      g = relativeBasis a s Ω n I h.original k.original := by
  constructor
  · rintro rfl
    have source := (source_change_iff a s Ω n I g h.original (X g h.original)).mp rfl
    exact ⟨⟨rfl, source.1⟩, source.2⟩
  · rintro ⟨⟨program, keep⟩, basis⟩
    have carrier := (source_change_iff a s Ω n I g h.original k.original).mpr ⟨keep, basis⟩
    exact (congrArg (fun x : Src => (⟨x, h.program⟩ : Hist)) carrier).trans
      (congrArg (fun w : List (SourceOperation Ω n) => (⟨k.original, w⟩ : Hist)) program)

def historyImplementers (h k : Hist) : Set Five := {g | Act g h = k}

theorem implementers_of_agreement (h k : Hist) (keep : HistoryFieldsAgree a s Ω n I h k) :
    historyImplementers a s Ω n I h k = {relativeBasis a s Ω n I h.original k.original} := by
  ext g
  change Act g h = k ↔ g = relativeBasis a s Ω n I h.original k.original
  exact (history_change_iff a s Ω n I g h k).trans ⟨And.right, fun basis => ⟨keep, basis⟩⟩

theorem implementers_of_disagreement (h k : Hist) (different : ¬ HistoryFieldsAgree a s Ω n I h k) :
    historyImplementers a s Ω n I h k = ∅ := by
  ext g
  change Act g h = k ↔ False
  exact ⟨fun carried => different ((history_change_iff a s Ω n I g h k).mp carried).1, False.elim⟩

/-- The original run returns the entire re-expressed endpoint. The two native
    registrations read the implemented packet at that endpoint. -/
theorem implemented_endpoint_answers (law : LocalLaw.LocalLawParameters) (g : Five)
    (h k : Hist) (carried : Act g h = k) (x : Src) (reached : Run h.program h.original = some x) :
    Run k.program k.original = some (X g x) ∧
      AASC.SMOriginalAttainment169.JointAnswers a s Ω n I law k (g • Packet law x.original) := by
  subst k
  have target : Run (Act g h).program (Act g h).original = some (X g x) := by
    change Run h.program (X g h.original) = some (X g x)
    rw [whole_run, reached, Option.map_some]
  refine ⟨target, (AASC.SMOriginalAttainment169.joint_answers_iff_endpoint a s Ω n I law
    (Act g h) (X g x) target _).mpr ?_⟩
  exact (actual_neutral_packet_basis_square a s Ω n I law g x.original).symm

/-- On two attained endpoints, compute the subset of the original coefficient
    implementing maps that also takes the entire input history to its target. -/
theorem exact_reached_implementer (law : LocalLaw.LocalLawParameters) (g : Five)
    (h k : Hist) (x y : Src) (reached : Run h.program h.original = some x)
    (target : Run k.program k.original = some y) :
    (g ∈ SourceQualified.LiftFamily.implementingMaps (Packet law x.original) (Packet law y.original) ∧
      Act g h = k) ↔ HistoryFieldsAgree a s Ω n I h k ∧
        g = relativeBasis a s Ω n I h.original k.original := by
  rw [← history_change_iff]
  constructor
  · exact And.right
  · intro carried
    have answers := (implemented_endpoint_answers a s Ω n I law g h k carried x reached).2
    exact ⟨(AASC.SMOriginalAttainment169.joint_answers_iff_endpoint a s Ω n I law k y target _).mp answers,
      carried⟩

end AASC.SMOriginalHistoryFibre172

namespace AASC.SMOriginalPhasePair172

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration AASCMetricityOriginalAssembly
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASCKleinGordon.StructuralSM.PhysicalOperative AASCKleinGordon.StructuralSM.BosonicJet
open SSMOriginalCurrentLawCanonical
open AASC.SMOriginalCurrentLicense165 AASC.SMOriginalNeutralBoundary166
open AASC.SMOriginalAttainment169 AASC.SMOriginalMetricRange169 AASC.SMOriginalOrbit169
open AASC.SMOriginalWeakCPPreparations170

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "FirstFail" => SSMOriginalCurrentLawCanonical.historyFirstFailure a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.observe a s Ω n I
local notation "Ans" => SSMOriginalCurrentLawQuestions.answers a s Ω n I
local notation "X" => changeSource a s Ω n I
local notation "Hst" => AASC.SMOriginalCurrentLicense165.changeHistory a s Ω n I
local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Scale" => {r : ℝ // 0 < r}
local notation "Packet" => actualNeutralCoefficientPacket a s Ω n I

def PreparedReadback (law : LocalLaw.LocalLawParameters) (h : Hist) (y : Src)
    (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
    (target : AdmittedMetricTarget Ω) (z : EdgePhases I) (μ : Scale) (g : Five)
    (P : ChargedNeutralPacket I) : Prop :=
  Run h.program h.original = some y ∧ JointAnswers a s Ω n I law h P ∧
    FirstFail h = none ∧ constructedLicensing (task a s Ω n I law) h (some (originalEHActMetric target.val)) ∧
    y.original.old.data.metric = target ∧ y.point = p ∧ HEq y.inDomain hp ∧
    HEq y.connection A ∧ HEq y.higgs H ∧ y.original.phases = z ∧
    y.original.basis = originalFamilyBasisOfFive g ∧ y.original.massScale = μ

theorem actual_targeted_readback (law : LocalLaw.LocalLawParameters)
    (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
    (target : AdmittedMetricTarget Ω) (z : EdgePhases I) (μ : Scale) (g : Five) :
    let h := testedHistory a s Ω n I p hp A H target z μ g
    let y := metricEndpoint a s Ω n I h.original target
    PreparedReadback a s Ω n I law h y p hp A H target z μ g
      (g • uniformWeinbergPacket z μ.val law.higgsV) := by
  intro h y
  obtain ⟨run, failure, license, metric, joint⟩ :=
    prepared_target_history a s Ω n I law p hp A H target z μ g
  exact ⟨run, joint, failure, license, metric, rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, rfl, rfl⟩

/-- Both histories target the same independently admitted metric. The programmes,
    native memory and entire old network agree, while their stored phases differ. -/
theorem licensed_flip_pair [Nonempty I] (law : LocalLaw.LocalLawParameters)
    (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
    (target : AdmittedMetricTarget Ω) (z : EdgePhases I) (μ : Scale) (g : Five) :
    let w := flipDiagonal I z
    let P := g • uniformWeinbergPacket z μ.val law.higgsV
    let h := testedHistory a s Ω n I p hp A H target z μ g
    let k := testedHistory a s Ω n I p hp A H target w μ g
    let x := metricEndpoint a s Ω n I h.original target
    let y := metricEndpoint a s Ω n I k.original target
    PreparedReadback a s Ω n I law h x p hp A H target z μ g P ∧
      PreparedReadback a s Ω n I law k y p hp A H target w μ g P ∧
      h.program = k.program ∧ x.original.native = y.original.native ∧ x.original.old = y.original.old ∧
      y.original.phases ≠ x.original.phases ∧
      (∀ b : Five, X b y ≠ x ∧ X b x ≠ y) ∧ (∀ b : Five, Hst b k ≠ h ∧ Hst b h ≠ k) := by
  intro w P h k x y
  obtain ⟨different, same⟩ := distinct_phase_same_packet I law z μ g
  have original := actual_targeted_readback a s Ω n I law p hp A H target z μ g
  have flipped := actual_targeted_readback a s Ω n I law p hp A H target w μ g
  have dataEq : g • uniformWeinbergPacket w μ.val law.higgsV = P := same
  have flippedRead : PreparedReadback a s Ω n I law k y p hp A H target w μ g P :=
    dataEq ▸ flipped
  refine ⟨original, flippedRead, rfl, rfl, rfl, different, ?_, ?_⟩
  · intro b
    exact ⟨fun eq => different (congrArg (fun t : Src => t.original.phases) eq),
      fun eq => different (congrArg (fun t : Src => t.original.phases) eq).symm⟩
  · intro b
    exact ⟨fun eq => different (congrArg (fun t : Hist => t.original.original.phases) eq),
      fun eq => different (congrArg (fun t : Hist => t.original.original.phases) eq).symm⟩

/-- Full charged-polynomial and Weinberg answers agree. Every old neutral
    context, including its typed failures, agrees on these same histories. -/
theorem flip_registered_answers [Nonempty I] (law : LocalLaw.LocalLawParameters)
    (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
    (target : AdmittedMetricTarget Ω) (z : EdgePhases I) (μ : Scale) (g : Five) :
    let h := testedHistory a s Ω n I p hp A H target z μ g
    let k := testedHistory a s Ω n I p hp A H target (flipDiagonal I z) μ g
    Ans law h (.original .chargedPolynomial) = Ans law k (.original .chargedPolynomial) ∧
      Ans law h (.original (.old (.original .weinberg))) = Ans law k (.original (.old (.original .weinberg))) ∧
      ∀ q, Ans law h (.original (.old q)) = Ans law k (.original (.old q)) := by
  intro h k
  let x := metricEndpoint a s Ω n I h.original target
  let y := metricEndpoint a s Ω n I k.original target
  let P := g • uniformWeinbergPacket z μ.val law.higgsV
  obtain ⟨raw0, raw1, _, native, old, _⟩ := licensed_flip_pair a s Ω n I law p hp A H target z μ g
  have hx : Run h.program h.original = some x := raw0.1
  have hy : Run k.program k.original = some y := raw1.1
  have jx : JointAnswers a s Ω n I law h P := raw0.2.1
  have jy : JointAnswers a s Ω n I law k P := raw1.2.1
  have coeff := ((joint_answers_iff_endpoint a s Ω n I law h x hx P).mp jx).symm.trans
    ((joint_answers_iff_endpoint a s Ω n I law k y hy P).mp jy)
  have read := (two_registered_readers_iff_packet a s Ω n I law x y).mpr coeff
  have one : X (1 : Five) x = x := by simp only [changeSource, change_neutral_basis_one]
  have rawIff :
      (Read law (X (1 : Five) x) .chargedPolynomial = Read law y .chargedPolynomial ∧
        Read law (X (1 : Five) x) (.old (.original .weinberg)) = Read law y (.old (.original .weinberg))) ↔
      ∀ q, Read law (X (1 : Five) x) (.old q) = Read law y (.old q) :=
    two_registered_readers_iff_neutral_contexts a s Ω n I law (1 : Five) x y native old rfl
  rw [one] at rawIff
  have ctx := rawIff.mp read
  have left := (joint_registrations_at_endpoint a s Ω n I law h x hx).1
  have right := (joint_registrations_at_endpoint a s Ω n I law k y hy).1
  refine ⟨left.trans ((congrArg some read.1).trans right.symm), jx.2.trans jy.2.symm, ?_⟩
  intro q
  calc
    _ = some (Read law x (.old q)) := by
      rw [SSMOriginalCurrentLawQuestions.actual_question_response_is_partial_endpoint, hx, Option.map_some]
    _ = some (Read law y (.old q)) := congrArg some (ctx q)
    _ = _ := by
      rw [SSMOriginalCurrentLawQuestions.actual_question_response_is_partial_endpoint, hy, Option.map_some]

/-- Exact native first failure at every original program, including words
    whose initial source is acted on by a nonidentity family basis. -/
theorem changed_first_failure (b : Five) (h : Hist) : FirstFail (Hst b h) = FirstFail h :=
  (SSMOriginalCurrentLawSource.actual_exact_original_first_failure a s Ω n I h.program (X b h.original)).trans
    ((SSMOriginalReceivingNeutralBasisHistories.actual_changed_neutral_first_failure a s Ω n I b
      h.program h.original.original).trans
      (SSMOriginalCurrentLawSource.actual_exact_original_first_failure a s Ω n I h.program h.original).symm)

/-- A genuine basis change of the successful metric preparation has the same
    metric licence and run, with the measured packet transported by that change. -/
theorem positive_change_of_preparation (law : LocalLaw.LocalLawParameters)
    (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
    (target : AdmittedMetricTarget Ω) (z : EdgePhases I) (μ : Scale) (g b : Five) :
    let P := g • uniformWeinbergPacket z μ.val law.higgsV
    let h := testedHistory a s Ω n I p hp A H target z μ g
    let x := metricEndpoint a s Ω n I h.original target
    let k := Hst b h
    let y := X b x
    Run k.program k.original = some y ∧ FirstFail k = none ∧
      constructedLicensing (task a s Ω n I law) k (some (originalEHActMetric target.val)) ∧
      y.original.old.data.metric = target ∧ y.point = p ∧ HEq y.inDomain hp ∧
      HEq y.connection A ∧ HEq y.higgs H ∧ y.original.phases = z ∧
      basisFive I y.original.basis = b * g ∧ JointAnswers a s Ω n I law k (b • P) := by
  intro P h x k y
  obtain ⟨hx, joint, clear, license, metric, _⟩ := actual_targeted_readback a s Ω n I law p hp A H target z μ g
  have runx : Run h.program h.original = some x := hx
  have runy : Run k.program k.original = some y := by
    exact (whole_run a s Ω n I b h.program h.original).trans (by rw [runx, Option.map_some])
  have packet : P = Packet law x.original := (joint_answers_iff_endpoint a s Ω n I law h x runx P).mp joint
  have newJoint : JointAnswers a s Ω n I law k (b • P) :=
    (joint_answers_iff_endpoint a s Ω n I law k y runy (b • P)).mpr
      ((congrArg (fun Q : ChargedNeutralPacket I => b • Q) packet).trans
        (actual_neutral_packet_basis_square a s Ω n I law b x.original).symm)
  have basis : basisFive I y.original.basis = b * g := rfl
  exact ⟨runy, (changed_first_failure a s Ω n I b h).trans clear,
    (original_metric_license a s Ω n I law b h _).mpr license,
    metric, rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, basis, newJoint⟩

end AASC.SMOriginalPhasePair172

namespace AASC.SMOriginalPhaseProvenance172

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricityOriginalAssembly
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.PhysicalOperative AASCKleinGordon.StructuralSM.BosonicJet
open AASC.SMOriginalOrbit169 AASC.SMOriginalWeakCPPreparations170
open AASC.SMOriginalCurrentLicense165 SSMOriginalCurrentLawCanonical

section Phase

/-- The native vertex action fixes the datum at each individual loop. -/
theorem vertex_fixes_diagonal {I : Type} [Fintype I] [DecidableEq I] (z : EdgePhases I) (u : VertexPhases I) (i : I) :
    (rephase z u).value i i = z.value i i := by
  change u.value i * z.value i i * star (u.value i) = z.value i i
  calc
    _ = z.value i i * (u.value i * star (u.value i)) := by ring
    _ = _ := by rw [complex_mul_star_eq_one (u.unit_norm i), mul_one]

theorem flipped_diagonal_differs {I : Type} [Fintype I] [DecidableEq I] (z : EdgePhases I) (i : I) :
    (flipDiagonal I z).value i i ≠ z.value i i := by
  intro same
  have bad : -z.value i i = z.value i i := by simpa only [flipDiagonal, if_pos rfl] using same
  have norm := z.unit_norm i i
  rw [CharZero.neg_eq_self_iff.mp bad, norm_zero] at norm
  exact zero_ne_one norm

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Keep the actual distinct-triple trace, and test the converse at these raw inputs. -/
theorem matching_triangles_without_vertex_gauge (z : EdgePhases I) (p : I) :
    (∀ i j k : I, i ≠ j → j ≠ k → k ≠ i →
      (lineProjector i * uniformChargedResponse (flipDiagonal I z) * lineProjector j *
        uniformChargedResponse (flipDiagonal I z) * lineProjector k *
        uniformChargedResponse (flipDiagonal I z)).trace =
      (lineProjector i * uniformChargedResponse z * lineProjector j *
        uniformChargedResponse z * lineProjector k * uniformChargedResponse z).trace) ∧
      ¬ VertexGaugeEquivalent z (flipDiagonal I z) ∧ ¬ VertexGaugeEquivalent (flipDiagonal I z) z := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j k hij hjk hki
    rw [uniform_triangle_readout _ hij hjk hki, uniform_triangle_readout _ hij hjk hki]
    simp only [flipDiagonal, if_neg hij, if_neg hjk, if_neg hki]
  · rintro ⟨u, same⟩
    exact flipped_diagonal_differs z p ((congrArg (fun x : EdgePhases I => x.value p p) same).trans
      (vertex_fixes_diagonal z u p))
  · rintro ⟨u, same⟩
    exact flipped_diagonal_differs z p ((vertex_fixes_diagonal (flipDiagonal I z) u p).symm.trans
      (congrArg (fun x : EdgePhases I => x.value p p) same).symm)

/-- Every comparison-cochain output carries unit diagonal. The flipped preparation
    remains valid in the wider history constructor, while its diagonal excludes this issuer. -/
theorem flipped_cochain_excludes_source_issuer (c : ComparisonCochain I PhaseAdditive) (i : I) :
    ¬ ∃ d : ComparisonCochain I PhaseAdditive, cochainPhases d = flipDiagonal I (cochainPhases c) := by
  rintro ⟨d, eq⟩
  apply flipped_diagonal_differs (cochainPhases c) i
  exact (congrArg (fun z : EdgePhases I => z.value i i) eq.symm).trans
    ((cochainPhases_diagonal d i).trans (cochainPhases_diagonal c i).symm)

end Phase

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I

/-- The actual source replacement after an admitted raw operation carries its old phases forward. -/
theorem execution_keeps_phases (op : SourceOperation Ω n) (x y : Src)
    (step : SSMOriginalCurrentLawSource.execute a s Ω n I op x = some y) :
    y.original.phases = x.original.phases := by
  unfold SSMOriginalCurrentLawSource.execute neutralExecute at step
  cases raw : AASCKleinGordon.StructuralSM.RetainedSource.execute a s Ω n I op
      (neutralToRaw a s Ω n I x.original) with
  | none =>
    simp only [raw, Option.map_none] at step
    cases step
  | some v =>
    simp only [raw, Option.map_some, Option.some.injEq] at step
    subst y
    rfl

theorem endpoint_keeps_phases (w : SSMOriginalCurrentLawSource.Word Ω n) (x y : Src)
    (reached : Run w x = some y) : y.original.phases = x.original.phases := by
  induction w generalizing x with
  | nil =>
    exact congrArg (fun v : Src => v.original.phases) (Option.some.inj reached).symm
  | cons op tail ih =>
    cases step : SSMOriginalCurrentLawSource.execute a s Ω n I op x with
    | none =>
      simp only [SSMOriginalCurrentLawSource.run, step, Option.bind_none] at reached
      cases reached
    | some v =>
      simp only [SSMOriginalCurrentLawSource.run, step, Option.bind_some] at reached
      exact (ih v reached).trans (execution_keeps_phases a s Ω n I op x v step)

/-- The task's original redescription warrant and every finite declared edge path
    require the retained initial source. This includes paths with actual continuations. -/
theorem phase_mismatch_excludes_warrant_and_path (law : LocalLaw.LocalLawParameters)
    (h k : Hist) (b c : Bool) (different : h.original.original.phases ≠ k.original.original.phases) :
    ¬ (task a s Ω n I law).redOriginalWarrant (h,b) () (k,c) ∧
    ¬ Relation.ReflTransGen (fun x y => ∃ t, declaredOriginalEdge (task a s Ω n I law) x t y)
      (h,b) (k,c) := by
  constructor
  · intro warrant
    exact different (congrArg (fun t : Hist => t.original.original.phases) (show h = k from warrant))
  · intro path
    exact different (congrArg (fun v : Src => v.original.phases)
      (declared_path_keeps_source a s Ω n I law path))

/-- The two original one-step histories keep separate phase provenance at every reached endpoint,
    including when each is followed by its own issued word. -/
theorem tested_extensions_keep_separate_phase (p : CoordinatePoint) (hp : p ∈ Ω)
    (A : FormedConnectionAt p) (H : FormedHiggsAt p) (target : AdmittedMetricTarget Ω)
    (z : EdgePhases I) (μ : {r : ℝ // 0 < r}) (g : FiveUnitaryCoefficientGroup I) (i : I)
    (w v : SSMOriginalCurrentLawSource.Word Ω n) (x y : Src) :
    let h := testedHistory a s Ω n I p hp A H target z μ g
    let k := testedHistory a s Ω n I p hp A H target (flipDiagonal I z) μ g
    Run (h.program ++ w) h.original = some x → Run (k.program ++ v) k.original = some y →
      x.original.phases.value i i ≠ y.original.phases.value i i := by
  intro h k first second
  have left : x.original.phases = z := endpoint_keeps_phases a s Ω n I _ _ x first
  have right : y.original.phases = flipDiagonal I z := endpoint_keeps_phases a s Ω n I _ _ y second
  rw [left, right]
  exact Ne.symm (flipped_diagonal_differs z i)

theorem tested_histories_no_declared_path (law : LocalLaw.LocalLawParameters)
    (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
    (target : AdmittedMetricTarget Ω) (z : EdgePhases I) (μ : {r : ℝ // 0 < r})
    (g : FiveUnitaryCoefficientGroup I) (i : I) (b c : Bool) :
    let h := testedHistory a s Ω n I p hp A H target z μ g
    let k := testedHistory a s Ω n I p hp A H target (flipDiagonal I z) μ g
    ¬ (task a s Ω n I law).redOriginalWarrant (h,b) () (k,c) ∧
      ¬ Relation.ReflTransGen (fun x y => ∃ t, declaredOriginalEdge (task a s Ω n I law) x t y)
        (h,b) (k,c) := by
  intro h k
  apply phase_mismatch_excludes_warrant_and_path
  intro same
  exact flipped_diagonal_differs z i
    (congrArg (fun t : EdgePhases I => t.value i i) same.symm)

end AASC.SMOriginalPhaseProvenance172

#check AASC.SMOriginalHistoryFibre172.relativeBasis
#print axioms AASC.SMOriginalHistoryFibre172.relativeBasis
#check AASC.SMOriginalHistoryFibre172.SourceFieldsAgree
#print axioms AASC.SMOriginalHistoryFibre172.SourceFieldsAgree
#check AASC.SMOriginalHistoryFibre172.HistoryFieldsAgree
#print axioms AASC.SMOriginalHistoryFibre172.HistoryFieldsAgree
#check AASC.SMOriginalHistoryFibre172.relative_changes_source
#print axioms AASC.SMOriginalHistoryFibre172.relative_changes_source
#check AASC.SMOriginalHistoryFibre172.source_change_iff
#print axioms AASC.SMOriginalHistoryFibre172.source_change_iff
#check AASC.SMOriginalHistoryFibre172.history_change_iff
#print axioms AASC.SMOriginalHistoryFibre172.history_change_iff
#check AASC.SMOriginalHistoryFibre172.historyImplementers
#print axioms AASC.SMOriginalHistoryFibre172.historyImplementers
#check AASC.SMOriginalHistoryFibre172.implementers_of_agreement
#print axioms AASC.SMOriginalHistoryFibre172.implementers_of_agreement
#check AASC.SMOriginalHistoryFibre172.implementers_of_disagreement
#print axioms AASC.SMOriginalHistoryFibre172.implementers_of_disagreement
#check AASC.SMOriginalHistoryFibre172.implemented_endpoint_answers
#print axioms AASC.SMOriginalHistoryFibre172.implemented_endpoint_answers
#check AASC.SMOriginalHistoryFibre172.exact_reached_implementer
#print axioms AASC.SMOriginalHistoryFibre172.exact_reached_implementer
#check AASC.SMOriginalPhasePair172.PreparedReadback
#print axioms AASC.SMOriginalPhasePair172.PreparedReadback
#check AASC.SMOriginalPhasePair172.actual_targeted_readback
#print axioms AASC.SMOriginalPhasePair172.actual_targeted_readback
#check AASC.SMOriginalPhasePair172.licensed_flip_pair
#print axioms AASC.SMOriginalPhasePair172.licensed_flip_pair
#check AASC.SMOriginalPhasePair172.flip_registered_answers
#print axioms AASC.SMOriginalPhasePair172.flip_registered_answers
#check AASC.SMOriginalPhasePair172.changed_first_failure
#print axioms AASC.SMOriginalPhasePair172.changed_first_failure
#check AASC.SMOriginalPhasePair172.positive_change_of_preparation
#print axioms AASC.SMOriginalPhasePair172.positive_change_of_preparation
#check AASC.SMOriginalPhaseProvenance172.vertex_fixes_diagonal
#print axioms AASC.SMOriginalPhaseProvenance172.vertex_fixes_diagonal
#check AASC.SMOriginalPhaseProvenance172.flipped_diagonal_differs
#print axioms AASC.SMOriginalPhaseProvenance172.flipped_diagonal_differs
#check AASC.SMOriginalPhaseProvenance172.matching_triangles_without_vertex_gauge
#print axioms AASC.SMOriginalPhaseProvenance172.matching_triangles_without_vertex_gauge
#check AASC.SMOriginalPhaseProvenance172.flipped_cochain_excludes_source_issuer
#print axioms AASC.SMOriginalPhaseProvenance172.flipped_cochain_excludes_source_issuer
#check AASC.SMOriginalPhaseProvenance172.execution_keeps_phases
#print axioms AASC.SMOriginalPhaseProvenance172.execution_keeps_phases
#check AASC.SMOriginalPhaseProvenance172.endpoint_keeps_phases
#print axioms AASC.SMOriginalPhaseProvenance172.endpoint_keeps_phases
#check AASC.SMOriginalPhaseProvenance172.phase_mismatch_excludes_warrant_and_path
#print axioms AASC.SMOriginalPhaseProvenance172.phase_mismatch_excludes_warrant_and_path
#check AASC.SMOriginalPhaseProvenance172.tested_extensions_keep_separate_phase
#print axioms AASC.SMOriginalPhaseProvenance172.tested_extensions_keep_separate_phase
#check AASC.SMOriginalPhaseProvenance172.tested_histories_no_declared_path
#print axioms AASC.SMOriginalPhaseProvenance172.tested_histories_no_declared_path
