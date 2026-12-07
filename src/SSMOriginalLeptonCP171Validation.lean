import SSMOriginalWeakCP170Validation
import SSMSourceQualifiedMajoranaCP

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalLeptonMaps171

open AASCKleinGordon AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates
open scoped ComplexOrder MatrixOrder

variable (I : Type) [Fintype I] [DecidableEq I]

local notation "U" => unitary (Matrix I I ℂ)
local notation "B" => MajoranaGroup I
local notation "Lepton" => SymmetricMajoranaSpace I
local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Scale" => {r : ℝ // 0 < r}

/-- Read the original real charged diagonal before any stored basis change. -/
theorem uniform_charged_real_entry (i j : I) :
    leptonYukawa (I := I) i j = (((if i = j then 2 * occurrenceNumber i - 1 else 0) : ℝ) : ℂ) := by
  by_cases same : i = j
  · subst j
    simp [leptonYukawa]
  · simp [leptonYukawa, Matrix.diagonal, same]

/-- The neutral entries come from the original real positive square root,
    the stored positive mass and the same law's vacuum conversion. -/
theorem uniform_neutral_real_entry (law : LocalLaw.LocalLawParameters) (μ : Scale) (i j : I) :
    neutralWeinbergTensor (I := I) μ.val law.higgsV i j =
      (((2 / law.higgsV ^ 2) * (μ.val * neutralRealFactor (I := I) i j) : ℝ) : ℂ) := by
  change ((2 : ℂ) / (law.higgsV : ℂ) ^ 2) *
    ((μ.val : ℂ) * ((neutralRealFactor (I := I) i j : ℝ) : ℂ)) = _
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]

theorem uniform_base_real (law : LocalLaw.LocalLawParameters) (z : EdgePhases I) (μ : Scale) :
    conjugateMajoranaCoefficients (uniformWeinbergPacket z μ.val law.higgsV).lepton =
      (uniformWeinbergPacket z μ.val law.higgsV).lepton := by
  have fixed {c : ℂ} {r : ℝ} (e : c = (r : ℂ)) : star c = c :=
    (congrArg (fun a : ℂ => star a) e).trans ((Complex.conj_ofReal r).trans e.symm)
  apply Subtype.ext
  apply MajoranaPair.ext
  · apply Matrix.ext
    intro i j
    exact fixed (uniform_charged_real_entry I i j)
  · apply Matrix.ext
    intro i j
    exact fixed (uniform_neutral_real_entry I law μ i j)

def conjugateLeptonBasis (b : B) : B := (linkedDual b.1, linkedDual b.2)

/-- Both original rows commute with entrywise conjugation. The target of the
    neutral row is the computed dual of the same left unitary. -/
theorem conjugate_on_basis (b : B) (Y : Lepton) :
    conjugateMajoranaCoefficients (b • Y) = conjugateLeptonBasis I b • conjugateMajoranaCoefficients Y := by
  have row (L R : U) (M : Matrix I I ℂ) :
      TraceSeparation.entryConj ((L : Matrix I I ℂ) * M * star (R : Matrix I I ℂ)) =
        (linkedDual L : Matrix I I ℂ) * TraceSeparation.entryConj M * star (linkedDual R : Matrix I I ℂ) := by
    change _ = TraceSeparation.entryConj (L : Matrix I I ℂ) * TraceSeparation.entryConj M *
      star (TraceSeparation.entryConj (R : Matrix I I ℂ))
    rw [TraceSeparation.entryConj_mul, TraceSeparation.entryConj_mul, GenerationPacket.entryConj_star]
  apply Subtype.ext
  apply MajoranaPair.ext
  · exact row b.1 b.2 Y.val.charged
  · exact row (linkedDual b.1) b.1 Y.val.neutral

/-- Express ordinary conjugation of the real reference coefficients in the
    originally stored family frame. -/
def storedCPUnitary (b : U) : U := linkedDual b * b⁻¹

theorem stored_cp_square (b : U) : linkedDual (storedCPUnitary I b) * storedCPUnitary I b = 1 := by
  have double : linkedDual (linkedDual b) = b := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    exact star_star ((b : Matrix I I ℂ) i j)
  have middle : linkedDual b⁻¹ * linkedDual b = 1 :=
    (linkedDual_mul b⁻¹ b).symm.trans ((congrArg linkedDual (inv_mul_cancel b)).trans linkedDual_one)
  change linkedDual (linkedDual b * b⁻¹) * (linkedDual b * b⁻¹) = 1
  rw [linkedDual_mul, double, mul_assoc, ← mul_assoc (linkedDual b⁻¹) (linkedDual b) b⁻¹, middle, one_mul,
    mul_inv_cancel]

theorem uniform_cp_action (law : LocalLaw.LocalLawParameters) (z : EdgePhases I) (μ : Scale) (g : Five) :
    (⟨storedCPUnitary I g.2.1, storedCPUnitary I g.2.2⟩ : B) •
        (g • uniformWeinbergPacket z μ.val law.higgsV).lepton =
      conjugateMajoranaCoefficients (g • uniformWeinbergPacket z μ.val law.higgsV).lepton := by
  let Y := (uniformWeinbergPacket z μ.val law.higgsV).lepton
  let b := g.2
  change (conjugateLeptonBasis I b * b⁻¹) • (b • Y) = conjugateMajoranaCoefficients (b • Y)
  calc
    _ = conjugateLeptonBasis I b • Y := by rw [mul_smul, inv_smul_smul]
    _ = conjugateLeptonBasis I b • conjugateMajoranaCoefficients Y :=
      congrArg (fun P : Lepton => conjugateLeptonBasis I b • P) (uniform_base_real I law z μ).symm
    _ = _ := (conjugate_on_basis I b Y).symm

theorem uniform_compatible_maps (law : LocalLaw.LocalLawParameters) (z : EdgePhases I) (μ : Scale) (g : Five) :
    let Y := (g • uniformWeinbergPacket z μ.val law.higgsV).lepton
    (storedCPUnitary I g.2.1 : Matrix I I ℂ) * Y.val.charged * star (storedCPUnitary I g.2.2 : Matrix I I ℂ) =
        TraceSeparation.entryConj Y.val.charged ∧
      neutralCongruence (storedCPUnitary I g.2.1) Y.val.neutral = TraceSeparation.entryConj Y.val.neutral := by
  intro Y
  have whole := congrArg Subtype.val (uniform_cp_action I law z μ g)
  exact ⟨congrArg MajoranaPair.charged whole, congrArg MajoranaPair.neutral whole⟩

theorem uniform_cp_exists (law : LocalLaw.LocalLawParameters) (z : EdgePhases I) (μ : Scale) (g : Five) :
    let Y := (g • uniformWeinbergPacket z μ.val law.higgsV).lepton
    ∃ L r : unitary (MatrixGram.Mat I),
      (L : MatrixGram.Mat I) * Y.val.charged * star (r : MatrixGram.Mat I) = TraceSeparation.entryConj Y.val.charged ∧
      neutralCongruence L Y.val.neutral = TraceSeparation.entryConj Y.val.neutral :=
  ⟨storedCPUnitary I g.2.1, storedCPUnitary I g.2.2, uniform_compatible_maps I law z μ g⟩

end AASC.SMOriginalLeptonMaps171

namespace AASC.SMOriginalLeptonSignature171

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration AASCMetricityOriginalAssembly
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates
open AASCKleinGordon.StructuralSM.RealImplementation
open AASC.SMOriginalAttainment169 AASC.SMOriginalLeptonMaps171
open SSMOriginalCurrentLawCanonical

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Packet" => actualNeutralCoefficientPacket a s Ω n I

/-- Both physical coefficient equations use the same left map. The right
    one is determined by the charged-right coordinate of this stored basis. -/
def StoredLeptonMaps (F : OriginalFamilyBasis I) (P : ChargedNeutralPacket I) : Prop :=
  let g := basisFive I F
  let L := storedCPUnitary I g.2.1
  let r := storedCPUnitary I g.2.2
  (L : Matrix I I ℂ) * P.lepton.val.charged * star (r : Matrix I I ℂ) =
      TraceSeparation.entryConj P.lepton.val.charged ∧
    neutralCongruence L P.lepton.val.neutral = TraceSeparation.entryConj P.lepton.val.neutral

/-- The original full complex trace predicate of the realified six-operator
    packet, in the supplied finite coordinates. -/
def EncodedLeptonSignature {N : ℕ} (e : RealCarrier I ≃ Fin N) (P : ChargedNeutralPacket I)
    (bound : ℕ) : Prop :=
  FiniteFamilies.TraceWordsEqual
    (realHermitianEncoding (finiteCoordinateRealPacket e P.lepton.val))
    (realHermitianEncoding (finiteCoordinateRealPacket e (conjugateMajoranaCoefficients P.lepton).val))
    bound

theorem reached_stored_maps (law : LocalLaw.LocalLawParameters) (h : Hist) (y : Src)
    (reached : Run h.program h.original = some y) (P : ChargedNeutralPacket I)
    (joint : JointAnswers a s Ω n I law h P) :
    StoredLeptonMaps I y.original.basis P := by
  have formed := ((joint_answers_iff_endpoint a s Ω n I law h y reached P).mp joint).trans
    (endpoint_uniform_packet a s Ω n I law y)
  rw [formed]
  exact uniform_compatible_maps I law y.original.phases y.original.massScale (basisFive I y.original.basis)

/-- One original real orthogonal comparison intertwines all six operators
    at the reached lepton pair, including the fixed gradings and anti-dual. -/
theorem reached_whole_operator_arrow (law : LocalLaw.LocalLawParameters) (h : Hist) (y : Src)
    (reached : Run h.program h.original = some y) (P : ChargedNeutralPacket I)
    (joint : JointAnswers a s Ω n I law h P) :
    ∃ O : unitary (RealOperator I), ∀ leg : MajoranaOperatorLeg,
      (O : RealOperator I) * actualRealOperators P.lepton.val leg =
        actualRealOperators (conjugateMajoranaCoefficients P.lepton).val leg * (O : RealOperator I) := by
  let g := basisFive I y.original.basis
  let maps : MajoranaGroup I := (storedCPUnitary I g.2.1, storedCPUnitary I g.2.2)
  have eqs := reached_stored_maps a s Ω n I law h y reached P joint
  have action : majoranaAct maps P.lepton.val = (conjugateMajoranaCoefficients P.lepton).val :=
    MajoranaPair.ext eqs.1 eqs.2
  obtain ⟨O, intertwines⟩ := original_majorana_arrow_constructs_whole_real_packet_arrow maps P.lepton.val
  rw [action] at intertwines
  exact ⟨O, intertwines⟩

theorem reached_full_signature (law : LocalLaw.LocalLawParameters) (h : Hist) (y : Src)
    (reached : Run h.program h.original = some y) (P : ChargedNeutralPacket I)
    (joint : JointAnswers a s Ω n I law h P) (N : ℕ) (pos : 0 < N) (e : RealCarrier I ≃ Fin N) :
    EncodedLeptonSignature I e P (2*N*N-1) := by
  have eqs := reached_stored_maps a s Ω n I law h y reached P joint
  exact (actual_majorana_full_complex_signature_iff_compatible_cp_maps N pos e P.lepton).mpr
    ⟨storedCPUnitary I (basisFive I y.original.basis).2.1,
      storedCPUnitary I (basisFive I y.original.basis).2.2, eqs.1, eqs.2⟩

/-- Canonical licensing yields the actual endpoint and metric. Its original
    two answers then supply the packet, both CP maps and the full signature. -/
theorem licensed_endpoint_signature (law : LocalLaw.LocalLawParameters) (h : Hist)
    (metric : Option MetricField) (license : constructedLicensing (task a s Ω n I law) h metric)
    (N : ℕ) (pos : 0 < N) (e : RealCarrier I ≃ Fin N) :
    ∃ y : Src, Run h.program h.original = some y ∧
      metric = some (currentMetric a s Ω n I (neutralToRaw a s Ω n I y.original)) ∧
      SSMOriginalCurrentLawQuestions.answers a s Ω n I law h (.original .chargedPolynomial) =
        some (SSMOriginalCurrentLawQuestions.observe a s Ω n I law y .chargedPolynomial) ∧
      JointAnswers a s Ω n I law h (Packet law y.original) ∧
      StoredLeptonMaps I y.original.basis (Packet law y.original) ∧
      EncodedLeptonSignature I e (Packet law y.original) (2*N*N-1) := by
  obtain ⟨y, reached, sameMetric⟩ := licensed_current_law_metric_has_actual_endpoint a s Ω n I law h metric license
  obtain ⟨charged, joint⟩ := joint_registrations_at_endpoint a s Ω n I law h y reached
  exact ⟨y, reached, sameMetric, charged, joint,
    reached_stored_maps a s Ω n I law h y reached _ joint,
    reached_full_signature a s Ω n I law h y reached _ joint N pos e⟩

/-- Enumerate the three original complex grades, then the real and imaginary
    copies, by the standard equivalence for disjoint finite ordinals. -/
def finThreeIndex : RealCarrier (Fin 3) ≃ Fin 18 :=
  let twoGrades : (Fin 3 ⊕ Fin 3) ≃ Fin 6 := finSumFinEquiv
  let threeGrades : Carrier (Fin 3) ≃ Fin 9 :=
    (Equiv.sumCongr (Equiv.refl (Fin 3)) twoGrades).trans finSumFinEquiv
  (Equiv.sumCongr threeGrades threeGrades).trans finSumFinEquiv

theorem fin_three_counts :
    Fintype.card (RealCarrier (Fin 3)) = 18 ∧ Fintype.card MajoranaOperatorLeg = 6 ∧
    Fintype.card (Bool × MajoranaOperatorLeg) = 12 ∧ 2*18*18-1 = 647 :=
  ⟨(Fintype.card_congr finThreeIndex).trans (Fintype.card_fin 18), by decide, by decide, by decide⟩

def FinThreeSignature (P : ChargedNeutralPacket (Fin 3)) : Prop :=
  EncodedLeptonSignature (Fin 3) finThreeIndex P 647

theorem reached_fin_three_cp (law : LocalLaw.LocalLawParameters)
    (h : SSMOriginalCurrentLawSource.History a s Ω n (Fin 3))
    (y : SSMOriginalCurrentLawSource.Source a s Ω n (Fin 3))
    (reached : SSMOriginalCurrentLawSource.run a s Ω n (Fin 3) h.program h.original = some y)
    (P : ChargedNeutralPacket (Fin 3)) (joint : JointAnswers a s Ω n (Fin 3) law h P) :
    StoredLeptonMaps (Fin 3) y.original.basis P ∧ FinThreeSignature P :=
  ⟨reached_stored_maps a s Ω n (Fin 3) law h y reached P joint,
    reached_full_signature a s Ω n (Fin 3) law h y reached P joint 18 (by decide) finThreeIndex⟩

/-- Read the complex trace of any of the words allowed by the original bound.
    Its letters are the two Hermitian encodings of all six original operators. -/
theorem reached_fin_three_word (law : LocalLaw.LocalLawParameters)
    (h : SSMOriginalCurrentLawSource.History a s Ω n (Fin 3))
    (y : SSMOriginalCurrentLawSource.Source a s Ω n (Fin 3))
    (reached : SSMOriginalCurrentLawSource.run a s Ω n (Fin 3) h.program h.original = some y)
    (P : ChargedNeutralPacket (Fin 3)) (joint : JointAnswers a s Ω n (Fin 3) law h P)
    (w : List (Bool × MajoranaOperatorLeg)) (withinBound : w.length ≤ 647) :
    (FiniteFamilies.word (realHermitianEncoding (finiteCoordinateRealPacket finThreeIndex P.lepton.val)) w).trace =
      (FiniteFamilies.word (realHermitianEncoding (finiteCoordinateRealPacket finThreeIndex
        (conjugateMajoranaCoefficients P.lepton).val)) w).trace :=
  (reached_fin_three_cp a s Ω n law h y reached P joint).2 w withinBound

end AASC.SMOriginalLeptonSignature171

namespace AASC.SMOriginalLeptonHistories171

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration AASCMetricityOriginalAssembly
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates
open AASCKleinGordon.StructuralSM.PhysicalOperative AASCKleinGordon.StructuralSM.BosonicJet
open AASC.SMOriginalAttainment169 AASC.SMOriginalMetricRange169
open AASC.SMOriginalWeakCPPreparations170 AASC.SMOriginalLeptonMaps171
open AASC.SMOriginalLeptonSignature171 SSMOriginalCurrentLawCanonical

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.observe a s Ω n I
local notation "Ans" => SSMOriginalCurrentLawQuestions.answers a s Ω n I
local notation "FirstFail" => SSMOriginalCurrentLawCanonical.historyFirstFailure a s Ω n I

/-- Both native family calls read the measured lepton matrices, with their source and target labels. -/
def LeptonArrows (law : LocalLaw.LocalLawParameters) (h : Hist) (P : ChargedNeutralPacket I) : Prop :=
  Ans law h (.original (.old (.original (.family (.generator .chargedLepton))))) =
    some (.ok (.arrow .chargedRight .leptonLeft P.lepton.val.charged)) ∧
  Ans law h (.original (.old (.original (.family (.generator .weinberg))))) =
    some (.ok (.arrow .leptonLeft .leptonDual P.lepton.val.neutral))

theorem reached_lepton_arrows (law : LocalLaw.LocalLawParameters) (h : Hist) (y : Src)
    (reached : Run h.program h.original = some y) (P : ChargedNeutralPacket I)
    (joint : JointAnswers a s Ω n I law h P) : LeptonArrows a s Ω n I law h P := by
  rw [(joint_answers_iff_endpoint a s Ω n I law h y reached P).mp joint]
  constructor
  · rw [SSMOriginalCurrentLawQuestions.actual_question_response_is_partial_endpoint, reached, Option.map_some]
    apply congrArg some
    exact (original_family_coordinate_covariance y.original.phases
      (fixedFamilyParameters a s Ω n I law y.original) y.original.basis.familyBasis
      (.generator .chargedLepton)).trans (by rfl)
  · rw [SSMOriginalCurrentLawQuestions.actual_question_response_is_partial_endpoint, reached, Option.map_some]
    exact congrArg some (actual_same_source_weinberg_receiving_square a s Ω n I law y.original)

/-- The original five-unitary action on both coefficient sectors, with the original
    entrywise conjugates as targets. -/
def PacketCP (P : ChargedNeutralPacket I) : Prop :=
  ∃ g : FiveUnitaryCoefficientGroup I,
    g • P = ⟨conjugateDiracPair P.quark, conjugateMajoranaCoefficients P.lepton⟩

theorem uniform_packet_cp_iff_quark (law : LocalLaw.LocalLawParameters)
    (z : EdgePhases I) (μ : {r : ℝ // 0 < r}) (g : FiveUnitaryCoefficientGroup I) :
    let P := g • uniformWeinbergPacket z μ.val law.higgsV
    PacketCP I P ↔ YukawaWeakCP P.quark := by
  intro P
  constructor
  · rintro ⟨k, both⟩
    exact ⟨k.1, congrArg ChargedNeutralPacket.quark both⟩
  · rintro ⟨q, quark⟩
    obtain ⟨L, r, charged, neutral⟩ := uniform_cp_exists I law z μ g
    refine ⟨(q, L, r), ChargedNeutralPacket.ext quark (Subtype.ext ?_)⟩
    exact MajoranaPair.ext charged neutral

theorem measured_packet_cp_iff_quark (law : LocalLaw.LocalLawParameters) (h : Hist) (y : Src)
    (reached : Run h.program h.original = some y) (P : ChargedNeutralPacket I)
    (joint : JointAnswers a s Ω n I law h P) : PacketCP I P ↔ YukawaWeakCP P.quark := by
  have packet := ((joint_answers_iff_endpoint a s Ω n I law h y reached P).mp joint).trans
    (endpoint_uniform_packet a s Ω n I law y)
  rw [packet]
  exact uniform_packet_cp_iff_quark I law y.original.phases y.original.massScale (basisFive I y.original.basis)

/-- Three-generation evidence on the same history, including the registered arrows,
    coefficient equations, bounded signature, and exact reached source operands. -/
def LicensedLeptonTest (law : LocalLaw.LocalLawParameters)
    (h : SSMOriginalCurrentLawSource.History a s Ω n (Fin 3)) (p : CoordinatePoint)
    (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p) (target : AdmittedMetricTarget Ω)
    (z : EdgePhases (Fin 3)) (μ : {r : ℝ // 0 < r}) (g : FiveUnitaryCoefficientGroup (Fin 3))
    (P : ChargedNeutralPacket (Fin 3)) : Prop :=
  ∃ y : SSMOriginalCurrentLawSource.Source a s Ω n (Fin 3),
    SSMOriginalCurrentLawSource.run a s Ω n (Fin 3) h.program h.original = some y ∧
    SSMOriginalCurrentLawCanonical.historyFirstFailure a s Ω n (Fin 3) h = none ∧
    constructedLicensing (task a s Ω n (Fin 3) law) h (some (originalEHActMetric target.val)) ∧
    y.original.old.data.metric = target ∧ y.point = p ∧ HEq y.inDomain hp ∧ HEq y.connection A ∧ HEq y.higgs H ∧
    y.original.phases = z ∧ y.original.massScale = μ ∧ y.original.basis = originalFamilyBasisOfFive g ∧
    JointAnswers a s Ω n (Fin 3) law h P ∧ LeptonArrows a s Ω n (Fin 3) law h P ∧
    StoredLeptonMaps (Fin 3) y.original.basis P ∧ FinThreeSignature P

theorem tested_history_has_lepton_cp (law : LocalLaw.LocalLawParameters) (p : CoordinatePoint)
    (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p) (target : AdmittedMetricTarget Ω)
    (z : EdgePhases (Fin 3)) (μ : {r : ℝ // 0 < r}) (g : FiveUnitaryCoefficientGroup (Fin 3)) :
    let P := g • uniformWeinbergPacket z μ.val law.higgsV
    let h := testedHistory a s Ω n (Fin 3) p hp A H target z μ g
    LicensedLeptonTest a s Ω n law h p hp A H target z μ g P := by
  intro P h
  let base := preparedHistory a s Ω n (Fin 3) z (originalFamilyBasisOfFive g) μ p hp A H
  let y := metricEndpoint a s Ω n (Fin 3) base.original target
  obtain ⟨reached, noFailure, licence, sameTarget, joint⟩ :=
    prepared_target_history a s Ω n (Fin 3) law p hp A H target z μ g
  have cp := reached_fin_three_cp a s Ω n law h y reached P joint
  exact ⟨y, reached, noFailure, licence, sameTarget, rfl, HEq.rfl, HEq.rfl, HEq.rfl,
    rfl, rfl, rfl, joint, reached_lepton_arrows a s Ω n (Fin 3) law h y reached P joint, cp⟩

/-- Quark phase data do not enter the uniform lepton projection or the original linked lepton action. -/
theorem phase_change_preserves_leptons (law : LocalLaw.LocalLawParameters)
    (z w : EdgePhases I) (μ : {r : ℝ // 0 < r}) (g : FiveUnitaryCoefficientGroup I) :
    (g • uniformWeinbergPacket z μ.val law.higgsV).lepton =
      (g • uniformWeinbergPacket w μ.val law.higgsV).lepton := rfl

theorem same_two_histories_lepton_and_quark_cp (law : LocalLaw.LocalLawParameters)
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
      LicensedLeptonTest a s Ω n law hI p hp A H target zI μ g PI ∧
      LicensedLeptonTest a s Ω n law hR p hp A H target zR μ g PR ∧ PI.lepton = PR.lepton ∧
      ¬YukawaWeakCP PI.quark ∧ YukawaWeakCP PR.quark ∧ ¬PacketCP (Fin 3) PI ∧ PacketCP (Fin 3) PR := by
  intro zI zR PI PR hI hR
  obtain ⟨measI, measR, quarkI, quarkR⟩ := imaginary_and_real_preparations a s Ω n law p hp A H target μ g
  exact ⟨measI, measR, tested_history_has_lepton_cp a s Ω n law p hp A H target zI μ g,
    tested_history_has_lepton_cp a s Ω n law p hp A H target zR μ g,
    phase_change_preserves_leptons (Fin 3) law zI zR μ g, quarkI, quarkR,
    fun both => quarkI ((uniform_packet_cp_iff_quark (Fin 3) law zI μ g).mp both),
    (uniform_packet_cp_iff_quark (Fin 3) law zR μ g).mpr quarkR⟩

theorem first_failure_blocks_lepton_arrows (law : LocalLaw.LocalLawParameters) (h : Hist)
    (q : ℕ) (failed : FirstFail h = some q) (suffix : SSMOriginalCurrentLawSource.Word Ω n)
    (m : Option MetricField) :
    let k := SSMOriginalCurrentLawSource.append a s Ω n I h suffix
    FirstFail k = some q ∧
      Ans law k (.original (.old (.original (.family (.generator .chargedLepton))))) = none ∧
      Ans law k (.original (.old (.original (.family (.generator .weinberg))))) = none ∧
      (∀ P : ChargedNeutralPacket I, ¬LeptonArrows a s Ω n I law k P) ∧
      ¬constructedLicensing (task a s Ω n I law) k m := by
  intro k
  obtain ⟨kept, _, _, _, unlicensed⟩ :=
    first_failure_excludes_joint_measurement a s Ω n I law h q failed suffix m
  have stopped : Run k.program k.original = none := by
    cases reached : Run k.program k.original with
    | none => rfl
    | some y =>
      have ok : FirstFail k = none :=
        (SSMOriginalCurrentLawSource.actual_no_failure_iff_endpoint a s Ω n I _ _).mpr ⟨y,reached⟩
      have impossible : (some q : Option ℕ) = none := kept.symm.trans ok
      cases impossible
  have absent (question : SSMOriginalCurrentLawQuestions.CompleteQuestion Ω n I) :
      Ans law k question = none := by
    simp only [SSMOriginalCurrentLawQuestions.answers, stopped, Option.map_none]
  refine ⟨kept, absent _, absent _, ?_, unlicensed⟩
  intro P returned
  have impossible :=
    (absent (.original (.old (.original (.family (.generator .chargedLepton)))))).symm.trans returned.1
  cases impossible

end AASC.SMOriginalLeptonHistories171

#check AASC.SMOriginalLeptonMaps171.uniform_charged_real_entry
#print axioms AASC.SMOriginalLeptonMaps171.uniform_charged_real_entry
#check AASC.SMOriginalLeptonMaps171.uniform_neutral_real_entry
#print axioms AASC.SMOriginalLeptonMaps171.uniform_neutral_real_entry
#check AASC.SMOriginalLeptonMaps171.uniform_base_real
#print axioms AASC.SMOriginalLeptonMaps171.uniform_base_real
#check AASC.SMOriginalLeptonMaps171.conjugateLeptonBasis
#print axioms AASC.SMOriginalLeptonMaps171.conjugateLeptonBasis
#check AASC.SMOriginalLeptonMaps171.conjugate_on_basis
#print axioms AASC.SMOriginalLeptonMaps171.conjugate_on_basis
#check AASC.SMOriginalLeptonMaps171.storedCPUnitary
#print axioms AASC.SMOriginalLeptonMaps171.storedCPUnitary
#check AASC.SMOriginalLeptonMaps171.stored_cp_square
#print axioms AASC.SMOriginalLeptonMaps171.stored_cp_square
#check AASC.SMOriginalLeptonMaps171.uniform_cp_action
#print axioms AASC.SMOriginalLeptonMaps171.uniform_cp_action
#check AASC.SMOriginalLeptonMaps171.uniform_compatible_maps
#print axioms AASC.SMOriginalLeptonMaps171.uniform_compatible_maps
#check AASC.SMOriginalLeptonMaps171.uniform_cp_exists
#print axioms AASC.SMOriginalLeptonMaps171.uniform_cp_exists
#check AASC.SMOriginalLeptonSignature171.StoredLeptonMaps
#print axioms AASC.SMOriginalLeptonSignature171.StoredLeptonMaps
#check AASC.SMOriginalLeptonSignature171.EncodedLeptonSignature
#print axioms AASC.SMOriginalLeptonSignature171.EncodedLeptonSignature
#check AASC.SMOriginalLeptonSignature171.reached_stored_maps
#print axioms AASC.SMOriginalLeptonSignature171.reached_stored_maps
#check AASC.SMOriginalLeptonSignature171.reached_whole_operator_arrow
#print axioms AASC.SMOriginalLeptonSignature171.reached_whole_operator_arrow
#check AASC.SMOriginalLeptonSignature171.reached_full_signature
#print axioms AASC.SMOriginalLeptonSignature171.reached_full_signature
#check AASC.SMOriginalLeptonSignature171.licensed_endpoint_signature
#print axioms AASC.SMOriginalLeptonSignature171.licensed_endpoint_signature
#check AASC.SMOriginalLeptonSignature171.finThreeIndex
#print axioms AASC.SMOriginalLeptonSignature171.finThreeIndex
#check AASC.SMOriginalLeptonSignature171.fin_three_counts
#print axioms AASC.SMOriginalLeptonSignature171.fin_three_counts
#check AASC.SMOriginalLeptonSignature171.FinThreeSignature
#print axioms AASC.SMOriginalLeptonSignature171.FinThreeSignature
#check AASC.SMOriginalLeptonSignature171.reached_fin_three_cp
#print axioms AASC.SMOriginalLeptonSignature171.reached_fin_three_cp
#check AASC.SMOriginalLeptonSignature171.reached_fin_three_word
#print axioms AASC.SMOriginalLeptonSignature171.reached_fin_three_word
#check AASC.SMOriginalLeptonHistories171.LeptonArrows
#print axioms AASC.SMOriginalLeptonHistories171.LeptonArrows
#check AASC.SMOriginalLeptonHistories171.reached_lepton_arrows
#print axioms AASC.SMOriginalLeptonHistories171.reached_lepton_arrows
#check AASC.SMOriginalLeptonHistories171.PacketCP
#print axioms AASC.SMOriginalLeptonHistories171.PacketCP
#check AASC.SMOriginalLeptonHistories171.uniform_packet_cp_iff_quark
#print axioms AASC.SMOriginalLeptonHistories171.uniform_packet_cp_iff_quark
#check AASC.SMOriginalLeptonHistories171.measured_packet_cp_iff_quark
#print axioms AASC.SMOriginalLeptonHistories171.measured_packet_cp_iff_quark
#check AASC.SMOriginalLeptonHistories171.LicensedLeptonTest
#print axioms AASC.SMOriginalLeptonHistories171.LicensedLeptonTest
#check AASC.SMOriginalLeptonHistories171.tested_history_has_lepton_cp
#print axioms AASC.SMOriginalLeptonHistories171.tested_history_has_lepton_cp
#check AASC.SMOriginalLeptonHistories171.phase_change_preserves_leptons
#print axioms AASC.SMOriginalLeptonHistories171.phase_change_preserves_leptons
#check AASC.SMOriginalLeptonHistories171.same_two_histories_lepton_and_quark_cp
#print axioms AASC.SMOriginalLeptonHistories171.same_two_histories_lepton_and_quark_cp
#check AASC.SMOriginalLeptonHistories171.first_failure_blocks_lepton_arrows
#print axioms AASC.SMOriginalLeptonHistories171.first_failure_blocks_lepton_arrows
