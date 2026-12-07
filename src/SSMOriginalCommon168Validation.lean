import SSMOriginalCurrent167Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalCommonPolynomial168

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace AASCMetricConstruction
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.GradedGauge AASCKleinGordon.StructuralSM.CustodialFamilyReception
open AASCKleinGordon.StructuralSM.BosonicJet AASCKleinGordon.StructuralSM.CommonBosonicJet
open AASCKleinGordon.StructuralSM.CommonBosonicDensity

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.observe a s Ω n I
local notation "Act" => AASC.SMOriginalCurrentLicense165.changeSource a s Ω n I

/-- The components in the original Yang--Mills scalar are retained individually,
    together with the actual metric operand and the full pointed fields. -/
theorem bosonic_inputs_retained (law : LocalLaw.LocalLawParameters) (g : Five) (x : Src) :
    let z := Act g x
    z.original.old.data.metric = x.original.old.data.metric ∧
      z.point = x.point ∧ HEq z.inDomain x.inDomain ∧
      HEq z.connection x.connection ∧ HEq z.higgs x.higgs ∧
      sameEHMetric a s Ω n I z = sameEHMetric a s Ω n I x ∧
      Read law z .yangMillsComponents = Read law x .yangMillsComponents := by
  exact ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩

/-- The complete bosonic polynomial depends on the retained metric, connection,
    three original Yang--Mills readings and the unchanged law parameters. -/
theorem bosonic_polynomial_retained (law : LocalLaw.LocalLawParameters) (g : Five) (x : Src) :
    sameEHBosonicPolynomial a s Ω n I law (Act g x) =
      sameEHBosonicPolynomial a s Ω n I law x := rfl

/-- Evaluate the equal even polynomials at the original formed Higgs and its
    own first jet. The real part is the registered bosonic density. -/
theorem formed_bosonic_readback (law : LocalLaw.LocalLawParameters) (g : Five) (x : Src) :
    let z := Act g x
    formedHiggsEvaluation z.point z.higgs (sameEHBosonicPolynomial a s Ω n I law z) =
        formedHiggsEvaluation x.point x.higgs (sameEHBosonicPolynomial a s Ω n I law x) ∧
      (formedHiggsEvaluation z.point z.higgs (sameEHBosonicPolynomial a s Ω n I law z)).re =
        Read law x .bosonicDensity := by
  intro z
  exact ⟨congrArg (fun P : HiggsJetPolynomial => formedHiggsEvaluation x.point x.higgs P)
      (bosonic_polynomial_retained a s Ω n I law g x),
    (actual_same_eh_bosonic_polynomial_readback a s Ω n I law z).trans (by rfl)⟩

/-- The actual family equivalence fixes the bosonic coefficient in the
    whole mixed algebra, with the exterior factor equal to its native unit. -/
theorem included_bosonic_pullback (law : LocalLaw.LocalLawParameters) (g : Five) (x : Src) :
    familyCommonEquiv I (originalFamilyBasisOfFive g)
      (commonSameEHBosonicLaw a s Ω n I law (Act g x)) =
      commonSameEHBosonicLaw a s Ω n I law x := by
  exact (actual_family_common_even_fixed I (originalFamilyBasisOfFive g)
      (sameEHBosonicPolynomial a s Ω n I law (Act g x))).trans
    (congrArg (commonHiggsCoefficient I) (bosonic_polynomial_retained a s Ω n I law g x))

/-- Pull the actual EH fermion law back after its original inclusion into the
    common ring. This includes both its kinetic and its charged terms. -/
theorem included_fermion_pullback (law : LocalLaw.LocalLawParameters) (g : Five) (x : Src) :
    familyCommonEquiv I (originalFamilyBasisOfFive g)
      (commonFermionLawInclude I (Read law (Act g x) .fermionPolynomial)) =
      commonFermionLawInclude I (Read law x .fermionPolynomial) := by
  exact (actual_family_common_first_law_square I (originalFamilyBasisOfFive g)
      (Read law (Act g x) .fermionPolynomial)).trans
    (congrArg (fun P : FermionJetLaw I => commonFermionLawInclude I P)
      (AASC.SMOriginalEHFamily165.fermion_reader_pullback a s Ω n I law g x))

/-- The registered common polynomial at the changed original source pulls
    back as a whole element of its native Higgs/fermion first-jet algebra. -/
theorem registered_common_pullback (law : LocalLaw.LocalLawParameters) (g : Five) (x : Src) :
    familyCommonEquiv I (originalFamilyBasisOfFive g)
      (Read law (Act g x) .commonPolynomial) = Read law x .commonPolynomial := by
  change familyCommonEquiv I (originalFamilyBasisOfFive g)
    (commonSameEHBosonicLaw a s Ω n I law (Act g x) +
      commonFermionLawInclude I (sameEHFermionPolynomial a s Ω n I (Act g x))) =
    commonSameEHBosonicLaw a s Ω n I law x +
      commonFermionLawInclude I (sameEHFermionPolynomial a s Ω n I x)
  rw [map_add]
  exact congrArg₂ (fun B F : CommonJetLaw I => B + F)
    (included_bosonic_pullback a s Ω n I law g x)
    (included_fermion_pullback a s Ω n I law g x)

end AASC.SMOriginalCommonPolynomial168

namespace AASC.SMOriginalFixedCommon168

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace AASCMetricConstruction
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.GradedGauge AASCKleinGordon.StructuralSM.CustodialFamilyReception
open AASCKleinGordon.StructuralSM.BosonicJet AASCKleinGordon.StructuralSM.CommonBosonicJet
open AASCKleinGordon.StructuralSM.CommonBosonicDensity
open AASCMetricityOriginalAssembly SSMOriginalCurrentLawCanonical
open AASC.SMOriginalCommonPolynomial168

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Yuk" => representedChargedParameters a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.observe a s Ω n I
local notation "Act" => AASC.SMOriginalCurrentLicense165.changeSource a s Ω n I
local notation "ActH" => AASC.SMOriginalCurrentLicense165.changeHistory a s Ω n I

/-- Use the retained bosonic summand, formed connection and admitted metric as
    reference data for the three original Dirac coefficient readers. -/
def recoverChargedAt (law : LocalLaw.LocalLawParameters) (x : Src)
    (P : CommonJetLaw I) : ChargedSM.YukawaParameters I :=
  let H := x.original.old.data.metric
  let K := fermionEHKineticDensity I H.val H.property x.point (fermionFormedConnection I x.point x.connection)
  let c : ℂ := nativeRealClockVolume (sameEHMetric a s Ω n I x)
  let B := commonSameEHBosonicLaw a s Ω n I law x
  physicalDiracCoefficients I (fermionJetLawRetract I
    (c⁻¹ • (commonFermionLawRetract I (P - B) - K)))

theorem registered_charged_readback (law : LocalLaw.LocalLawParameters) (x : Src) :
    recoverChargedAt a s Ω n I law x (Read law x .commonPolynomial) = Yuk x.original := by
  let H := x.original.old.data.metric
  let K := fermionEHKineticDensity I H.val H.property x.point (fermionFormedConnection I x.point x.connection)
  let c : ℂ := nativeRealClockVolume (sameEHMetric a s Ω n I x)
  let B := commonSameEHBosonicLaw a s Ω n I law x
  let J := fermionJetLawInclude I (physicalChargedLaw I (Yuk x.original))
  have positive : c ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (fermion_eh_volume_positive H.val H.property x.point))
  have stripB : B + commonFermionLawInclude I (K + c • J) - B =
      commonFermionLawInclude I (K + c • J) := by abel
  have stripK : K + c • J - K = c • J := by abel
  change physicalDiracCoefficients I (fermionJetLawRetract I (c⁻¹ •
    (commonFermionLawRetract I (B + commonFermionLawInclude I (K + c • J) - B) - K))) = _
  rw [stripB, actual_common_fermion_law_retraction, stripK, smul_smul, inv_mul_cancel₀ positive, one_smul]
  exact (congrArg (physicalDiracCoefficients I) (fermion_jet_law_retraction I
    (physicalChargedLaw I (Yuk x.original)))).trans (physical_dirac_coefficients_recover I _)

theorem retained_charged_reader (law : LocalLaw.LocalLawParameters) (g : Five) (x : Src) :
    recoverChargedAt a s Ω n I law (Act g x) = recoverChargedAt a s Ω n I law x := rfl

/-- Compare the two displayed polynomials before any pullback. -/
theorem displayed_common_eq_iff (law : LocalLaw.LocalLawParameters) (g : Five) (x : Src) :
    Read law (Act g x) .commonPolynomial = Read law x .commonPolynomial ↔
      Yuk (Act g x).original = Yuk x.original := by
  constructor
  · intro same
    have changed := registered_charged_readback a s Ω n I law (Act g x)
    rw [retained_charged_reader, same] at changed
    exact changed.symm.trans (registered_charged_readback a s Ω n I law x)
  · intro same
    let H := x.original.old.data.metric
    let K := fermionEHKineticDensity I H.val H.property x.point (fermionFormedConnection I x.point x.connection)
    let c : ℂ := nativeRealClockVolume (sameEHMetric a s Ω n I x)
    let B := commonSameEHBosonicLaw a s Ω n I law x
    exact congrArg (fun Y : ChargedSM.YukawaParameters I =>
      B + commonFermionLawInclude I (K + c • fermionJetLawInclude I (physicalChargedLaw I Y))) same

/-- Change the original quark-left family basis by minus the identity. -/
def quarkLeftSign : Five := ⟨⟨-1, 1, 1⟩, 1⟩

theorem sign_up_response (x : Src) :
    (Yuk (Act (quarkLeftSign I) x).original).up = -(Yuk x.original).up := by
  have changed := (actual_changed_source_charged_squares a s Ω n I (quarkLeftSign I) x.original).1
  refine changed.trans ?_
  let U : Matrix I I ℂ := (Yuk x.original).up
  change (-(1 : Matrix I I ℂ)) * U * star (1 : Matrix I I ℂ) = -U
  rw [star_one, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul]

variable [Nonempty I]

/-- The original up factor is a unit in every retained source basis, so this
    sign moves the displayed common polynomial and still gives its full pullback. -/
theorem sign_separates_display (law : LocalLaw.LocalLawParameters) (x : Src) :
    Read law (Act (quarkLeftSign I) x) .commonPolynomial ≠ Read law x .commonPolynomial ∧
      familyCommonEquiv I (originalFamilyBasisOfFive (quarkLeftSign I))
        (Read law (Act (quarkLeftSign I) x) .commonPolynomial) = Read law x .commonPolynomial := by
  refine ⟨?_, registered_common_pullback a s Ω n I law (quarkLeftSign I) x⟩
  intro same
  have Ysame := (displayed_common_eq_iff a s Ω n I law (quarkLeftSign I) x).mp same
  have upEq := congrArg (fun Y : ChargedSM.YukawaParameters I => Y.up) Ysame
  let U : Matrix I I ℂ := (Yuk x.original).up
  have negFixed : -U = U := (sign_up_response a s Ω n I x).symm.trans upEq
  have unit : IsUnit U :=
    (reexpressFamilyArrow_isUnit x.original.basis.familyBasis .upRight .quarkLeft upYukawa).mpr upYukawa_isUnit
  apply unit.ne_zero
  apply Matrix.ext
  intro i j
  exact CharZero.neg_eq_self_iff.mp (congrArg (fun M : Matrix I I ℂ => M i j) negFixed)

/-- Both registered answers are produced by the original licensed preparation
    with its supplied whole Higgs and connection at the same marked event. -/
theorem licensed_preparation_separates (law : LocalLaw.LocalLawParameters)
    (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
    (p : CoordinatePoint) (d : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p) :
    let h := preparedHistory a s Ω n I z F μ p d A H
    let g := quarkLeftSign I
    constructedLicensing (task a s Ω n I law) h (actualMetric a s Ω n I h) ∧
      constructedLicensing (task a s Ω n I law) (ActH g h) (actualMetric a s Ω n I h) ∧
      HEq (Act g h.original).higgs H ∧ HEq (Act g h.original).connection A ∧
      actualAnswers a s Ω n I law (ActH g h) (.original .commonPolynomial) ≠
        actualAnswers a s Ω n I law h (.original .commonPolynomial) ∧
      (actualAnswers a s Ω n I law (ActH g h) (.original .commonPolynomial)).map
        (fun P : CommonJetLaw I => familyCommonEquiv I (originalFamilyBasisOfFive g) P) =
        actualAnswers a s Ω n I law h (.original .commonPolynomial) := by
  intro h g
  have moved := sign_separates_display a s Ω n I law h.original
  refine ⟨actual_prepared_current_law_is_canonically_licensed a s Ω n I law z F μ p d A H,
    AASC.SMOriginalCurrentLicense165.original_preparation_license a s Ω n I law g z F μ p d A H,
    HEq.rfl, HEq.rfl, ?_, congrArg some moved.2⟩
  intro displayed
  exact moved.1 (Option.some.inj displayed)

end AASC.SMOriginalFixedCommon168

namespace AASC.SMOriginalCommonHistory168

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.CommonBosonicJet AASCKleinGordon.StructuralSM.CommonBosonicDensity
open AASCKleinGordon.StructuralSM.CustodialFamilyReception AASCKleinGordon.StructuralSM.GradedGauge
open AASCKleinGordon.StructuralSM.PhysicalOperative AASCKleinGordon.StructuralSM.BosonicJet
open AASCMetricConstruction AASCMetricityOriginalAssembly
open SSMOriginalCurrentLawSource SSMOriginalCurrentLawQuestions SSMOriginalCurrentLawCanonical
open AASC.SMOriginalCommonPolynomial168

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Append" => SSMOriginalCurrentLawSource.append a s Ω n I
local notation "HistAct" => AASC.SMOriginalCurrentLicense165.changeHistory a s Ω n I
local notation "Act" => AASC.SMOriginalCurrentLicense165.changeSource a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.observe a s Ω n I
local notation "Ans" => SSMOriginalCurrentLawCanonical.actualAnswers a s Ω n I
local notation "FirstFail" => SSMOriginalCurrentLawCanonical.historyFirstFailure a s Ω n I
local notation "Edge" => SSMOriginalCurrentLawCanonical.continuationEdge a s Ω n I
local notation "Pull" => familyCommonEquiv I
local notation "FiveBasis" => originalFamilyBasisOfFive

/-- Both terms are read before summing, at the endpoint returned by the original partial run. -/
def reachedTerms (law : LocalLaw.LocalLawParameters) (h : Hist) :
    Option (HiggsJetPolynomial × FermionJetLaw I) :=
  (Run h.program h.original).map (fun z =>
    (sameEHBosonicPolynomial a s Ω n I law z, sameEHFermionPolynomial a s Ω n I z))

theorem assembled_registered_answer (law : LocalLaw.LocalLawParameters) (h : Hist) :
    (reachedTerms a s Ω n I law h).map
      (fun t => commonHiggsCoefficient I t.1 + commonFermionLawInclude I t.2) =
      Ans law h (.original .commonPolynomial) := by
  change ((Run h.program h.original).map _).map _ = (Run h.program h.original).map _
  cases Run h.program h.original <;> rfl

theorem reached_terms_pullback (law : LocalLaw.LocalLawParameters) (g : Five) (h : Hist) :
    (reachedTerms a s Ω n I law (HistAct g h)).map
      (fun t => (t.1, familyFirstLawEquiv I (FiveBasis g) t.2)) =
      reachedTerms a s Ω n I law h := by
  change ((Run h.program (Act g h.original)).map _).map _ = (Run h.program h.original).map _
  rw [AASC.SMOriginalCurrentLicense165.whole_run]
  cases Run h.program h.original with
  | none => rfl
  | some z =>
    exact congrArg some (Prod.ext (bosonic_polynomial_retained a s Ω n I law g z)
      (AASC.SMOriginalEHFamily165.fermion_reader_pullback a s Ω n I law g z))

theorem history_common_pullback (law : LocalLaw.LocalLawParameters) (g : Five) (h : Hist) :
    (Ans law (HistAct g h) (.original .commonPolynomial)).map
      (fun p => Pull (FiveBasis g) p) = Ans law h (.original .commonPolynomial) := by
  change ((Run h.program (Act g h.original)).map (fun z => Read law z .commonPolynomial)).map _ =
    (Run h.program h.original).map (fun z => Read law z .commonPolynomial)
  rw [AASC.SMOriginalCurrentLicense165.whole_run]
  cases Run h.program h.original with
  | none => rfl
  | some z => exact congrArg some (registered_common_pullback a s Ω n I law g z)

/-- The comparison acts on the original answer graph, for every supplied optional value. -/
theorem original_answer_graph_iff (law : LocalLaw.LocalLawParameters) (g : Five) (h : Hist)
    (v : Option (CommonJetLaw I)) :
    (task a s Ω n I law).originalAnswer (HistAct g h) (.inr (.original .commonPolynomial)) v ↔
    (task a s Ω n I law).originalAnswer h (.inr (.original .commonPolynomial))
      (v.map (fun p => Pull (FiveBasis g) p)) := by
  let e := Pull (FiveBasis g)
  let q : CompleteQuestion Ω n I := .original .commonPolynomial
  change v = Ans law (HistAct g h) q ↔ v.map (fun p => e p) = Ans law h q
  have square := history_common_pullback a s Ω n I law g h
  constructor
  · rintro rfl
    exact square
  · intro pulled
    have both : v.map (fun p => e p) =
        (Ans law (HistAct g h) q).map (fun p => e p) := pulled.trans square.symm
    have inverse (w : Option (CommonJetLaw I)) :
        (w.map (fun p => e p)).map (fun p => e.symm p) = w := by
      cases w with
      | none => rfl
      | some p => exact congrArg some (e.symm_apply_apply p)
    exact (inverse v).symm.trans ((congrArg (Option.map (fun p => e.symm p)) both).trans
      (inverse (Ans law (HistAct g h) q)))

private theorem change_on_edge (g : Five) (h k : Hist) (b c : Bool) (w : Word Ω n)
    (issued : Edge (h,b) w (k,c)) : Edge (HistAct g h,b) w (HistAct g k,c) := by
  obtain ⟨appended, z, reached⟩ := issued
  refine ⟨congrArg (HistAct g) appended, Act g z, ?_⟩
  change Run (h.program ++ w) (Act g h.original) = some (Act g z)
  rw [AASC.SMOriginalCurrentLicense165.whole_run, reached]
  rfl

/-- Transport and reflection of an original licensed continuation at unchanged flags and word. -/
theorem continuation_warrant_iff (g : Five) (h k : Hist) (b c : Bool) (w : Word Ω n) :
    Edge (HistAct g h,b) w (HistAct g k,c) ↔ Edge (h,b) w (k,c) := by
  refine ⟨fun issued => ?_, change_on_edge a s Ω n I g h k b c w⟩
  have back := change_on_edge a s Ω n I g⁻¹ (HistAct g h) (HistAct g k) b c w issued
  simpa only [← AASC.SMOriginalCurrentLicense165.history_composition, inv_mul_cancel,
    AASC.SMOriginalCurrentLicense165.history_one] using back

/-- A licensed endpoint jointly provides both terms, the complete field operands and the answer.
The metric is the one projected at that endpoint. -/
theorem licensed_joint_terms (law : LocalLaw.LocalLawParameters) (g : Five) (h : Hist)
    (m : Option MetricField) (licensed : constructedLicensing (task a s Ω n I law) h m) :
    ∃ z : Src, Run h.program h.original = some z ∧ Run h.program (Act g h.original) = some (Act g z) ∧
      (z.point = h.original.point ∧ HEq z.connection h.original.connection ∧ HEq z.higgs h.original.higgs) ∧
      m = some (currentMetric a s Ω n I (neutralToRaw a s Ω n I z.original)) ∧
      constructedLicensing (task a s Ω n I law) (HistAct g h) m ∧
      reachedTerms a s Ω n I law h =
        some (sameEHBosonicPolynomial a s Ω n I law z, sameEHFermionPolynomial a s Ω n I z) ∧
      Ans law h (.original .commonPolynomial) = some
        (Pull (FiveBasis g) (Read law (Act g z) .commonPolynomial)) := by
  obtain ⟨z, reached, metric⟩ := licensed_current_law_metric_has_actual_endpoint a s Ω n I law h m licensed
  refine ⟨z, reached, ?_, AASC.SMOriginalCurrentHistory167.reached_operands a s Ω n I _ _ _ reached,
    metric, (AASC.SMOriginalCurrentLicense165.original_metric_license a s Ω n I law g h m).mpr licensed,
    ?_, ?_⟩
  · rw [AASC.SMOriginalCurrentLicense165.whole_run, reached]
    rfl
  · unfold reachedTerms
    rw [reached]
    rfl
  · change (Run h.program h.original).map (fun y => Read law y .commonPolynomial) = _
    rw [reached, Option.map_some]
    exact congrArg some (registered_common_pullback a s Ω n I law g z).symm

/-- A real first failure stays at its original index on every extension, suppresses both terms,
and precludes a later original metric licence in either presentation. -/
theorem failed_prefix_joint_readback (law : LocalLaw.LocalLawParameters) (g : Five) (h : Hist)
    (j : ℕ) (failed : FirstFail h = some j) (w : Word Ω n) (m : Option MetricField) :
    let k := Append h w
    FirstFail k = some j ∧ FirstFail (HistAct g k) = some j ∧
      reachedTerms a s Ω n I law k = none ∧ reachedTerms a s Ω n I law (HistAct g k) = none ∧
      ¬constructedLicensing (task a s Ω n I law) k m ∧
      ¬constructedLicensing (task a s Ω n I law) (HistAct g k) m := by
  let k := Append h w
  have failedK : FirstFail k = some j := (actual_failed_occurrence_is_not_relicensed
    a s Ω n I h j failed w).1
  have changed : FirstFail (HistAct g k) = some j :=
    (AASC.SMOriginalCurrentHistory167.future_first_failure a s Ω n I g h w).trans failedK
  have empty : Run k.program k.original = none := by
    cases found : Run k.program k.original with
    | none => rfl
    | some z =>
      have ok : FirstFail k = none :=
        (actual_no_failure_iff_endpoint a s Ω n I k.program k.original).mpr ⟨z, found⟩
      have impossible : (some j : Option ℕ) = none := failedK.symm.trans ok
      cases impossible
  have dropped := failed_mixed_occurrence_has_no_metric_license a s Ω n I law h j failed w m
  refine ⟨failedK, changed, ?_, ?_, dropped, fun l =>
    dropped ((AASC.SMOriginalCurrentLicense165.original_metric_license a s Ω n I law g k m).mp l)⟩
  · unfold reachedTerms
    rw [empty]
    rfl
  · change (Run k.program (Act g k.original)).map _ = none
    rw [AASC.SMOriginalCurrentLicense165.whole_run, empty]
    rfl

/-- The original prepared source supplies an actual positive instance at the occupied connection. -/
theorem prepared_occupied_common (law : LocalLaw.LocalLawParameters) (g : Five)
    (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r}) :
    let h := preparedHistory a s ⊤ 1 I z F μ 0 (by trivial)
      (AASCKleinGordon.StructuralSM.PhysicalOperative.occupiedConnectionAt 0) AASC.SMOriginalMarkedHiggs166.quadraticHiggs
    let m := actualMetric a s ⊤ 1 I h
    constructedLicensing (task a s ⊤ 1 I law) h m ∧
      constructedLicensing (task a s ⊤ 1 I law)
        (AASC.SMOriginalCurrentLicense165.changeHistory a s ⊤ 1 I g h) m ∧
      actualAnswers a s ⊤ 1 I law h (.original .commonPolynomial) = some
        (Pull (FiveBasis g) (observe a s ⊤ 1 I law
          (AASC.SMOriginalCurrentLicense165.changeSource a s ⊤ 1 I g h.original) .commonPolynomial)) := by
  intro h m
  refine ⟨actual_prepared_current_law_is_canonically_licensed a s ⊤ 1 I law z F μ 0 (by trivial) _ _,
    AASC.SMOriginalCurrentLicense165.original_preparation_license a s ⊤ 1 I law g z F μ 0
      (by trivial) _ _, ?_⟩
  exact congrArg some (registered_common_pullback a s ⊤ 1 I law g h.original).symm

end AASC.SMOriginalCommonHistory168

#check AASC.SMOriginalCommonPolynomial168.bosonic_inputs_retained
#print axioms AASC.SMOriginalCommonPolynomial168.bosonic_inputs_retained
#check AASC.SMOriginalCommonPolynomial168.bosonic_polynomial_retained
#print axioms AASC.SMOriginalCommonPolynomial168.bosonic_polynomial_retained
#check AASC.SMOriginalCommonPolynomial168.formed_bosonic_readback
#print axioms AASC.SMOriginalCommonPolynomial168.formed_bosonic_readback
#check AASC.SMOriginalCommonPolynomial168.included_bosonic_pullback
#print axioms AASC.SMOriginalCommonPolynomial168.included_bosonic_pullback
#check AASC.SMOriginalCommonPolynomial168.included_fermion_pullback
#print axioms AASC.SMOriginalCommonPolynomial168.included_fermion_pullback
#check AASC.SMOriginalCommonPolynomial168.registered_common_pullback
#print axioms AASC.SMOriginalCommonPolynomial168.registered_common_pullback
#check AASC.SMOriginalFixedCommon168.recoverChargedAt
#print axioms AASC.SMOriginalFixedCommon168.recoverChargedAt
#check AASC.SMOriginalFixedCommon168.registered_charged_readback
#print axioms AASC.SMOriginalFixedCommon168.registered_charged_readback
#check AASC.SMOriginalFixedCommon168.retained_charged_reader
#print axioms AASC.SMOriginalFixedCommon168.retained_charged_reader
#check AASC.SMOriginalFixedCommon168.displayed_common_eq_iff
#print axioms AASC.SMOriginalFixedCommon168.displayed_common_eq_iff
#check AASC.SMOriginalFixedCommon168.quarkLeftSign
#print axioms AASC.SMOriginalFixedCommon168.quarkLeftSign
#check AASC.SMOriginalFixedCommon168.sign_up_response
#print axioms AASC.SMOriginalFixedCommon168.sign_up_response
#check AASC.SMOriginalFixedCommon168.sign_separates_display
#print axioms AASC.SMOriginalFixedCommon168.sign_separates_display
#check AASC.SMOriginalFixedCommon168.licensed_preparation_separates
#print axioms AASC.SMOriginalFixedCommon168.licensed_preparation_separates
#check AASC.SMOriginalCommonHistory168.reachedTerms
#print axioms AASC.SMOriginalCommonHistory168.reachedTerms
#check AASC.SMOriginalCommonHistory168.assembled_registered_answer
#print axioms AASC.SMOriginalCommonHistory168.assembled_registered_answer
#check AASC.SMOriginalCommonHistory168.reached_terms_pullback
#print axioms AASC.SMOriginalCommonHistory168.reached_terms_pullback
#check AASC.SMOriginalCommonHistory168.history_common_pullback
#print axioms AASC.SMOriginalCommonHistory168.history_common_pullback
#check AASC.SMOriginalCommonHistory168.original_answer_graph_iff
#print axioms AASC.SMOriginalCommonHistory168.original_answer_graph_iff
#check AASC.SMOriginalCommonHistory168.continuation_warrant_iff
#print axioms AASC.SMOriginalCommonHistory168.continuation_warrant_iff
#check AASC.SMOriginalCommonHistory168.licensed_joint_terms
#print axioms AASC.SMOriginalCommonHistory168.licensed_joint_terms
#check AASC.SMOriginalCommonHistory168.failed_prefix_joint_readback
#print axioms AASC.SMOriginalCommonHistory168.failed_prefix_joint_readback
#check AASC.SMOriginalCommonHistory168.prepared_occupied_common
#print axioms AASC.SMOriginalCommonHistory168.prepared_occupied_common
