import SSMOriginalProfileStabilizer175Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalConjugatePacket176

open AASCKleinGordon AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates
open AASC.SMOriginalCochain174 AASC.SMOriginalQuarkBasis170 AASC.SMOriginalLeptonMaps171
open scoped ComplexOrder MatrixOrder

variable (I : Type)

/-- Reissue the comparison with its two source labels in the opposite order. -/
def reverseCochain (c : ComparisonCochain I PhaseAdditive) : ComparisonCochain I PhaseAdditive where
  value i j := c.value j i
  diagonal i := c.diagonal i
  reverse i j := c.reverse j i

variable [Fintype I] [DecidableEq I]

local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Packet" => ChargedNeutralPacket I
local notation "Scale" => {r : ℝ // 0 < r}

theorem reverse_phases (c : ComparisonCochain I PhaseAdditive) :
    cochainPhases (reverseCochain I c) = conjugatePhases (cochainPhases c) := by
  apply edgePhases_ext
  funext i j
  exact (cochainPhases c).reversal i j

theorem reverse_fixed_iff (c : ComparisonCochain I PhaseAdditive) :
    c = reverseCochain I c ↔ ∀ i j, ((cochainPhases c).value i j).im = 0 := by
  rw [← produced_phases_iff I c (reverseCochain I c), reverse_phases]
  constructor
  · intro same i j
    exact Complex.conj_eq_iff_im.mp (congrArg (fun z : EdgePhases I => z.value i j) same).symm
  · intro real
    apply edgePhases_ext
    funext i j
    exact (Complex.conj_eq_iff_im.mpr (real i j)).symm

def barFive (g : Five) : Five := (conjugateQuarkBasis I g.1, conjugateLeptonBasis I g.2)

def barPacket (P : Packet) : Packet :=
  ⟨conjugateDiracPair P.quark, conjugateMajoranaCoefficients P.lepton⟩

/-- Take the positive factor of the reversed response. Entry conjugation
    preserves positivity, and the original two Gram receipts fix its square. -/
theorem conjugate_down_factor (z : EdgePhases I) :
    uniformChargedFactor (conjugatePhases z) = TraceSeparation.entryConj (uniformChargedFactor z) := by
  let D := uniformChargedFactor (conjugatePhases z)
  let E := TraceSeparation.entryConj (uniformChargedFactor z)
  have hD : 0 ≤ D := CFC.sqrt_nonneg (uniformChargedResponse (conjugatePhases z))
  have hE : 0 ≤ E := entryConj_nonneg _ (CFC.sqrt_nonneg (uniformChargedResponse z))
  have sD : star D = D := hD.isSelfAdjoint
  have sE : star E = E := hE.isSelfAdjoint
  have gram : D * star D = E * star E := by
    calc
      D * star D = uniformChargedResponse (conjugatePhases z) := uniformChargedFactor_receipt _
      _ = TraceSeparation.entryConj (uniformChargedResponse z) := uniformResponse_conjugatePhases z
      _ = E * star E := by
        rw [← uniformChargedFactor_receipt z, TraceSeparation.entryConj_mul, GenerationPacket.entryConj_star]
  exact (CFC.mul_self_eq_mul_self_iff D E hD hE).mp (by simpa only [sD, sE] using gram)

/-- The chart uses conjugated quark and lepton unitaries. The neutral row
    remains the linked-dual congruence of the same lepton-left unitary. -/
theorem bar_packet_chart (g : Five) (P : Packet) :
    barPacket I (g • P) = barFive I g • barPacket I P :=
  ChargedNeutralPacket.ext (conjugate_pair_on_basis I g.1 P.quark) (conjugate_on_basis I g.2 P.lepton)

theorem conjugate_uniform_packet (law : LocalLaw.LocalLawParameters) (z : EdgePhases I) (μ : Scale) :
    uniformWeinbergPacket (conjugatePhases z) μ.val law.higgsV =
      barPacket I (uniformWeinbergPacket z μ.val law.higgsV) := by
  have up : upYukawa (I := I) = TraceSeparation.entryConj (upYukawa (I := I)) := by
    apply Matrix.ext
    intro i j
    by_cases same : i = j
    · subst j
      simp [upYukawa, TraceSeparation.entryConj]
    · simp [upYukawa, TraceSeparation.entryConj, Matrix.diagonal, same]
  apply ChargedNeutralPacket.ext
  · exact congrArg₂ Flavor.YukawaPair.mk up (conjugate_down_factor I z)
  · exact (uniform_base_real I law z μ).symm

/-- Independently reversing the actual cochain and conjugating its stored
    chart produces exactly the entry-conjugated four-matrix packet. -/
theorem conjugate_chart_packet (law : LocalLaw.LocalLawParameters) (c : ComparisonCochain I PhaseAdditive)
    (μ : Scale) (gx : Five) :
    barFive I gx • uniformWeinbergPacket (cochainPhases (reverseCochain I c)) μ.val law.higgsV =
      barPacket I (gx • uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV) := by
  rw [reverse_phases, conjugate_uniform_packet]
  exact (bar_packet_chart I gx _).symm

end AASC.SMOriginalConjugatePacket176

namespace AASC.SMOriginalGradient176

open AASCKleinGordon AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASC.SMOriginalConjugatePacket176 AASC.SMOriginalQuarkBasis170 AASC.SMOriginalLeptonHistories171

local notation "Cochain" => ComparisonCochain (Fin 3) PhaseAdditive
local notation "Scale" => {r : ℝ // 0 < r}
local notation "Five" => FiveUnitaryCoefficientGroup (Fin 3)

/-- The middle vertex is a genuine element of the original unitary phase type. -/
def imaginaryUnit : unitary ℂ :=
  ⟨Complex.I, by
    change star Complex.I * Complex.I = 1 ∧ Complex.I * star Complex.I = 1
    constructor <;> simp⟩

def imaginaryVertices (j : Fin 3) : PhaseAdditive :=
  if j = 1 then Additive.ofMul imaginaryUnit else 0

def imaginaryGradient : Cochain := ComparisonCochain.gradient imaginaryVertices

def constantGradient : Cochain := ComparisonCochain.gradient (fun _ : Fin 3 => (0 : PhaseAdditive))

/-- Read the original additive triangle before projecting it into the complex unit circle. -/
theorem gradient_triangles_one (v : Fin 3 → PhaseAdditive) (i j k : Fin 3) :
    trianglePhase (cochainPhases (ComparisonCochain.gradient v)) i j k = 1 := by
  have zero := ComparisonCochain.gradient_triangles_zero (ComparisonCochain.gradient v)
    ⟨v, fun _ _ => rfl⟩ i j k
  exact (cochain_triangle_complex (ComparisonCochain.gradient v) i j k).symm.trans
    ((additive_zero_iff _).mp zero)

theorem imaginary_triangles (i j k : Fin 3) :
    trianglePhase (cochainPhases imaginaryGradient) i j k = 1 :=
  gradient_triangles_one imaginaryVertices i j k

theorem constant_triangles (i j k : Fin 3) :
    trianglePhase (cochainPhases constantGradient) i j k = 1 :=
  gradient_triangles_one (fun _ => 0) i j k

/-- Read the labelled 0-to-1 edge through each original cochain, before quotienting. -/
theorem imaginary_edges :
    (cochainPhases imaginaryGradient).value 0 1 = Complex.I ∧
    (cochainPhases (reverseCochain (Fin 3) imaginaryGradient)).value 0 1 = -Complex.I := by
  have forward : (cochainPhases imaginaryGradient).value 0 1 = Complex.I := by
    change ((Additive.toMul (imaginaryVertices 1 - imaginaryVertices 0) : unitary ℂ) : ℂ) = Complex.I
    have middle : imaginaryVertices 1 = Additive.ofMul imaginaryUnit := if_pos rfl
    have first : imaginaryVertices 0 = 0 := if_neg (by decide : (0 : Fin 3) ≠ 1)
    simpa only [middle, first, sub_zero] using (show (imaginaryUnit : ℂ) = Complex.I from rfl)
  refine ⟨forward, ?_⟩
  calc
    _ = star ((cochainPhases imaginaryGradient).value 0 1) :=
      congrArg (fun z : EdgePhases (Fin 3) => z.value 0 1) (reverse_phases (Fin 3) imaginaryGradient)
    _ = -Complex.I := by simp only [forward, Complex.star_def, Complex.conj_I]

theorem imaginary_not_reversed : imaginaryGradient ≠ reverseCochain (Fin 3) imaginaryGradient := by
  intro same
  have equal := congrArg (fun c : Cochain => (cochainPhases c).value 0 1) same
  have impossible : Complex.I = -Complex.I :=
    imaginary_edges.1.symm.trans (equal.trans imaginary_edges.2)
  have imag := congrArg Complex.im impossible
  norm_num at imag

theorem constant_reversed : reverseCochain (Fin 3) constantGradient = constantGradient := by
  apply ComparisonCochain.value_ext
  intro i j
  rfl

/-- One five-unitary acts on the whole quark and Majorana packet in the supplied chart. -/
theorem gradient_packet_cp (v : Fin 3 → PhaseAdditive) (law : LocalLaw.LocalLawParameters)
    (μ : Scale) (gx : Five) :
    PacketCP (Fin 3) (gx • uniformWeinbergPacket (cochainPhases (ComparisonCochain.gradient v))
      μ.val law.higgsV) := by
  let z := cochainPhases (ComparisonCochain.gradient v)
  apply (uniform_packet_cp_iff_quark (Fin 3) law z μ gx).mpr
  apply (reexpressed_uniform_weakCP_iff (Fin 3) law z μ gx).mpr
  intro i j k _ _ _
  exact (congrArg Complex.im (gradient_triangles_one v i j k)).trans Complex.one_im

theorem imaginary_packet_cp (law : LocalLaw.LocalLawParameters) (μ : Scale) (gx : Five) :
    PacketCP (Fin 3) (gx • uniformWeinbergPacket (cochainPhases imaginaryGradient) μ.val law.higgsV) :=
  gradient_packet_cp imaginaryVertices law μ gx

theorem constant_packet_cp (law : LocalLaw.LocalLawParameters) (μ : Scale) (gx : Five) :
    PacketCP (Fin 3) (gx • uniformWeinbergPacket (cochainPhases constantGradient) μ.val law.higgsV) :=
  gradient_packet_cp (fun _ => 0) law μ gx

theorem imaginary_packet_implementer (law : LocalLaw.LocalLawParameters) (μ : Scale) (gx : Five) :
    ∃ b : Five, b • (gx • uniformWeinbergPacket (cochainPhases imaginaryGradient) μ.val law.higgsV) =
      barPacket (Fin 3) (gx • uniformWeinbergPacket (cochainPhases imaginaryGradient) μ.val law.higgsV) :=
  imaginary_packet_cp law μ gx

theorem constant_packet_implementer (law : LocalLaw.LocalLawParameters) (μ : Scale) (gx : Five) :
    ∃ b : Five, b • (gx • uniformWeinbergPacket (cochainPhases constantGradient) μ.val law.higgsV) =
      barPacket (Fin 3) (gx • uniformWeinbergPacket (cochainPhases constantGradient) μ.val law.higgsV) :=
  constant_packet_cp law μ gx

end AASC.SMOriginalGradient176

namespace AASC.SMOriginalConjugateHistory176

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricityOriginalAssembly
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASCKleinGordon.StructuralSM.PhysicalOperative AASCKleinGordon.StructuralSM.BosonicJet
open AASC.SMOriginalAttainment169 AASC.SMOriginalMetricRange169 AASC.SMOriginalPhasePair172
open AASC.SMOriginalCurrentLicense165 AASC.SMOriginalHistoryFibre172 AASC.SMOriginalCochainLift174
open AASC.SMOriginalConjugatePacket176 AASC.SMOriginalGradient176

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]
variable (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
  (target : AdmittedMetricTarget Ω)

local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Append" => SSMOriginalCurrentLawSource.append a s Ω n I
local notation "Failure" => SSMOriginalCurrentLawCanonical.historyFirstFailure a s Ω n I
local notation "Licence" => AASCMetricityOriginalAssembly.constructedLicensing
local notation "Task" => SSMOriginalCurrentLawCanonical.task a s Ω n I
local notation "Joint" => JointAnswers a s Ω n I
local notation "Act" => AASC.SMOriginalCurrentLicense165.changeHistory a s Ω n I
local notation "X" => changeSource a s Ω n I
local notation "Prep" => cochainHistory a s Ω n I p hp A H target
local notation "Endp" => metricEndpoint a s Ω n I
local notation "Packet" => actualNeutralCoefficientPacket a s Ω n I
local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Cochain" => ComparisonCochain I PhaseAdditive
local notation "Scale" => {r : ℝ // 0 < r}

/-- Run the original metric preparation twice. Each readback includes the full
    marked fields, the accepted metric, its own run, and its first failure. -/
theorem both_preparations_register (law : LocalLaw.LocalLawParameters) (c : Cochain) (μ : Scale) (gx : Five) :
    let d := reverseCochain I c
    let gy := barFive I gx
    let P := gx • uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV
    let h := Prep c μ gx
    let k := Prep d μ gy
    PreparedReadback a s Ω n I law h (Endp h.original target) p hp A H target (cochainPhases c) μ gx P ∧
      PreparedReadback a s Ω n I law k (Endp k.original target) p hp A H target (cochainPhases d) μ gy
        (barPacket I P) := by
  intro d gy P h k
  refine ⟨cochain_registration a s Ω n I p hp A H target law c μ gx, ?_⟩
  have registered := cochain_registration a s Ω n I p hp A H target law d μ gy
  exact (conjugate_chart_packet I law c μ gx) ▸ registered

/-- The conjugate packet is read from the independent target. Equality here
    identifies both full registered packets without supplying a family map. -/
theorem measured_conjugate (law : LocalLaw.LocalLawParameters) (c : Cochain) (μ : Scale) (gx : Five)
    (P Q : ChargedNeutralPacket I) (left : Joint law (Prep c μ gx) P)
    (right : Joint law (Prep (reverseCochain I c) μ (barFive I gx)) Q) :
    Q = barPacket I P := by
  have source := (cochain_registered_iff a s Ω n I p hp A H target law c μ gx P).mp left
  have dest := (cochain_registered_iff a s Ω n I p hp A H target law _ μ _ Q).mp right
  exact dest.trans ((conjugate_chart_packet I law c μ gx).trans (congrArg (barPacket I) source.symm))

/-- Exact test on all five-unitary changes, directly on the two retained histories. -/
theorem history_to_conjugate_iff (c : Cochain) (μ : Scale) (gx b : Five) :
    Act b (Prep c μ gx) = Prep (reverseCochain I c) μ (barFive I gx) ↔
      c = reverseCochain I c ∧ b = barFive I gx * gx⁻¹ := by
  let h := Prep c μ gx
  let k := Prep (reverseCochain I c) μ (barFive I gx)
  have inputs := history_inputs_iff a s Ω n I p hp A H target c (reverseCochain I c) μ μ gx (barFive I gx)
  have chart : relativeBasis a s Ω n I h.original k.original = barFive I gx * gx⁻¹ := rfl
  constructor
  · intro carried
    obtain ⟨keep,basis⟩ := (history_change_iff a s Ω n I b h k).mp carried
    exact ⟨(inputs.mp keep).2, basis.trans chart⟩
  · rintro ⟨fixed,basis⟩
    exact (history_change_iff a s Ω n I b h k).mpr ⟨inputs.mpr ⟨rfl,fixed⟩,basis.trans chart.symm⟩

/-- The implementer must lie in the actual measured coefficient fibre AND
    carry the whole independently prepared source to its target. -/
theorem measured_lift_iff (law : LocalLaw.LocalLawParameters) (c : Cochain) (μ : Scale) (gx b : Five)
    (P : ChargedNeutralPacket I) (left : Joint law (Prep c μ gx) P) :
    (b ∈ SourceQualified.LiftFamily.implementingMaps P (barPacket I P) ∧
      Act b (Prep c μ gx) = Prep (reverseCochain I c) μ (barFive I gx)) ↔
      (∀ i j, ((cochainPhases c).value i j).im = 0) ∧ b = barFive I gx * gx⁻¹ := by
  let h := Prep c μ gx
  let k := Prep (reverseCochain I c) μ (barFive I gx)
  let x := Endp h.original target
  have hx : Run h.program h.original = some x :=
    (cochain_registration a s Ω n I p hp A H target law c μ gx).1
  have lift := history_to_conjugate_iff a s Ω n I p hp A H target c μ gx b
  constructor
  · rintro ⟨_,carried⟩
    obtain ⟨fix,basis⟩ := lift.mp carried
    exact ⟨(reverse_fixed_iff I c).mp fix,basis⟩
  · rintro ⟨real,basis⟩
    have carried : Act b h = k := lift.mpr ⟨(reverse_fixed_iff I c).mpr real,basis⟩
    have targetJoint := (implemented_endpoint_answers a s Ω n I law b h k carried x hx).2
    have sourceEq := (joint_answers_iff_endpoint a s Ω n I law h x hx P).mp left
    have correct := measured_conjugate a s Ω n I p hp A H target law c μ gx P _ left targetJoint
    exact ⟨(congrArg (fun T : ChargedNeutralPacket I => b • T) sourceEq).trans correct,carried⟩

/-- Once one coefficient conjugation is known, the whole implementing set is
    its translate of the fixed-profile stabilizer of the original attained history. -/
theorem coefficient_fibre_via_profile (law : LocalLaw.LocalLawParameters) (c : Cochain) (μ : Scale)
    (gx implementer b : Five) (P : ChargedNeutralPacket I) (left : Joint law (Prep c μ gx) P)
    (conjugates : implementer • P = barPacket I P) :
    b ∈ SourceQualified.LiftFamily.implementingMaps P (barPacket I P) ↔
      AASC.SMOriginalPhaseExperiments173.suffixProfile a s Ω n I law (Act (implementer⁻¹ * b) (Prep c μ gx)) =
        AASC.SMOriginalPhaseExperiments173.suffixProfile a s Ω n I law (Prep c μ gx) := by
  let h := Prep c μ gx
  let x := Endp h.original target
  have hit : Run h.program h.original = some x :=
    (cochain_registration a s Ω n I p hp A H target law c μ gx).1
  have packet := (joint_answers_iff_endpoint a s Ω n I law h x hit P).mp left
  rw [AASC.SMOriginalProfileStabilizer175.reached_profile_iff a s Ω n I law _ h x hit, ← packet]
  change b • P = barPacket I P ↔ _
  rw [← conjugates, mul_smul]
  constructor
  · intro same
    exact (congrArg (fun Q : ChargedNeutralPacket I => implementer⁻¹ • Q) same).trans (inv_smul_smul _ _)
  · intro fixed
    exact (smul_inv_smul implementer (b • P)).symm.trans
      (congrArg (fun Q : ChargedNeutralPacket I => implementer • Q) fixed)

theorem realized_lift_suffix (c : Cochain) (μ : Scale) (gx : Five)
    (real : ∀ i j, ((cochainPhases c).value i j).im = 0) (w : SSMOriginalCurrentLawSource.Word Ω n)
    (law : LocalLaw.LocalLawParameters) :
    let b := barFive I gx * gx⁻¹
    let h := Prep c μ gx
    let k := Prep (reverseCochain I c) μ (barFive I gx)
    Run (k.program ++ w) k.original = (Run (h.program ++ w) h.original).map (X b) ∧
      Failure (Append k w) = Failure (Append h w) ∧
      ∀ m, Licence (Task law) (Append k w) m ↔ Licence (Task law) (Append h w) m := by
  intro b h k
  have carried : Act b h = k :=
    (history_to_conjugate_iff a s Ω n I p hp A H target c μ gx b).mpr
      ⟨(reverse_fixed_iff I c).mpr real,rfl⟩
  rw [← carried]
  exact ⟨whole_run a s Ω n I b (h.program ++ w) h.original,
    changed_first_failure a s Ω n I b (Append h w),original_metric_license a s Ω n I law b (Append h w)⟩

end AASC.SMOriginalConjugateHistory176

namespace AASC.SMOriginalConjugateTests176

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricityOriginalAssembly
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.PhysicalOperative AASCKleinGordon.StructuralSM.BosonicJet
open AASC.SMOriginalMetricRange169 AASC.SMOriginalAttainment169 AASC.SMOriginalPhasePair172
open AASC.SMOriginalCurrentLicense165 AASC.SMOriginalHistoryFibre172 AASC.SMOriginalCochainLift174
open AASC.SMOriginalGradient176 AASC.SMOriginalConjugatePacket176 AASC.SMOriginalConjugateHistory176

local notation "Labels" => Fin 3
local notation "Five" => FiveUnitaryCoefficientGroup Labels
local notation "Cochain" => ComparisonCochain Labels PhaseAdditive
local notation "Scale" => {r : ℝ // 0 < r}

def imaginaryQuarkChart : Five := ⟨⟨scalarPhase imaginaryUnit,1,1⟩,1⟩

/-- The left-quark (0,0) entry distinguishes the two independently supplied charts. -/
theorem relative_chart_nonidentity : barFive Labels imaginaryQuarkChart * imaginaryQuarkChart⁻¹ ≠ 1 := by
  intro identity
  have charts : barFive Labels imaginaryQuarkChart = imaginaryQuarkChart := by
    calc
      _ = (barFive Labels imaginaryQuarkChart * imaginaryQuarkChart⁻¹) * imaginaryQuarkChart := by simp [mul_assoc]
      _ = imaginaryQuarkChart := by rw [identity,one_mul]
  have entry := congrArg (fun g : Five => (g.1.1 : Matrix Labels Labels ℂ) 0 0) charts
  change star ((Matrix.diagonal (fun _ : Labels => (imaginaryUnit : ℂ))) 0 0) =
    (Matrix.diagonal (fun _ : Labels => (imaginaryUnit : ℂ))) 0 0 at entry
  simp only [Matrix.diagonal_apply_eq] at entry
  change star Complex.I = Complex.I at entry
  have bad : -Complex.I = Complex.I := by simpa only [Complex.star_def,Complex.conj_I] using entry
  have impossible := congrArg Complex.im bad
  norm_num at impossible

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
  (target : AdmittedMetricTarget Ω)

local notation "Prep" => cochainHistory a s Ω n Labels p hp A H target
local notation "Act" => AASC.SMOriginalCurrentLicense165.changeHistory a s Ω n Labels
local notation "Joint" => JointAnswers a s Ω n Labels

/-- A single five-unitary conjugates all four measured coefficients.
    No element of the five-unitary group can carry this history to the independently
    prepared conjugate target, because the labelled phase at (0,1) changes. -/
theorem imaginary_obstruction (law : LocalLaw.LocalLawParameters) (μ : Scale) (gx : Five) :
    let h := Prep imaginaryGradient μ gx
    let k := Prep (reverseCochain Labels imaginaryGradient) μ (barFive Labels gx)
    let P := gx • uniformWeinbergPacket (cochainPhases imaginaryGradient) μ.val law.higgsV
    Joint law h P ∧ Joint law k (barPacket Labels P) ∧
      (SourceQualified.LiftFamily.implementingMaps (G := Five) P (barPacket Labels P)).Nonempty ∧
      historyImplementers a s Ω n Labels h k = ∅ := by
  intro h k P
  obtain ⟨orig,dest⟩ := both_preparations_register a s Ω n Labels p hp A H target law imaginaryGradient μ gx
  obtain ⟨b,acts⟩ := imaginary_packet_implementer law μ gx
  refine ⟨orig.2.1,dest.2.1,⟨b,acts⟩,?_⟩
  ext j
  change Act j h = k ↔ False
  exact ⟨fun carried => imaginary_not_reversed ((history_to_conjugate_iff a s Ω n Labels p hp A H target
    imaginaryGradient μ gx j).mp carried).1, False.elim⟩

theorem constant_nonidentity_lift (law : LocalLaw.LocalLawParameters) (μ : Scale) :
    let gx := imaginaryQuarkChart
    let gy := barFive Labels gx
    let b := gy * gx⁻¹
    let h := Prep constantGradient μ gx
    let k := Prep (reverseCochain Labels constantGradient) μ gy
    let P := gx • uniformWeinbergPacket (cochainPhases constantGradient) μ.val law.higgsV
    b ≠ 1 ∧ b ∈ SourceQualified.LiftFamily.implementingMaps P (barPacket Labels P) ∧
      Act b h = k ∧ historyImplementers a s Ω n Labels h k = {b} := by
  intro gx gy b h k P
  have jx := (cochain_registration a s Ω n Labels p hp A H target law constantGradient μ gx).2.1
  have real := (reverse_fixed_iff Labels constantGradient).mp constant_reversed.symm
  obtain ⟨coefficient,carried⟩ := (measured_lift_iff a s Ω n Labels p hp A H target law
    constantGradient μ gx b P jx).mpr ⟨real,rfl⟩
  refine ⟨relative_chart_nonidentity,coefficient,carried,?_⟩
  ext j
  change Act j h = k ↔ j = b
  exact (history_to_conjugate_iff a s Ω n Labels p hp A H target constantGradient μ gx j).trans
    ⟨And.right, fun eq => ⟨constant_reversed.symm,eq⟩⟩

/-- Exercise both tests on one actual origin, smooth fields and nonzero target.
    Every preparation has its own original metric jump and registered outputs. -/
theorem occupied_conjugate_tests (law : LocalLaw.LocalLawParameters) :
    ∃ target : AdmittedMetricTarget (⊤ : Opens CoordinatePoint), target.val ≠ 0 ∧
      let gx := imaginaryQuarkChart
      let gy := barFive Labels gx
      let μ : Scale := ⟨1,zero_lt_one⟩
      let prep (c : Cochain) (g : Five) := cochainHistory a s ⊤ 1 Labels 0 (by trivial)
        (occupiedConnectionAt 0) AASC.SMOriginalMarkedHiggs166.quadraticHiggs target c μ g
      let P (c : Cochain) := gx • uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV
      let m := some (originalEHActMetric target.val)
      let task := SSMOriginalCurrentLawCanonical.task a s ⊤ 1 Labels law
      (∀ c : Cochain,
        AASCMetricityOriginalAssembly.constructedLicensing task (prep c gx) m ∧
        AASCMetricityOriginalAssembly.constructedLicensing task (prep (reverseCochain Labels c) gy) m ∧
        SSMOriginalCurrentLawCanonical.historyFirstFailure a s ⊤ 1 Labels (prep c gx) = none ∧
        SSMOriginalCurrentLawCanonical.historyFirstFailure a s ⊤ 1 Labels (prep (reverseCochain Labels c) gy) = none ∧
        JointAnswers a s ⊤ 1 Labels law (prep c gx) (P c) ∧
        JointAnswers a s ⊤ 1 Labels law (prep (reverseCochain Labels c) gy) (barPacket Labels (P c))) ∧
      (SourceQualified.LiftFamily.implementingMaps (G := Five) (P imaginaryGradient) (barPacket Labels (P imaginaryGradient))).Nonempty ∧
      historyImplementers a s ⊤ 1 Labels (prep imaginaryGradient gx) (prep (reverseCochain Labels imaginaryGradient) gy) = ∅ ∧
      gy * gx⁻¹ ≠ 1 ∧ gy * gx⁻¹ ∈ SourceQualified.LiftFamily.implementingMaps
        (P constantGradient) (barPacket Labels (P constantGradient)) ∧
      AASC.SMOriginalCurrentLicense165.changeHistory a s ⊤ 1 Labels (gy * gx⁻¹) (prep constantGradient gx) =
        prep (reverseCochain Labels constantGradient) gy := by
  obtain ⟨_, target, _, _, nonzero⟩ := AASC.SMOriginalLiveOrder160.positive_live_metric_target
  refine ⟨target,nonzero,?_⟩
  intro gx gy μ prep P m task
  obtain ⟨_,_,packetAction,noLift⟩ := imaginary_obstruction a s ⊤ 1 0 (by trivial) (occupiedConnectionAt 0)
    AASC.SMOriginalMarkedHiggs166.quadraticHiggs target law μ gx
  obtain ⟨different,coeff,carried,_⟩ := constant_nonidentity_lift a s ⊤ 1 0 (by trivial) (occupiedConnectionAt 0)
    AASC.SMOriginalMarkedHiggs166.quadraticHiggs target law μ
  refine ⟨?_,packetAction,noLift,different,coeff,carried⟩
  intro c
  obtain ⟨left,right⟩ := both_preparations_register a s ⊤ 1 Labels 0 (by trivial) (occupiedConnectionAt 0)
    AASC.SMOriginalMarkedHiggs166.quadraticHiggs target law c μ gx
  exact ⟨left.2.2.2.1,right.2.2.2.1,left.2.2.1,right.2.2.1,left.2.1,right.2.1⟩

end AASC.SMOriginalConjugateTests176

#check AASC.SMOriginalConjugatePacket176.reverseCochain
#print axioms AASC.SMOriginalConjugatePacket176.reverseCochain
#check AASC.SMOriginalConjugatePacket176.reverse_phases
#print axioms AASC.SMOriginalConjugatePacket176.reverse_phases
#check AASC.SMOriginalConjugatePacket176.reverse_fixed_iff
#print axioms AASC.SMOriginalConjugatePacket176.reverse_fixed_iff
#check AASC.SMOriginalConjugatePacket176.barFive
#print axioms AASC.SMOriginalConjugatePacket176.barFive
#check AASC.SMOriginalConjugatePacket176.barPacket
#print axioms AASC.SMOriginalConjugatePacket176.barPacket
#check AASC.SMOriginalConjugatePacket176.conjugate_down_factor
#print axioms AASC.SMOriginalConjugatePacket176.conjugate_down_factor
#check AASC.SMOriginalConjugatePacket176.bar_packet_chart
#print axioms AASC.SMOriginalConjugatePacket176.bar_packet_chart
#check AASC.SMOriginalConjugatePacket176.conjugate_uniform_packet
#print axioms AASC.SMOriginalConjugatePacket176.conjugate_uniform_packet
#check AASC.SMOriginalConjugatePacket176.conjugate_chart_packet
#print axioms AASC.SMOriginalConjugatePacket176.conjugate_chart_packet
#check AASC.SMOriginalGradient176.imaginaryUnit
#print axioms AASC.SMOriginalGradient176.imaginaryUnit
#check AASC.SMOriginalGradient176.imaginaryVertices
#print axioms AASC.SMOriginalGradient176.imaginaryVertices
#check AASC.SMOriginalGradient176.imaginaryGradient
#print axioms AASC.SMOriginalGradient176.imaginaryGradient
#check AASC.SMOriginalGradient176.constantGradient
#print axioms AASC.SMOriginalGradient176.constantGradient
#check AASC.SMOriginalGradient176.gradient_triangles_one
#print axioms AASC.SMOriginalGradient176.gradient_triangles_one
#check AASC.SMOriginalGradient176.imaginary_triangles
#print axioms AASC.SMOriginalGradient176.imaginary_triangles
#check AASC.SMOriginalGradient176.constant_triangles
#print axioms AASC.SMOriginalGradient176.constant_triangles
#check AASC.SMOriginalGradient176.imaginary_edges
#print axioms AASC.SMOriginalGradient176.imaginary_edges
#check AASC.SMOriginalGradient176.imaginary_not_reversed
#print axioms AASC.SMOriginalGradient176.imaginary_not_reversed
#check AASC.SMOriginalGradient176.constant_reversed
#print axioms AASC.SMOriginalGradient176.constant_reversed
#check AASC.SMOriginalGradient176.gradient_packet_cp
#print axioms AASC.SMOriginalGradient176.gradient_packet_cp
#check AASC.SMOriginalGradient176.imaginary_packet_cp
#print axioms AASC.SMOriginalGradient176.imaginary_packet_cp
#check AASC.SMOriginalGradient176.constant_packet_cp
#print axioms AASC.SMOriginalGradient176.constant_packet_cp
#check AASC.SMOriginalGradient176.imaginary_packet_implementer
#print axioms AASC.SMOriginalGradient176.imaginary_packet_implementer
#check AASC.SMOriginalGradient176.constant_packet_implementer
#print axioms AASC.SMOriginalGradient176.constant_packet_implementer
#check AASC.SMOriginalConjugateHistory176.both_preparations_register
#print axioms AASC.SMOriginalConjugateHistory176.both_preparations_register
#check AASC.SMOriginalConjugateHistory176.measured_conjugate
#print axioms AASC.SMOriginalConjugateHistory176.measured_conjugate
#check AASC.SMOriginalConjugateHistory176.history_to_conjugate_iff
#print axioms AASC.SMOriginalConjugateHistory176.history_to_conjugate_iff
#check AASC.SMOriginalConjugateHistory176.measured_lift_iff
#print axioms AASC.SMOriginalConjugateHistory176.measured_lift_iff
#check AASC.SMOriginalConjugateHistory176.coefficient_fibre_via_profile
#print axioms AASC.SMOriginalConjugateHistory176.coefficient_fibre_via_profile
#check AASC.SMOriginalConjugateHistory176.realized_lift_suffix
#print axioms AASC.SMOriginalConjugateHistory176.realized_lift_suffix
#check AASC.SMOriginalConjugateTests176.imaginaryQuarkChart
#print axioms AASC.SMOriginalConjugateTests176.imaginaryQuarkChart
#check AASC.SMOriginalConjugateTests176.relative_chart_nonidentity
#print axioms AASC.SMOriginalConjugateTests176.relative_chart_nonidentity
#check AASC.SMOriginalConjugateTests176.imaginary_obstruction
#print axioms AASC.SMOriginalConjugateTests176.imaginary_obstruction
#check AASC.SMOriginalConjugateTests176.constant_nonidentity_lift
#print axioms AASC.SMOriginalConjugateTests176.constant_nonidentity_lift
#check AASC.SMOriginalConjugateTests176.occupied_conjugate_tests
#print axioms AASC.SMOriginalConjugateTests176.occupied_conjugate_tests
