import SSMOriginalPhaseObserver173Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalCochain174

open AASCKleinGordon AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASC.SMOriginalOrbit169 AASC.SMOriginalFixedCommon168

variable (I : Type)

/-- Each stored complex edge is the faithful complex coordinate of the
    original additive unitary. This recovers the entire labelled cochain. -/
theorem produced_phases_iff (c d : ComparisonCochain I PhaseAdditive) :
    cochainPhases c = cochainPhases d ↔ c = d := by
  constructor
  · intro phases
    apply ComparisonCochain.value_ext
    intro i j
    exact (additive_ext_iff (c.value i j) (d.value i j)).mpr
      (congrArg (fun z : EdgePhases I => z.value i j) phases)
  · rintro rfl
    rfl

variable [Fintype I] [DecidableEq I] [Nonempty I]

local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Scale" => {r : ℝ // 0 < r}

/-- Align the measured packet into the second stored chart. The fixed-chart
    fibre recovers mass and off-diagonal phases. Each original producer fixes
    its own diagonal, so all entries of the original phase records follow. -/
theorem aligned_packet_iff_phases (law : LocalLaw.LocalLawParameters)
    (c d : ComparisonCochain I PhaseAdditive) (μ ν : Scale) (gx gy : Five) :
    (gy * gx⁻¹) • (gx • uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV) =
        gy • uniformWeinbergPacket (cochainPhases d) ν.val law.higgsV ↔
      μ = ν ∧ cochainPhases c = cochainPhases d := by
  rw [mul_smul, inv_smul_smul, fixed_basis_fibre]
  constructor
  · rintro ⟨mass, off⟩
    refine ⟨mass, edgePhases_ext ?_⟩
    funext i j
    by_cases diagonal : i = j
    · subst j
      exact (cochainPhases_diagonal c i).trans (cochainPhases_diagonal d i).symm
    · exact off i j diagonal
  · rintro ⟨mass, phases⟩
    exact ⟨mass, fun i j _ => congrArg (fun z : EdgePhases I => z.value i j) phases⟩

theorem aligned_packet_iff (law : LocalLaw.LocalLawParameters)
    (c d : ComparisonCochain I PhaseAdditive) (μ ν : Scale) (gx gy : Five) :
    (gy * gx⁻¹) • (gx • uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV) =
        gy • uniformWeinbergPacket (cochainPhases d) ν.val law.higgsV ↔
      μ = ν ∧ c = d := by
  rw [aligned_packet_iff_phases, produced_phases_iff]

/-- The native quark-left sign transports the packet between these charts
    and moves its displayed up matrix for every admitted positive scale. -/
theorem aligned_sign_moves_display (law : LocalLaw.LocalLawParameters)
    (c : ComparisonCochain I PhaseAdditive) (μ : Scale) (gx : Five) :
    let gy := quarkLeftSign I * gx
    let Q := uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV
    (gy * gx⁻¹) • (gx • Q) = gy • Q ∧ gx • Q ≠ gy • Q := by
  intro gy Q
  refine ⟨(aligned_packet_iff I law c c μ μ gx gy).mpr ⟨rfl, rfl⟩, ?_⟩
  intro displayed
  let P : ChargedNeutralPacket I := gx • Q
  have moved : P = quarkLeftSign I • P := by
    change gx • Q = (quarkLeftSign I * gx) • Q at displayed
    rw [mul_smul] at displayed
    exact displayed
  let U : Matrix I I ℂ := P.quark.up
  have sign : (quarkLeftSign I • P).quark.up = -U := by
    change (-(1 : Matrix I I ℂ)) * U * star (1 : Matrix I I ℂ) = -U
    rw [star_one, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul]
  have fixed : -U = U := sign.symm.trans
    (congrArg (fun T : ChargedNeutralPacket I => T.quark.up) moved).symm
  have unit : IsUnit U := (four_units I law (cochainPhases c) μ gx).1
  apply unit.ne_zero
  apply Matrix.ext
  intro i j
  exact CharZero.neg_eq_self_iff.mp (congrArg (fun M : Matrix I I ℂ => M i j) fixed)

end AASC.SMOriginalCochain174

namespace AASC.SMOriginalCochainLift174

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration AASCMetricityOriginalAssembly
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.PhysicalOperative AASCKleinGordon.StructuralSM.BosonicJet
open AASC.SMOriginalAttainment169 AASC.SMOriginalMetricRange169 AASC.SMOriginalWeakCPPreparations170
open AASC.SMOriginalCurrentLicense165 AASC.SMOriginalHistoryFibre172 AASC.SMOriginalPhasePair172
open AASC.SMOriginalCochain174

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.observe a s Ω n I
local notation "Ans" => SSMOriginalCurrentLawQuestions.answers a s Ω n I
local notation "Act" => AASC.SMOriginalCurrentLicense165.changeHistory a s Ω n I
local notation "X" => changeSource a s Ω n I
local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Scale" => {r : ℝ // 0 < r}
local notation "Cochain" => ComparisonCochain I PhaseAdditive

variable (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
  (target : AdmittedMetricTarget Ω)

/-- Supply the phase producer's actual output to the original preparation
    and take its original admitted metric jump. -/
def cochainHistory (c : Cochain) (μ : Scale) (gx : Five) : Hist :=
  testedHistory a s Ω n I p hp A H target (cochainPhases c) μ gx

local notation "Prep" => cochainHistory a s Ω n I p hp A H target
local notation "Endpoint" => metricEndpoint a s Ω n I

theorem cochain_registration (law : LocalLaw.LocalLawParameters) (c : Cochain) (μ : Scale) (gx : Five) :
    let h := Prep c μ gx
    let x := Endpoint h.original target
    PreparedReadback a s Ω n I law h x p hp A H target (cochainPhases c) μ gx
      (gx • uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV) :=
  actual_targeted_readback a s Ω n I law p hp A H target (cochainPhases c) μ gx

/-- The packet variable is identified by the two genuine registrations on
    the indicated history. This also supplies their original positive case. -/
theorem cochain_registered_iff (law : LocalLaw.LocalLawParameters) (c : Cochain) (μ : Scale) (gx : Five)
    (P : ChargedNeutralPacket I) :
    JointAnswers a s Ω n I law (Prep c μ gx) P ↔
      P = gx • uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV := by
  let h := Prep c μ gx
  let x := Endpoint h.original target
  let ref := gx • uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV
  have actual := cochain_registration a s Ω n I p hp A H target law c μ gx
  have reached : Run h.program h.original = some x := actual.1
  have refJoint : JointAnswers a s Ω n I law h ref := actual.2.1
  have atRef := (joint_answers_iff_endpoint a s Ω n I law h x reached ref).mp refJoint
  constructor
  · intro returned
    exact ((joint_answers_iff_endpoint a s Ω n I law h x reached P).mp returned).trans atRef.symm
  · rintro rfl
    exact refJoint

/-- Compare all literal non-chart inputs, including the program and the
    point-dependent fields. Only the scale and original producer can differ. -/
theorem history_inputs_iff (c d : Cochain) (μ ν : Scale) (gx gy : Five) :
    HistoryFieldsAgree a s Ω n I (Prep c μ gx) (Prep d ν gy) ↔ μ = ν ∧ c = d := by
  constructor
  · rintro ⟨_, _, _, phases, mass, _⟩
    exact ⟨mass, (produced_phases_iff I c d).mp phases⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

variable [Nonempty I]

theorem measured_inputs_iff (law : LocalLaw.LocalLawParameters) (c d : Cochain)
    (μ ν : Scale) (gx gy : Five) (PX PY : ChargedNeutralPacket I)
    (jx : JointAnswers a s Ω n I law (Prep c μ gx) PX)
    (jy : JointAnswers a s Ω n I law (Prep d ν gy) PY) :
    (gy * gx⁻¹) • PX = PY ↔ HistoryFieldsAgree a s Ω n I (Prep c μ gx) (Prep d ν gy) := by
  have left := (cochain_registered_iff a s Ω n I p hp A H target law c μ gx PX).mp jx
  have right := (cochain_registered_iff a s Ω n I p hp A H target law d ν gy PY).mp jy
  rw [left, right]
  exact (aligned_packet_iff I law c d μ ν gx gy).trans
    (history_inputs_iff a s Ω n I p hp A H target c d μ ν gx gy).symm

/-- Test every member of the coefficient group against the returned packets
    and the independently retained charts of the two original histories. -/
theorem measured_history_change_iff (law : LocalLaw.LocalLawParameters) (c d : Cochain)
    (μ ν : Scale) (gx gy : Five) (PX PY : ChargedNeutralPacket I)
    (jx : JointAnswers a s Ω n I law (Prep c μ gx) PX)
    (jy : JointAnswers a s Ω n I law (Prep d ν gy) PY) (b : Five) :
    Act b (Prep c μ gx) = Prep d ν gy ↔ b = gy * gx⁻¹ ∧ (gy * gx⁻¹) • PX = PY := by
  let h := Prep c μ gx
  let k := Prep d ν gy
  have chart : relativeBasis a s Ω n I h.original k.original = gy * gx⁻¹ := rfl
  have inputs := measured_inputs_iff a s Ω n I p hp A H target law c d μ ν gx gy PX PY jx jy
  constructor
  · intro carries
    obtain ⟨keep, fixed⟩ := (history_change_iff a s Ω n I b h k).mp carries
    exact ⟨fixed.trans chart, inputs.mpr keep⟩
  · rintro ⟨fixed, aligned⟩
    exact (history_change_iff a s Ω n I b h k).mpr ⟨inputs.mp aligned, fixed.trans chart.symm⟩

theorem measured_implementers_singleton (law : LocalLaw.LocalLawParameters) (c d : Cochain)
    (μ ν : Scale) (gx gy : Five) (PX PY : ChargedNeutralPacket I)
    (jx : JointAnswers a s Ω n I law (Prep c μ gx) PX)
    (jy : JointAnswers a s Ω n I law (Prep d ν gy) PY) (aligned : (gy * gx⁻¹) • PX = PY) :
    historyImplementers a s Ω n I (Prep c μ gx) (Prep d ν gy) = {gy * gx⁻¹} := by
  ext b
  change Act b (Prep c μ gx) = Prep d ν gy ↔ b = gy * gx⁻¹
  exact (measured_history_change_iff a s Ω n I p hp A H target law c d μ ν gx gy PX PY jx jy b).trans
    ⟨And.left, fun fixed => ⟨fixed, aligned⟩⟩

theorem measured_implementers_empty (law : LocalLaw.LocalLawParameters) (c d : Cochain)
    (μ ν : Scale) (gx gy : Five) (PX PY : ChargedNeutralPacket I)
    (jx : JointAnswers a s Ω n I law (Prep c μ gx) PX)
    (jy : JointAnswers a s Ω n I law (Prep d ν gy) PY) (different : (gy * gx⁻¹) • PX ≠ PY) :
    historyImplementers a s Ω n I (Prep c μ gx) (Prep d ν gy) = ∅ := by
  ext b
  change Act b (Prep c μ gx) = Prep d ν gy ↔ False
  exact ⟨fun carried => different
    ((measured_history_change_iff a s Ω n I p hp A H target law c d μ ν gx gy PX PY jx jy b).mp carried).2,
    False.elim⟩

/-- An aligned measured pair carries the actual reached endpoint, while
    retaining both complete charged-polynomial answers and both Weinberg tensors. -/
theorem aligned_endpoint_receipts (law : LocalLaw.LocalLawParameters) (c d : Cochain)
    (μ ν : Scale) (gx gy : Five) (PX PY : ChargedNeutralPacket I)
    (jx : JointAnswers a s Ω n I law (Prep c μ gx) PX)
    (jy : JointAnswers a s Ω n I law (Prep d ν gy) PY) (aligned : (gy * gx⁻¹) • PX = PY) :
    let h := Prep c μ gx
    let k := Prep d ν gy
    let x := Endpoint h.original target
    let y := Endpoint k.original target
    Act (gy * gx⁻¹) h = k ∧ X (gy * gx⁻¹) x = y ∧
      Ans law h (.original .chargedPolynomial) = some (Read law x .chargedPolynomial) ∧
      Ans law k (.original .chargedPolynomial) = some (Read law y .chargedPolynomial) ∧
      Ans law h (.original (.old (.original .weinberg))) = some PX.lepton.val.neutral ∧
      Ans law k (.original (.old (.original .weinberg))) = some PY.lepton.val.neutral := by
  intro h k x y
  have hx : Run h.program h.original = some x :=
    (cochain_registration a s Ω n I p hp A H target law c μ gx).1
  have hy : Run k.program k.original = some y :=
    (cochain_registration a s Ω n I p hp A H target law d ν gy).1
  have carried : Act (gy * gx⁻¹) h = k :=
    (measured_history_change_iff a s Ω n I p hp A H target law c d μ ν gx gy PX PY jx jy _).mpr ⟨rfl, aligned⟩
  have sameRun := (implemented_endpoint_answers a s Ω n I law (gy * gx⁻¹) h k carried x hx).1
  exact ⟨carried, Option.some.inj (sameRun.symm.trans hy),
    (joint_registrations_at_endpoint a s Ω n I law h x hx).1,
    (joint_registrations_at_endpoint a s Ω n I law k y hy).1, jx.2, jy.2⟩

end AASC.SMOriginalCochainLift174

namespace AASC.SMOriginalCochainTests174

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricityOriginalAssembly
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.PhysicalOperative AASCKleinGordon.StructuralSM.BosonicJet
open AASC.SMOriginalCurrentLicense165 AASC.SMOriginalMetricRange169 AASC.SMOriginalOrbit169
open AASC.SMOriginalWeakCPPreparations170 AASC.SMOriginalPhasePair172 AASC.SMOriginalHistoryFibre172
open AASC.SMOriginalCochain174 AASC.SMOriginalCochainLift174 AASC.SMOriginalAttainment169

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Word" => SSMOriginalCurrentLawSource.Word Ω n
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Append" => SSMOriginalCurrentLawSource.append a s Ω n I
local notation "Failure" => SSMOriginalCurrentLawCanonical.historyFirstFailure a s Ω n I
local notation "Licence" => AASCMetricityOriginalAssembly.constructedLicensing
local notation "Task" => SSMOriginalCurrentLawCanonical.task a s Ω n I
local notation "X" => changeSource a s Ω n I
local notation "Act" => AASC.SMOriginalCurrentLicense165.changeHistory a s Ω n I
local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Scale" => {r : ℝ // 0 < r}
local notation "Cochain" => ComparisonCochain I PhaseAdditive

variable (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
  (target : AdmittedMetricTarget Ω)
local notation "Prep" => cochainHistory a s Ω n I p hp A H target

variable [Nonempty I]

/-- An observed aligned pair transports each optional source endpoint, exact failure
    index and metric licence for every appended word of the original program. -/
theorem aligned_suffix_execution (law : LocalLaw.LocalLawParameters) (c d : Cochain)
    (μ ν : Scale) (gx gy : Five) (PX PY : ChargedNeutralPacket I)
    (jx : JointAnswers a s Ω n I law (Prep c μ gx) PX)
    (jy : JointAnswers a s Ω n I law (Prep d ν gy) PY)
    (aligned : (gy * gx⁻¹) • PX = PY) (w : Word) :
    let h := Prep c μ gx
    let k := Prep d ν gy
    Run (k.program ++ w) k.original = (Run (h.program ++ w) h.original).map (X (gy * gx⁻¹)) ∧
      Failure (Append k w) = Failure (Append h w) ∧
      ∀ m, Licence (Task law) (Append k w) m ↔ Licence (Task law) (Append h w) m := by
  intro h k
  have carries : Act (gy * gx⁻¹) h = k :=
    (measured_history_change_iff a s Ω n I p hp A H target law c d μ ν gx gy PX PY jx jy _).mpr
      ⟨rfl, aligned⟩
  rw [← carries]
  exact ⟨whole_run a s Ω n I _ (h.program ++ w) h.original,
    changed_first_failure a s Ω n I _ (Append h w),
    original_metric_license a s Ω n I law _ (Append h w)⟩

/-- The original packet stabilizer gives two different stored bases with identical
    registered packets. Only their nonidentity relative basis carries the histories. -/
theorem same_display_different_charts (law : LocalLaw.LocalLawParameters) (c : Cochain)
    (μ : Scale) (gx : Five) :
    let P := gx • uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV
    let h := Prep c μ gx
    ∃ gy : Five, gy ≠ gx ∧ JointAnswers a s Ω n I law h P ∧
      JointAnswers a s Ω n I law (Prep c μ gy) P ∧
      Act (gy * gx⁻¹) h = Prep c μ gy ∧ Act (1 : Five) h ≠ Prep c μ gy ∧
      historyImplementers a s Ω n I h (Prep c μ gy) = {gy * gx⁻¹} := by
  intro P h
  obtain ⟨gy, different, same⟩ := nontrivial_basis_fibre I law (cochainPhases c) μ gx
  have jx := (cochain_registration a s Ω n I p hp A H target law c μ gx).2.1
  have jy : JointAnswers a s Ω n I law (Prep c μ gy) P :=
    (cochain_registered_iff a s Ω n I p hp A H target law c μ gy P).mpr same.symm
  have aligned : (gy * gx⁻¹) • P = P :=
    ((aligned_packet_iff I law c c μ μ gx gy).mpr ⟨rfl,rfl⟩).trans same
  have carries := measured_history_change_iff a s Ω n I p hp A H target law c c μ μ gx gy P P jx jy
  refine ⟨gy, different, jx, jy, (carries _).mpr ⟨rfl, aligned⟩, ?_,
    measured_implementers_singleton a s Ω n I p hp A H target law c c μ μ gx gy P P jx jy aligned⟩
  intro one
  have eq := ((carries 1).mp one).1
  apply different
  calc
    gy = (gy * gx⁻¹) * gx := by simp [mul_assoc]
    _ = gx := by rw [← eq, one_mul]

/-- At common chart and common measured packet the complete two original preparations
    agree, including their dependent field proofs and the recorded program. -/
theorem common_chart_reconstructs_history (law : LocalLaw.LocalLawParameters) (c d : Cochain)
    (μ ν : Scale) (g : Five) (P : ChargedNeutralPacket I)
    (jx : JointAnswers a s Ω n I law (Prep c μ g) P)
    (jy : JointAnswers a s Ω n I law (Prep d ν g) P) :
    μ = ν ∧ c = d ∧ Prep c μ g = Prep d ν g := by
  have left := (cochain_registered_iff a s Ω n I p hp A H target law c μ g P).mp jx
  have right := (cochain_registered_iff a s Ω n I p hp A H target law d ν g P).mp jy
  have aligned : (g * g⁻¹) • (g • uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV) =
      g • uniformWeinbergPacket (cochainPhases d) ν.val law.higgsV := by
    simpa only [mul_inv_cancel, one_smul] using left.symm.trans right
  obtain ⟨rfl,rfl⟩ := (aligned_packet_iff I law c d μ ν g g).mp aligned
  exact ⟨rfl,rfl,rfl⟩

/-- An inhabited three-label case on the original occupied connection, full
    quadratic Higgs field and independently admitted nonzero metric jump. -/
theorem occupied_three_label_lift (law : LocalLaw.LocalLawParameters) :
    let c := ComparisonCochain.gradient (fun _ : Fin 3 => (0 : PhaseAdditive))
    let μ : Scale := ⟨1, zero_lt_one⟩
    let gx : FiveUnitaryCoefficientGroup (Fin 3) := 1
    let P := gx • uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV
    ∃ target : AdmittedMetricTarget (⊤ : Opens CoordinatePoint), target.val ≠ 0 ∧
      ∃ gy : FiveUnitaryCoefficientGroup (Fin 3),
        let prep := cochainHistory a s ⊤ 1 (Fin 3) 0 (by trivial) (occupiedConnectionAt 0)
          AASC.SMOriginalMarkedHiggs166.quadraticHiggs target c μ
        let m := some (originalEHActMetric target.val)
        gy ≠ gx ∧ JointAnswers a s ⊤ 1 (Fin 3) law (prep gx) P ∧
          JointAnswers a s ⊤ 1 (Fin 3) law (prep gy) P ∧
          Licence (SSMOriginalCurrentLawCanonical.task a s ⊤ 1 (Fin 3) law) (prep gx) m ∧
          Licence (SSMOriginalCurrentLawCanonical.task a s ⊤ 1 (Fin 3) law) (prep gy) m ∧
          historyImplementers a s ⊤ 1 (Fin 3) (prep gx) (prep gy) = {gy * gx⁻¹} := by
  intro c μ gx P
  obtain ⟨_, target, _, _, nonzero⟩ := AASC.SMOriginalLiveOrder160.positive_live_metric_target
  obtain ⟨gy, different, jx, jy, _, _, unique⟩ := same_display_different_charts a s ⊤ 1 (Fin 3) 0
    (by trivial) (occupiedConnectionAt 0) AASC.SMOriginalMarkedHiggs166.quadraticHiggs target law c μ gx
  have licensed := cochain_registration a s ⊤ 1 (Fin 3) 0 (by trivial) (occupiedConnectionAt 0)
    AASC.SMOriginalMarkedHiggs166.quadraticHiggs target law c μ
  exact ⟨target, nonzero, gy, different, jx, jy, (licensed gx).2.2.2.1, (licensed gy).2.2.2.1, unique⟩

end AASC.SMOriginalCochainTests174

#check AASC.SMOriginalCochain174.produced_phases_iff
#print axioms AASC.SMOriginalCochain174.produced_phases_iff
#check AASC.SMOriginalCochain174.aligned_packet_iff_phases
#print axioms AASC.SMOriginalCochain174.aligned_packet_iff_phases
#check AASC.SMOriginalCochain174.aligned_packet_iff
#print axioms AASC.SMOriginalCochain174.aligned_packet_iff
#check AASC.SMOriginalCochain174.aligned_sign_moves_display
#print axioms AASC.SMOriginalCochain174.aligned_sign_moves_display
#check AASC.SMOriginalCochainLift174.cochainHistory
#print axioms AASC.SMOriginalCochainLift174.cochainHistory
#check AASC.SMOriginalCochainLift174.cochain_registration
#print axioms AASC.SMOriginalCochainLift174.cochain_registration
#check AASC.SMOriginalCochainLift174.cochain_registered_iff
#print axioms AASC.SMOriginalCochainLift174.cochain_registered_iff
#check AASC.SMOriginalCochainLift174.history_inputs_iff
#print axioms AASC.SMOriginalCochainLift174.history_inputs_iff
#check AASC.SMOriginalCochainLift174.measured_inputs_iff
#print axioms AASC.SMOriginalCochainLift174.measured_inputs_iff
#check AASC.SMOriginalCochainLift174.measured_history_change_iff
#print axioms AASC.SMOriginalCochainLift174.measured_history_change_iff
#check AASC.SMOriginalCochainLift174.measured_implementers_singleton
#print axioms AASC.SMOriginalCochainLift174.measured_implementers_singleton
#check AASC.SMOriginalCochainLift174.measured_implementers_empty
#print axioms AASC.SMOriginalCochainLift174.measured_implementers_empty
#check AASC.SMOriginalCochainLift174.aligned_endpoint_receipts
#print axioms AASC.SMOriginalCochainLift174.aligned_endpoint_receipts
#check AASC.SMOriginalCochainTests174.aligned_suffix_execution
#print axioms AASC.SMOriginalCochainTests174.aligned_suffix_execution
#check AASC.SMOriginalCochainTests174.same_display_different_charts
#print axioms AASC.SMOriginalCochainTests174.same_display_different_charts
#check AASC.SMOriginalCochainTests174.common_chart_reconstructs_history
#print axioms AASC.SMOriginalCochainTests174.common_chart_reconstructs_history
#check AASC.SMOriginalCochainTests174.occupied_three_label_lift
#print axioms AASC.SMOriginalCochainTests174.occupied_three_label_lift
