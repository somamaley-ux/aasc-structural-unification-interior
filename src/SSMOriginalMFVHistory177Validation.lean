import SSMOriginalConjugateHistory176Validation
import SSMSourceQualifiedMFVSpecialUnitaryFailure
import SSMSourceQualifiedStrictSpurionLaw

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalCoordinate177

open AASCKleinGordon AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.SpurionPolynomial
open AASCKleinGordon.StructuralSM.Flavor

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Y₃" => YukawaPair (Fin 3)
local notation "G₃" => FlavorGroup (Fin 3)
local notation "Scale" => {r : ℝ // 0 < r}

/-- The original determinant-one left arrow and identity right and lepton charts. -/
def mfvFive : FiveUnitaryCoefficientGroup (Fin 3) := (actualMFVFailureArrow, 1)

theorem mfv_special_unitaries :
    (mfvFive.1.1 : M₃) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧
    (mfvFive.1.2.1 : M₃) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧
    (mfvFive.1.2.2 : M₃) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  ⟨actual_mfv_sign_is_special_unitary, one_mem _, one_mem _⟩

/-- Evaluate the actual left and right action on the marked up-type entry. -/
theorem signed_up_zero (Y : Y₃) : (actualMFVFailureArrow • Y).up 0 0 = -Y.up 0 0 := by
  have up : (actualMFVFailureArrow • Y).up = Matrix.diagonal actualMFVSigns * Y.up := by
    change Matrix.diagonal actualMFVSigns * Y.up * star (1 : M₃) = _
    rw [star_one, Matrix.mul_one]
  rw [up, Matrix.diagonal_mul]
  change (if (0 : Fin 3) = 2 then (1 : ℂ) else -1) * Y.up 0 0 = -Y.up 0 0
  rw [if_neg (by decide : (0 : Fin 3) ≠ 2), neg_one_mul]

theorem signed_coordinate_law (Y : Y₃) :
    coordinateOnlyLaw 0 (actualMFVFailureArrow • Y) = -coordinateOnlyLaw 0 Y := by
  unfold coordinateOnlyLaw
  rw [signed_up_zero, neg_smul]

/-- The codomain is the original left endomorphism space. Its conjugation
    fixes the scalar output for every value read by the coordinate probe. -/
theorem scalar_coordinate_fixed (U : unitary M₃) (i : Fin 3) (Y : Y₃) :
    Flavor.conjugate U (coordinateOnlyLaw i Y) = coordinateOnlyLaw i Y := by
  unfold Flavor.conjugate coordinateOnlyLaw
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  exact congrArg (fun M : M₃ => Y.up i i • M) (show (U : M₃) * star (U : M₃) = 1 from U.property.2)

theorem uniform_scalar_readings (law : LocalLaw.LocalLawParameters) (z : EdgePhases (Fin 3)) (μ : Scale) :
    let P := uniformWeinbergPacket z μ.val law.higgsV
    P.quark.up 0 0 = (occurrenceNumber (0 : Fin 3) : ℂ) ∧
    (mfvFive • P).quark.up 0 0 = -(occurrenceNumber (0 : Fin 3) : ℂ) ∧
    (mfvFive • P).quark.up 0 0 ≠ P.quark.up 0 0 := by
  intro P
  have base : P.quark.up 0 0 = (occurrenceNumber (0 : Fin 3) : ℂ) := by
    change Matrix.diagonal (fun i : Fin 3 => (occurrenceNumber i : ℂ)) 0 0 = _
    rw [Matrix.diagonal_apply_eq]
  have moved : (mfvFive • P).quark.up 0 0 = -(occurrenceNumber (0 : Fin 3) : ℂ) :=
    (signed_up_zero P.quark).trans (congrArg Neg.neg base)
  have nonzero : (occurrenceNumber (0 : Fin 3) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one (occurrenceNumber_one_le (0 : Fin 3))))
  exact ⟨base, moved, fun same => nonzero (CharZero.neg_eq_self_iff.mp
    (moved.symm.trans (same.trans base)))⟩

/-- The complete uniform packet has the original positive down factor. The
    one fixed diagonal probe still fails its endomorphism covariance square. -/
theorem uniform_sign_fails (law : LocalLaw.LocalLawParameters) (z : EdgePhases (Fin 3)) (μ : Scale) :
    let P := uniformWeinbergPacket z μ.val law.higgsV
    coordinateOnlyLaw 0 (mfvFive • P).quark ≠ Flavor.conjugate mfvFive.1.1 (coordinateOnlyLaw 0 P.quark) := by
  intro P comparison
  have displayed := comparison.trans (scalar_coordinate_fixed mfvFive.1.1 0 P.quark)
  have atZero := congrArg (fun M : M₃ => M 0 0) displayed
  apply (uniform_scalar_readings law z μ).2.2
  simpa [coordinateOnlyLaw] using atZero

/-- Evaluate the same original matrix coefficient with its source and target
    coordinate vectors transported in their respective charts. -/
def transportedCoordinate (g : G₃) (i : Fin 3) (Y : Y₃) : M₃ :=
  (star (g.1 : M₃) * Y.up * (g.2.1 : M₃)) i i • 1

theorem transported_coordinate_covariant (g : G₃) (i : Fin 3) (Y : Y₃) :
    transportedCoordinate g i (g • Y) = Flavor.conjugate g.1 (coordinateOnlyLaw i Y) := by
  have pull : star (g.1 : M₃) * (g • Y).up * (g.2.1 : M₃) = Y.up := by
    change star (g.1 : M₃) * ((g.1 : M₃) * Y.up * star (g.2.1 : M₃)) * (g.2.1 : M₃) = Y.up
    calc
      _ = (star (g.1 : M₃) * (g.1 : M₃)) * Y.up * (star (g.2.1 : M₃) * (g.2.1 : M₃)) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.mul_one]
  calc
    transportedCoordinate g i (g • Y) = coordinateOnlyLaw i Y := by
      unfold transportedCoordinate coordinateOnlyLaw
      rw [pull]
    _ = _ := (scalar_coordinate_fixed g.1 i Y).symm

end AASC.SMOriginalCoordinate177

namespace AASC.SMOriginalSpurion177

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricityOriginalAssembly
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.BosonicJet AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASCKleinGordon.StructuralSM.SourceQualified.SpurionPolynomial
open AASC.SMOriginalAttainment169 AASC.SMOriginalMetricRange169 AASC.SMOriginalCochainLift174
open AASC.SMOriginalConjugatePacket176
open AASC.SMOriginalConjugateHistory176 AASC.SMOriginalGradient176 AASC.SMOriginalCoordinate177

variable (I : Type) [Fintype I] [DecidableEq I]

/-- Transport the same flavour-blind word recipe across the actual five-factor
    coefficient action. Its result lives at the quark-left vertex. -/
theorem packet_recipe_covariant (q : QuarkWordPolynomial) (b : FiveUnitaryCoefficientGroup I)
    (P : ChargedNeutralPacket I) :
    quarkPolynomialLaw q (b • P).quark = Flavor.conjugate b.1.1 (quarkPolynomialLaw q P.quark) :=
  actual_one_fixed_polynomial_law_covariance q b.1 P.quark

theorem strict_packet_covariant (q : StrictQuarkWordPolynomial) (b : FiveUnitaryCoefficientGroup I)
    (P : ChargedNeutralPacket I) :
    strictRawPolynomialLaw q (b • P).quark =
      Flavor.conjugate b.1.1 (strictRawPolynomialLaw q P.quark) :=
  actual_strict_raw_law_covariance q b.1 P.quark

/-- A packet stabilizer fixes the resulting matrix under its quark-left conjugation. -/
theorem fixed_packet_recipe (q : QuarkWordPolynomial) (b : FiveUnitaryCoefficientGroup I)
    (P : ChargedNeutralPacket I) (fixed : b • P = P) :
    Flavor.conjugate b.1.1 (quarkPolynomialLaw q P.quark) = quarkPolynomialLaw q P.quark :=
  actual_fixed_coupling_symmetry_receives_whole_polynomial_law q b.1 P.quark
    (congrArg (fun Q : ChargedNeutralPacket I => Q.quark) fixed)

/-- The real-to-complex promotion retains exactly the formal word bound. -/
theorem strict_word_bound_iff (d : ℕ) (q : StrictQuarkWordPolynomial) :
    WithinWordBound d (strictPolynomialToComplex q) ↔ ∀ w ∈ q.support, w.length ≤ d := by
  unfold WithinWordBound
  rw [actual_strict_polynomial_support_retained]

theorem strict_packet_cp (q : StrictQuarkWordPolynomial) (P : ChargedNeutralPacket I) :
    TraceSeparation.entryConj (strictRawPolynomialLaw q P.quark) =
      strictRawPolynomialLaw q (barPacket I P).quark :=
  actual_strict_raw_law_cp_square q P.quark

theorem complex_packet_cp (q : QuarkWordPolynomial) (P : ChargedNeutralPacket I) :
    TraceSeparation.entryConj (quarkPolynomialLaw q P.quark) =
      conjugateCoefficientLaw q (barPacket I P).quark :=
  actual_general_coefficient_cp_square q P.quark

section Measured
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
  (target : AdmittedMetricTarget Ω)

/-- The recipes are evaluated on the packets returned in the two stored charts.
    The output matrix is conjugated at its own quark-left vertex. -/
theorem registered_basis_recipes (law : LocalLaw.LocalLawParameters)
    (c : ComparisonCochain I PhaseAdditive) (μ : {r : ℝ // 0 < r})
    (gx b : FiveUnitaryCoefficientGroup I) (P Q : ChargedNeutralPacket I)
    (left : JointAnswers a s Ω n I law (cochainHistory a s Ω n I p hp A H target c μ gx) P)
    (right : JointAnswers a s Ω n I law (cochainHistory a s Ω n I p hp A H target c μ (b * gx)) Q)
    (realRecipe : StrictQuarkWordPolynomial) (complexRecipe : QuarkWordPolynomial) :
    strictRawPolynomialLaw realRecipe Q.quark =
      Flavor.conjugate b.1.1 (strictRawPolynomialLaw realRecipe P.quark) ∧
    quarkPolynomialLaw complexRecipe Q.quark =
      Flavor.conjugate b.1.1 (quarkPolynomialLaw complexRecipe P.quark) := by
  have first := (cochain_registered_iff a s Ω n I p hp A H target law c μ gx P).mp left
  have second := (cochain_registered_iff a s Ω n I p hp A H target law c μ (b * gx) Q).mp right
  have aligned : Q = b • P :=
    second.trans ((mul_smul b gx (uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV)).trans
      (congrArg (fun R : ChargedNeutralPacket I => b • R) first.symm))
  rw [aligned]
  exact ⟨strict_packet_covariant I realRecipe b P, packet_recipe_covariant I complexRecipe b P⟩

/-- Both packets were separately returned by the original charged and Weinberg questions.
    Conjugation on the complex recipe uses its original conjugated coefficients. -/
theorem registered_conjugate_recipes (law : LocalLaw.LocalLawParameters)
    (c : ComparisonCochain I PhaseAdditive) (μ : {r : ℝ // 0 < r}) (gx : FiveUnitaryCoefficientGroup I)
    (P Q : ChargedNeutralPacket I)
    (left : JointAnswers a s Ω n I law (cochainHistory a s Ω n I p hp A H target c μ gx) P)
    (right : JointAnswers a s Ω n I law (cochainHistory a s Ω n I p hp A H target
      (reverseCochain I c) μ (barFive I gx)) Q)
    (realRecipe : StrictQuarkWordPolynomial) (complexRecipe : QuarkWordPolynomial) :
    TraceSeparation.entryConj (strictRawPolynomialLaw realRecipe P.quark) =
      strictRawPolynomialLaw realRecipe Q.quark ∧
    TraceSeparation.entryConj (quarkPolynomialLaw complexRecipe P.quark) =
      conjugateCoefficientLaw complexRecipe Q.quark := by
  have registered := measured_conjugate a s Ω n I p hp A H target law c μ gx P Q left right
  rw [registered]
  exact ⟨strict_packet_cp I realRecipe P, complex_packet_cp I complexRecipe P⟩

end Measured

/-- Even the two members of this original three-generation SU(3) orbit already
    exclude a single choice of polynomial. Each row uses the same coordinate 0. -/
theorem no_fixed_recipe_on_pair (law : LocalLaw.LocalLawParameters)
    (c : ComparisonCochain (Fin 3) PhaseAdditive) (μ : {r : ℝ // 0 < r}) :
    let P := uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV
    ¬ ∃ q : QuarkWordPolynomial,
      quarkPolynomialLaw q P.quark = coordinateOnlyLaw 0 P.quark ∧
      quarkPolynomialLaw q (mfvFive • P).quark = coordinateOnlyLaw 0 (mfvFive • P).quark := by
  intro P
  rintro ⟨q, left, right⟩
  apply uniform_sign_fails law (cochainPhases c) μ
  exact right.symm.trans ((packet_recipe_covariant (Fin 3) q mfvFive P).trans
    (congrArg (Flavor.conjugate mfvFive.1.1) left))

/-- Pointwise polynomial fits throughout the actual attained fibre cannot be assembled
    into one flavour-blind recipe, already at one fixed marked point and its fields. -/
theorem attained_pointwise_not_uniform (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint)
    (n : ℕ) (law : LocalLaw.LocalLawParameters) (p : CoordinatePoint) (hp : p ∈ Ω)
    (A : FormedConnectionAt p) (H : FormedHiggsAt p) :
    (∀ P : ChargedNeutralPacket (Fin 3), AttainedAt a s Ω n (Fin 3) law p hp A H P →
      ∃ q : QuarkWordPolynomial, quarkPolynomialLaw q P.quark = coordinateOnlyLaw 0 P.quark) ∧
    ¬ ∃ q : QuarkWordPolynomial, ∀ P : ChargedNeutralPacket (Fin 3),
      AttainedAt a s Ω n (Fin 3) law p hp A H P → quarkPolynomialLaw q P.quark = coordinateOnlyLaw 0 P.quark := by
  constructor
  · intro P _
    exact actual_every_point_has_a_polynomial_fit (0 : Fin 3) P.quark
  · rintro ⟨q, fits⟩
    let μ : {r : ℝ // 0 < r} := ⟨1, zero_lt_one⟩
    let z := cochainPhases constantGradient
    let P := uniformWeinbergPacket z μ.val law.higgsV
    have first : AttainedAt a s Ω n (Fin 3) law p hp A H P :=
      (attained_iff_uniform a s Ω n (Fin 3) law p hp A H P).mpr
        ⟨z, μ, 1, (one_smul (FiveUnitaryCoefficientGroup (Fin 3)) P).symm⟩
    have second : AttainedAt a s Ω n (Fin 3) law p hp A H (mfvFive • P) :=
      (attained_iff_uniform a s Ω n (Fin 3) law p hp A H (mfvFive • P)).mpr
        ⟨z, μ, mfvFive, rfl⟩
    exact no_fixed_recipe_on_pair law constantGradient μ ⟨q, fits P first, fits (mfvFive • P) second⟩

end AASC.SMOriginalSpurion177

namespace AASC.SMOriginalMFVHistory177

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricityOriginalAssembly
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates
open AASCKleinGordon.StructuralSM.SourceQualified.SpurionPolynomial
open AASCKleinGordon.StructuralSM.PhysicalOperative AASCKleinGordon.StructuralSM.BosonicJet
open AASCKleinGordon.StructuralSM.CommonBosonicJet AASCKleinGordon.StructuralSM.CommonBosonicDensity
open AASCKleinGordon.StructuralSM.CustodialFamilyReception AASCKleinGordon.StructuralSM.GradedGauge
open AASC.SMOriginalCurrentLicense165 AASC.SMOriginalMetricRange169 AASC.SMOriginalAttainment169
open AASC.SMOriginalCochainLift174 AASC.SMOriginalHistoryFibre172 AASC.SMOriginalPhasePair172
open AASC.SMOriginalCoordinate177 AASC.SMOriginalSpurion177

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
  (target : AdmittedMetricTarget Ω)

local notation "L" => Fin 3
local notation "Scale" => {r : ℝ // 0 < r}
local notation "Cochain" => ComparisonCochain L PhaseAdditive
local notation "Prep" => cochainHistory a s Ω n L p hp A H target
local notation "Endp" => metricEndpoint a s Ω n L
local notation "Act" => AASC.SMOriginalCurrentLicense165.changeHistory a s Ω n L
local notation "X" => changeSource a s Ω n L
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n L
local notation "Answer" => SSMOriginalCurrentLawQuestions.answers a s Ω n L
local notation "Append" => SSMOriginalCurrentLawSource.append a s Ω n L
local notation "Failure" => SSMOriginalCurrentLawCanonical.historyFirstFailure a s Ω n L
local notation "Task" => SSMOriginalCurrentLawCanonical.task a s Ω n L
local notation "Licence" => AASCMetricityOriginalAssembly.constructedLicensing

/-- Both histories perform the original metric jump with the same marked inputs.
    The signed chart acts on the full second registered packet. -/
theorem signed_preparations_register (law : LocalLaw.LocalLawParameters) (c : Cochain) (μ : Scale) :
    let P := uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV
    let h := Prep c μ 1
    let k := Prep c μ mfvFive
    PreparedReadback a s Ω n L law h (Endp h.original target) p hp A H target (cochainPhases c) μ 1 P ∧
      PreparedReadback a s Ω n L law k (Endp k.original target) p hp A H target (cochainPhases c) μ mfvFive
        (mfvFive • P) := by
  intro P h k
  constructor
  · simpa only [one_smul] using cochain_registration a s Ω n L p hp A H target law c μ 1
  · exact cochain_registration a s Ω n L p hp A H target law c μ mfvFive

/-- The same determinant-one quark change carries both the independently
    prepared history and its reached endpoint, using their native packets. -/
theorem signed_history_and_endpoint (law : LocalLaw.LocalLawParameters) (c : Cochain) (μ : Scale) :
    let h := Prep c μ 1
    let k := Prep c μ mfvFive
    Act mfvFive h = k ∧ X mfvFive (Endp h.original target) = Endp k.original target := by
  intro h k
  let P := uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV
  obtain ⟨base,moved⟩ := signed_preparations_register a s Ω n p hp A H target law c μ
  have align : (mfvFive * (1 : FiveUnitaryCoefficientGroup L)⁻¹) • P = mfvFive • P := by
    rw [inv_one, mul_one]
  have pair := aligned_endpoint_receipts a s Ω n L p hp A H target law c c μ μ 1 mfvFive P
    (mfvFive • P) base.2.1 moved.2.1 align
  simpa only [inv_one, mul_one] using And.intro pair.1 pair.2.1

/-- The unchanged registered charged question separates the two histories.
    The native Weinberg answer agrees, while the pullback on the full common
    polynomial recovers the original answer. -/
theorem signed_registered_answers (law : LocalLaw.LocalLawParameters) (c : Cochain) (μ : Scale) :
    let h := Prep c μ 1
    let k := Prep c μ mfvFive
    Answer law k (.original .chargedPolynomial) ≠ Answer law h (.original .chargedPolynomial) ∧
      Answer law k (.original (.old (.original .weinberg))) =
        Answer law h (.original (.old (.original .weinberg))) ∧
      (Answer law k (.original .commonPolynomial)).map
        (fun q : CommonJetLaw L => familyCommonEquiv L (originalFamilyBasisOfFive mfvFive) q) =
        Answer law h (.original .commonPolynomial) := by
  intro h k
  let P := uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV
  let x := Endp h.original target
  obtain ⟨base,moved⟩ := signed_preparations_register a s Ω n p hp A H target law c μ
  have acts : Act mfvFive h = k := (signed_history_and_endpoint a s Ω n p hp A H target law c μ).1
  have lepton : (mfvFive • P).lepton = P.lepton := by
    change (1 : MajoranaGroup L) • P.lepton = P.lepton
    exact one_smul _ _
  have sameNeutral : Answer law k (.original (.old (.original .weinberg))) =
      Answer law h (.original (.old (.original .weinberg))) :=
    moved.2.1.2.trans ((congrArg (fun t : SymmetricMajoranaSpace L => some t.val.neutral) lepton).trans base.2.1.2.symm)
  refine ⟨?_, sameNeutral, ?_⟩
  · intro sameCharged
    have both := AASC.SMOriginalProfileStabilizer175.two_returned_answers_iff a s Ω n L law mfvFive h x base.1
    rw [acts] at both
    have fixes := both.mp ⟨sameCharged, sameNeutral⟩
    have packet := (joint_answers_iff_endpoint a s Ω n L law h x base.1 P).mp base.2.1
    rw [← packet] at fixes
    exact (uniform_scalar_readings law (cochainPhases c) μ).2.2
      (congrArg (fun Q : ChargedNeutralPacket L => Q.quark.up 0 0) fixes)
  · rw [← acts]
    exact AASC.SMOriginalCommonHistory168.history_common_pullback a s Ω n L law mfvFive h

/-- All native suffixes use the same operations and metric warrants on the
    transported histories, including the exact index of any first failure. -/
theorem signed_suffix (law : LocalLaw.LocalLawParameters) (c : Cochain) (μ : Scale)
    (w : SSMOriginalCurrentLawSource.Word Ω n) :
    let h := Prep c μ 1
    let k := Prep c μ mfvFive
    Run (k.program ++ w) k.original = (Run (h.program ++ w) h.original).map (X mfvFive) ∧
      Failure (Append k w) = Failure (Append h w) ∧
      ∀ m, Licence (Task law) (Append k w) m ↔ Licence (Task law) (Append h w) m := by
  intro h k
  have carried : Act mfvFive h = k := (signed_history_and_endpoint a s Ω n p hp A H target law c μ).1
  rw [← carried]
  exact ⟨whole_run a s Ω n L mfvFive (h.program ++ w) h.original,
    changed_first_failure a s Ω n L mfvFive (Append h w),
    original_metric_license a s Ω n L law mfvFive (Append h w)⟩

/-- A proper original metric operand, occupied connection and quadratic Higgs
    field supply actual endpoints for the two-point failure of a single recipe. -/
theorem occupied_fixed_recipe_obstruction (law : LocalLaw.LocalLawParameters) :
    ∃ target : AdmittedMetricTarget (⊤ : Opens CoordinatePoint), target.val ≠ 0 ∧
      let c := AASC.SMOriginalGradient176.constantGradient
      let μ : Scale := ⟨1,zero_lt_one⟩
      let prep := cochainHistory a s ⊤ 1 L 0 (by trivial) (occupiedConnectionAt 0)
        AASC.SMOriginalMarkedHiggs166.quadraticHiggs target c μ
      let P := uniformWeinbergPacket (cochainPhases c) μ.val law.higgsV
      let m := some (originalEHActMetric target.val)
      let task := SSMOriginalCurrentLawCanonical.task a s ⊤ 1 L law
      JointAnswers a s ⊤ 1 L law (prep 1) P ∧ JointAnswers a s ⊤ 1 L law (prep mfvFive) (mfvFive • P) ∧
        Licence task (prep 1) m ∧ Licence task (prep mfvFive) m ∧
        SSMOriginalCurrentLawCanonical.historyFirstFailure a s ⊤ 1 L (prep 1) = none ∧
        SSMOriginalCurrentLawCanonical.historyFirstFailure a s ⊤ 1 L (prep mfvFive) = none ∧
        AASC.SMOriginalCurrentLicense165.changeHistory a s ⊤ 1 L mfvFive (prep 1) = prep mfvFive ∧
        ¬ ∃ q : QuarkWordPolynomial, quarkPolynomialLaw q P.quark = coordinateOnlyLaw 0 P.quark ∧
          quarkPolynomialLaw q (mfvFive • P).quark = coordinateOnlyLaw 0 (mfvFive • P).quark := by
  obtain ⟨_,target,_,_,nonzero⟩ := AASC.SMOriginalLiveOrder160.positive_live_metric_target
  refine ⟨target,nonzero,?_⟩
  intro c μ prep P m task
  obtain ⟨base,moved⟩ := signed_preparations_register a s ⊤ 1 0 (by trivial) (occupiedConnectionAt 0)
    AASC.SMOriginalMarkedHiggs166.quadraticHiggs target law c μ
  have carries := (signed_history_and_endpoint a s ⊤ 1 0 (by trivial) (occupiedConnectionAt 0)
    AASC.SMOriginalMarkedHiggs166.quadraticHiggs target law c μ).1
  exact ⟨base.2.1,moved.2.1,base.2.2.2.1,moved.2.2.2.1,base.2.2.1,moved.2.2.1,
    carries,no_fixed_recipe_on_pair law c μ⟩

end AASC.SMOriginalMFVHistory177

#check AASC.SMOriginalCoordinate177.mfvFive
#print axioms AASC.SMOriginalCoordinate177.mfvFive
#check AASC.SMOriginalCoordinate177.mfv_special_unitaries
#print axioms AASC.SMOriginalCoordinate177.mfv_special_unitaries
#check AASC.SMOriginalCoordinate177.signed_up_zero
#print axioms AASC.SMOriginalCoordinate177.signed_up_zero
#check AASC.SMOriginalCoordinate177.signed_coordinate_law
#print axioms AASC.SMOriginalCoordinate177.signed_coordinate_law
#check AASC.SMOriginalCoordinate177.scalar_coordinate_fixed
#print axioms AASC.SMOriginalCoordinate177.scalar_coordinate_fixed
#check AASC.SMOriginalCoordinate177.uniform_scalar_readings
#print axioms AASC.SMOriginalCoordinate177.uniform_scalar_readings
#check AASC.SMOriginalCoordinate177.uniform_sign_fails
#print axioms AASC.SMOriginalCoordinate177.uniform_sign_fails
#check AASC.SMOriginalCoordinate177.transportedCoordinate
#print axioms AASC.SMOriginalCoordinate177.transportedCoordinate
#check AASC.SMOriginalCoordinate177.transported_coordinate_covariant
#print axioms AASC.SMOriginalCoordinate177.transported_coordinate_covariant
#check AASC.SMOriginalSpurion177.packet_recipe_covariant
#print axioms AASC.SMOriginalSpurion177.packet_recipe_covariant
#check AASC.SMOriginalSpurion177.strict_packet_covariant
#print axioms AASC.SMOriginalSpurion177.strict_packet_covariant
#check AASC.SMOriginalSpurion177.fixed_packet_recipe
#print axioms AASC.SMOriginalSpurion177.fixed_packet_recipe
#check AASC.SMOriginalSpurion177.strict_word_bound_iff
#print axioms AASC.SMOriginalSpurion177.strict_word_bound_iff
#check AASC.SMOriginalSpurion177.strict_packet_cp
#print axioms AASC.SMOriginalSpurion177.strict_packet_cp
#check AASC.SMOriginalSpurion177.complex_packet_cp
#print axioms AASC.SMOriginalSpurion177.complex_packet_cp
#check AASC.SMOriginalSpurion177.registered_basis_recipes
#print axioms AASC.SMOriginalSpurion177.registered_basis_recipes
#check AASC.SMOriginalSpurion177.registered_conjugate_recipes
#print axioms AASC.SMOriginalSpurion177.registered_conjugate_recipes
#check AASC.SMOriginalSpurion177.no_fixed_recipe_on_pair
#print axioms AASC.SMOriginalSpurion177.no_fixed_recipe_on_pair
#check AASC.SMOriginalSpurion177.attained_pointwise_not_uniform
#print axioms AASC.SMOriginalSpurion177.attained_pointwise_not_uniform
#check AASC.SMOriginalMFVHistory177.signed_preparations_register
#print axioms AASC.SMOriginalMFVHistory177.signed_preparations_register
#check AASC.SMOriginalMFVHistory177.signed_history_and_endpoint
#print axioms AASC.SMOriginalMFVHistory177.signed_history_and_endpoint
#check AASC.SMOriginalMFVHistory177.signed_registered_answers
#print axioms AASC.SMOriginalMFVHistory177.signed_registered_answers
#check AASC.SMOriginalMFVHistory177.signed_suffix
#print axioms AASC.SMOriginalMFVHistory177.signed_suffix
#check AASC.SMOriginalMFVHistory177.occupied_fixed_recipe_obstruction
#print axioms AASC.SMOriginalMFVHistory177.occupied_fixed_recipe_obstruction
