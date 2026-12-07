import SSMOriginalDeclaration166Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalMarkedCurrent167

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace AASCMetricConstruction
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.GradedGauge AASCKleinGordon.StructuralSM.CustodialFamilyReception
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open AASCKleinGordon.StructuralSM.RetainedSource.FlatWeyl

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Dir" => Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ
local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.observe a s Ω n I
local notation "Act" => AASC.SMOriginalCurrentLicense165.changeSource a s Ω n I

/-- The entered current direction travels in the actual family representation. -/
def rebaseDirection (g : Five) (T : Dir) : Dir :=
  let R := internalFamilyMatrix I (originalFamilyBasisOfFive g)
  R * T * R.conjTranspose

omit [DecidableEq I] in
private theorem kinetic_add (sigma : FermionSpinConvention) (A B : FermionConnectionOperand I) :
    fermionRealKinetic I sigma (A + B) =
      fermionRealKinetic I sigma A + fermionRealCurrent I sigma B := by
  simpa only [Complex.ofReal_one, one_smul] using
    fermion_real_kinetic_connection_variation I sigma A B 1

/-- The family pullback acts on the whole conjugation-completed kinetic law
    for every original potential operand and spin convention. -/
theorem real_kinetic_pullback (g : Five) (A : FermionConnectionOperand I)
    (sigma : FermionSpinConvention) :
    familyFirstLawEquiv I (originalFamilyBasisOfFive g)
      (fermionRealKinetic I sigma (fun mu => rebaseDirection I g (A mu))) =
      fermionRealKinetic I sigma A := by
  have half :
      familyFirstLawEquiv I (originalFamilyBasisOfFive g)
        (fermionKineticHalf I sigma (fun mu => rebaseDirection I g (A mu))) =
        fermionKineticHalf I sigma A := by
    simpa only [rebaseDirection, fermionTransformedPotential, Matrix.zero_mul, smul_zero, sub_zero]
      using actual_family_first_kinetic_transformed_square I (originalFamilyBasisOfFive g) A sigma
  unfold fermionRealKinetic fermionRealCompletion
  rw [map_smul, map_add, ← actual_family_first_law_hc, half]

/-- The finite kinetic increment and the full current have the same
    pullback, with the potential and the direction changed by the same matrix. -/
theorem kinetic_increment_pullback (g : Five) (A B : FermionConnectionOperand I)
    (sigma : FermionSpinConvention) :
    familyFirstLawEquiv I (originalFamilyBasisOfFive g)
      (fermionRealKinetic I sigma (fun mu => rebaseDirection I g ((A + B) mu))) =
        fermionRealKinetic I sigma A + fermionRealCurrent I sigma B ∧
    familyFirstLawEquiv I (originalFamilyBasisOfFive g)
      (fermionRealCurrent I sigma (fun mu => rebaseDirection I g (B mu))) =
        fermionRealCurrent I sigma B := by
  have addDirection :
      (fun mu => rebaseDirection I g ((A + B) mu)) =
        ((fun mu => rebaseDirection I g (A mu)) +
         (fun mu => rebaseDirection I g (B mu)) : FermionConnectionOperand I) := by
    funext mu
    simp only [Pi.add_apply, rebaseDirection, mul_add, add_mul]
  have total := real_kinetic_pullback I g (A + B) sigma
  refine ⟨total.trans (kinetic_add I sigma A B), ?_⟩
  rw [addDirection, kinetic_add I sigma (fun mu => rebaseDirection I g (A mu))
      (fun mu => rebaseDirection I g (B mu)), map_add, real_kinetic_pullback I g A sigma,
    kinetic_add I sigma A B] at total
  exact add_left_cancel total

theorem frame_direction_square (g : Five) (frame : CoordinatePoint ≃L[ℝ] CoordinatePoint)
    (T : Dir) :
    (fun mu => rebaseDirection I g (fermionFramePotential I frame T mu)) =
      fermionFramePotential I frame (rebaseDirection I g T) := by
  funext mu
  simp only [rebaseDirection, fermionFramePotential, mul_smul_comm, smul_mul_assoc]

/-- Taking the finite increment of the original formed potential at the
    licensed metric and marked point yields precisely the registered current. -/
theorem registered_current_is_formed_increment (law : LocalLaw.LocalLawParameters) (x : Src)
    (T : Dir) :
    let H := x.original.old.data.metric
    let A := fermionFormedConnection I x.point x.connection
    let B := fermionFramePotential I (admittedEHPointFrame H.val H.property x.point) T
    fermionEHKineticDensity I H.val H.property x.point (A + B) =
      @HAdd.hAdd (FermionJetLaw I) (FermionJetLaw I) (FermionJetLaw I) inferInstance
        (fermionEHKineticDensity I H.val H.property x.point A) (Read law x (.fermionCurrent T)) := by
  intro H A B
  change fermionEHKineticDensity I H.val H.property x.point (A + B) =
    fermionEHKineticDensity I H.val H.property x.point A +
      fermionEHCurrentDensity I H.val H.property x.point T
  unfold fermionEHKineticDensity fermionEHCurrentDensity fermionEHCurrent fermionFrameRealCurrent
  rw [kinetic_add, smul_add]

/-- Pulling the registered full polynomial back from the transformed marked
    question recovers its original answer at the same admitted metric and point. -/
theorem registered_current_pullback (law : LocalLaw.LocalLawParameters) (g : Five)
    (x : Src) (T : Dir) :
    familyFirstLawEquiv I (originalFamilyBasisOfFive g)
      (Read law (Act g x) (.fermionCurrent (rebaseDirection I g T))) =
      Read law x (.fermionCurrent T) := by
  let H := x.original.old.data.metric
  let frame := admittedEHPointFrame H.val H.property x.point
  change familyFirstLawEquiv I (originalFamilyBasisOfFive g)
    (fermionEHCurrentDensity I H.val H.property x.point (rebaseDirection I g T)) =
    fermionEHCurrentDensity I H.val H.property x.point T
  unfold fermionEHCurrentDensity fermionEHCurrent fermionFrameRealCurrent
  rw [map_smul]
  apply congrArg (fun z : FermionJetLaw I => (nativeRealClockVolume (originalEHActMetric H.val x.point) : ℂ) • z)
  rw [← frame_direction_square I g frame T]
  exact (kinetic_increment_pullback I g (fermionFormedConnection I x.point x.connection)
    (fermionFramePotential I frame T) (fermionFrameSpin frame)).2

end AASC.SMOriginalMarkedCurrent167

namespace AASC.SMOriginalFixedCurrent167

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace AASCMetricConstruction
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.GradedGauge AASCKleinGordon.StructuralSM.CustodialFamilyReception
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open AASC.SMOriginalMarkedCurrent167

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Dir" => Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ
local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.observe a s Ω n I
local notation "Ans" => SSMOriginalCurrentLawQuestions.answers a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Act" => AASC.SMOriginalCurrentLicense165.changeSource a s Ω n I
local notation "ActH" => AASC.SMOriginalCurrentLicense165.changeHistory a s Ω n I

/-- Read each original spin-(0,0) coefficient in the frame of this marked source. -/
def recoverDirection (x : Src) (polynomial : FermionJetLaw I) : Dir :=
  fun i j => (nativeRealClockVolume (originalEHActMetric x.original.old.data.metric.val x.point) : ℂ)⁻¹ *
    fermionCurrentCoefficient I (i,0) (j,0) polynomial

theorem registered_direction_readback (law : LocalLaw.LocalLawParameters) (x : Src)
    (T : Dir) (hT : T.IsHermitian) :
    recoverDirection a s Ω n I x (Read law x (.fermionCurrent T)) = T := by
  let H := x.original.old.data.metric
  have nz : (nativeRealClockVolume (originalEHActMetric H.val x.point) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (fermion_eh_volume_positive H.val H.property x.point))
  apply Matrix.ext
  intro i j
  change (nativeRealClockVolume (originalEHActMetric H.val x.point) : ℂ)⁻¹ *
    fermionCurrentCoefficient I (i,0) (j,0) (fermionEHCurrentDensity I H.val H.property x.point T) = T i j
  rw [fermion_eh_current_density_coefficient I H.val H.property x.point T hT i j,
    ← mul_assoc, inv_mul_cancel₀ nz, one_mul]

theorem registered_directions_equal_iff (law : LocalLaw.LocalLawParameters) (x : Src)
    (T U : Dir) (hT : T.IsHermitian) (hU : U.IsHermitian) :
    Read law x (.fermionCurrent T) = Read law x (.fermionCurrent U) ↔ T = U := by
  constructor
  · intro same
    exact (registered_direction_readback a s Ω n I law x T hT).symm.trans
      ((congrArg (recoverDirection a s Ω n I x) same).trans
        (registered_direction_readback a s Ω n I law x U hU))
  · rintro rfl
    rfl

theorem fixed_direction_iff_commutes (g : Five) (T : Dir) :
    T = rebaseDirection I g T ↔ Commute (internalFamilyMatrix I (originalFamilyBasisOfFive g)) T := by
  let R := internalFamilyMatrix I (originalFamilyBasisOfFive g)
  have right : R * R.conjTranspose = 1 := actual_family_internal_inverse_star I (originalFamilyBasisOfFive g)
  have left : R.conjTranspose * R = 1 := actual_family_internal_star_inverse I (originalFamilyBasisOfFive g)
  change T = R * T * R.conjTranspose ↔ R * T = T * R
  constructor
  · intro fixed
    calc
      R * T = (R * T) * (R.conjTranspose * R) := by rw [left, Matrix.mul_one]
      _ = (R * T * R.conjTranspose) * R := (mul_assoc _ _ _).symm
      _ = T * R := congrArg (fun M => M * R) fixed.symm
  · intro commutes
    rw [commutes, mul_assoc, right, Matrix.mul_one]

/-- The direction label is held fixed while the complete answered polynomial is pulled back. -/
theorem registered_fixed_current_iff (law : LocalLaw.LocalLawParameters) (g : Five)
    (x : Src) (T : Dir) (hT : T.IsHermitian) :
    familyFirstLawEquiv I (originalFamilyBasisOfFive g) (Read law (Act g x) (.fermionCurrent T)) =
        Read law x (.fermionCurrent T) ↔
      Commute (internalFamilyMatrix I (originalFamilyBasisOfFive g)) T := by
  let e := familyFirstLawEquiv I (originalFamilyBasisOfFive g)
  have hu : (rebaseDirection I g T).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose (internalFamilyMatrix I (originalFamilyBasisOfFive g)) hT
  have faithful := registered_directions_equal_iff a s Ω n I law (Act g x) T (rebaseDirection I g T) hT hu
  have square := registered_current_pullback a s Ω n I law g x T
  constructor
  · intro fixed
    exact (fixed_direction_iff_commutes I g T).mp
      (faithful.mp (e.injective (fixed.trans square.symm)))
  · intro commutes
    have same := faithful.mpr ((fixed_direction_iff_commutes I g T).mpr commutes)
    exact (congrArg (fun z : FermionJetLaw I => e z) same).trans square

/-- Whole partial answers agree at a failed word; on an attained word their
    equality detects precisely the fixed Hermitian directions. -/
theorem history_fixed_current_iff (law : LocalLaw.LocalLawParameters) (g : Five)
    (h : Hist) (T : Dir) (hT : T.IsHermitian) :
    (Ans law (ActH g h) (.original (.fermionCurrent T))).map
        (fun z : FermionJetLaw I => familyFirstLawEquiv I (originalFamilyBasisOfFive g) z) =
      Ans law h (.original (.fermionCurrent T)) ↔
      Run h.program h.original = none ∨ Commute (internalFamilyMatrix I (originalFamilyBasisOfFive g)) T := by
  change (((Run h.program (Act g h.original)).map
      (fun y => Read law y (.fermionCurrent T))).map _) =
    (Run h.program h.original).map (fun y => Read law y (.fermionCurrent T)) ↔ _
  rw [AASC.SMOriginalCurrentLicense165.whole_run]
  cases run : Run h.program h.original with
  | none => simp
  | some x =>
    simpa only [Option.map_some, Option.some.injEq, reduceCtorEq, false_or] using
      (registered_fixed_current_iff a s Ω n I law g x T hT)

/-- A sign on the original quark-left block moves a Hermitian probe connecting
    it to the lepton-left block, already with one family label. -/
theorem attained_noncommuting_probe (law : LocalLaw.LocalLawParameters) :
    ∃ (g : FiveUnitaryCoefficientGroup Unit)
      (T : Matrix (FermionInternalIndex Unit) (FermionInternalIndex Unit) ℂ),
      T.IsHermitian ∧ ¬ Commute (internalFamilyMatrix Unit (originalFamilyBasisOfFive g)) T ∧
      ∀ x : SSMOriginalCurrentLawSource.Source a s Ω n Unit,
        familyFirstLawEquiv Unit (originalFamilyBasisOfFive g)
          (SSMOriginalCurrentLawQuestions.observe a s Ω n Unit law
            (AASC.SMOriginalCurrentLicense165.changeSource a s Ω n Unit g x) (.fermionCurrent T)) ≠
          SSMOriginalCurrentLawQuestions.observe a s Ω n Unit law x (.fermionCurrent T) := by
  let g : FiveUnitaryCoefficientGroup Unit := ⟨⟨-1, 1, 1⟩, 1⟩
  let u : FermionInternalIndex Unit := .inl ((),0,0)
  let v : FermionInternalIndex Unit := .inr (.inl ((),0))
  let R := internalFamilyMatrix Unit (originalFamilyBasisOfFive g)
  let T := Matrix.single u v (1 : ℂ) + Matrix.single v u (1 : ℂ)
  have uv : u ≠ v := by decide
  have hstar : (Matrix.single u v (1 : ℂ)).conjTranspose = Matrix.single v u (1 : ℂ) := by
    apply Matrix.ext
    intro i j
    by_cases h₁ : u = j <;> by_cases h₂ : v = i <;>
      simp [Matrix.conjTranspose_apply, h₁, h₂]
  have hT : T.IsHermitian := by
    simpa only [T, hstar] using Matrix.isHermitian_add_transpose_self (Matrix.single u v (1 : ℂ))
  have hu : R u u = -1 := by
    change (∑ j : Unit, (-(1 : Matrix Unit Unit ℂ)) () j *
      (Pi.single u 1 : FermionInternalIndex Unit → ℂ) (.inl (j,0,0))) = -1
    rw [Fintype.sum_unique]
    change -((1 : Matrix Unit Unit ℂ) () ()) * (Pi.single u 1 : FermionInternalIndex Unit → ℂ) u = -1
    simp
  have hv : R v v = 1 := by
    change (∑ j : Unit, (1 : Matrix Unit Unit ℂ) () j *
      (Pi.single v 1 : FermionInternalIndex Unit → ℂ) (.inr (.inl (j,0)))) = 1
    rw [Fintype.sum_unique]
    change (1 : Matrix Unit Unit ℂ) () () * (Pi.single v 1 : FermionInternalIndex Unit → ℂ) v = 1
    simp
  have moved : ¬ Commute R T := by
    intro comm
    have atEntry := congrArg (fun M : Matrix (FermionInternalIndex Unit) (FermionInternalIndex Unit) ℂ =>
      M u v) comm.eq
    change (R * (Matrix.single u v (1 : ℂ) + Matrix.single v u (1 : ℂ)) :
        Matrix (FermionInternalIndex Unit) (FermionInternalIndex Unit) ℂ) u v =
      ((Matrix.single u v (1 : ℂ) + Matrix.single v u (1 : ℂ)) * R :
        Matrix (FermionInternalIndex Unit) (FermionInternalIndex Unit) ℂ) u v at atEntry
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.add_apply,
      Matrix.mul_single_apply_same 1 u v u R, Matrix.mul_single_apply_of_ne 1 v u u v (Ne.symm uv) R,
      Matrix.single_mul_apply_same 1 u v v R, Matrix.single_mul_apply_of_ne 1 v u u v uv R,
      hu, hv] at atEntry
    norm_num at atEntry
  exact ⟨g,T,hT,moved, fun x h => moved ((registered_fixed_current_iff a s Ω n Unit law g x T hT).mp h)⟩

end AASC.SMOriginalFixedCurrent167

namespace AASC.SMOriginalCurrentHistory167

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.GradedGauge AASCKleinGordon.StructuralSM.CustodialFamilyReception
open AASCMetricConstruction AASCMetricityOriginalAssembly
open SSMOriginalCurrentLawSource SSMOriginalCurrentLawQuestions SSMOriginalCurrentLawCanonical
open AASC.SMOriginalMarkedCurrent167

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Direction" => Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ
local notation "Act" => AASC.SMOriginalCurrentLicense165.changeSource a s Ω n I
local notation "HistAct" => AASC.SMOriginalCurrentLicense165.changeHistory a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.observe a s Ω n I
local notation "Answers" => SSMOriginalCurrentLawCanonical.actualAnswers a s Ω n I
local notation "Pull" => familyFirstLawEquiv I
local notation "BasisOf" => originalFamilyBasisOfFive
local notation "FieldOf" => AASC.SMOriginalCurrentLicense165.preField a s Ω n I
local notation "Normalize" => AASC.SMOriginalSourceLift164.normalizedField a s Ω n I
local notation "Packet" => AASC.SMOriginalSourceLift164.fieldCoefficients a s Ω n I

/-- Reachability retains the entire formed connection and Higgs function at their original point. -/
theorem reached_operands (w : Word Ω n) (x y : Src) (reached : Run w x = some y) :
    y.point = x.point ∧ HEq y.connection x.connection ∧ HEq y.higgs x.higgs := by
  rw [actual_run_is_original_run] at reached
  cases result : SSMOriginalReceivingNeutralHistories.neutralRun a s Ω n I w x.original with
  | none =>
    rw [result] at reached
    contradiction
  | some v =>
    rw [result] at reached
    have eq : replaceOriginal a s Ω n I x v = y := Option.some.inj reached
    subst y
    exact ⟨rfl, HEq.rfl, HEq.rfl⟩

/-- The actual failure index is preserved for every original future, including a failed prefix. -/
theorem future_first_failure (g : Five) (h : Hist) (w : Word Ω n) :
    historyFirstFailure a s Ω n I (SSMOriginalCurrentLawSource.append a s Ω n I (HistAct g h) w) =
      historyFirstFailure a s Ω n I (SSMOriginalCurrentLawSource.append a s Ω n I h w) := by
  unfold SSMOriginalCurrentLawCanonical.historyFirstFailure
  rw [actual_exact_original_first_failure, actual_exact_original_first_failure]
  exact SSMOriginalReceivingNeutralBasisHistories.actual_changed_neutral_first_failure
    a s Ω n I g (h.program ++ w) h.original.original

/-- Both optional answers are taken from the original task after the entire history. -/
theorem partial_current_pullback (law : LocalLaw.LocalLawParameters) (g : Five) (h : Hist) (T : Direction) :
    (Answers law (HistAct g h) (.original (.fermionCurrent (rebaseDirection I g T)))).map
      (fun q => Pull (BasisOf g) q) = Answers law h (.original (.fermionCurrent T)) := by
  change ((Run h.program (Act g h.original)).map
    (fun z => Read law z (.fermionCurrent (rebaseDirection I g T)))).map _ =
      (Run h.program h.original).map (fun z => Read law z (.fermionCurrent T))
  rw [AASC.SMOriginalCurrentLicense165.whole_run]
  cases Run h.program h.original with
  | none => rfl
  | some z => exact congrArg some (registered_current_pullback a s Ω n I law g z T)

/-- The original canonical metric licence gives an attained endpoint and its entire current response.
The changed history reaches the change of that very endpoint. -/
theorem licensed_current_endpoint (law : LocalLaw.LocalLawParameters) (g : Five) (h : Hist)
    (m : Option MetricField) (licensed : constructedLicensing (task a s Ω n I law) h m) :
    ∃ z : Src, Run h.program h.original = some z ∧
      Run (HistAct g h).program (HistAct g h).original = some (Act g z) ∧
      m = some (currentMetric a s Ω n I (neutralToRaw a s Ω n I z.original)) ∧
      (z.point = h.original.point ∧ HEq z.connection h.original.connection ∧ HEq z.higgs h.original.higgs) ∧
      constructedLicensing (task a s Ω n I law) (HistAct g h) m ∧
      ∀ T : Direction, Answers law h (.original (.fermionCurrent T)) =
        some (Pull (BasisOf g) (Read law (Act g z) (.fermionCurrent (rebaseDirection I g T)))) := by
  obtain ⟨z, reached, metric⟩ :=
    licensed_current_law_metric_has_actual_endpoint a s Ω n I law h m licensed
  refine ⟨z, reached, ?_, metric, reached_operands a s Ω n I h.program h.original z reached,
    (AASC.SMOriginalCurrentLicense165.original_metric_license a s Ω n I law g h m).mpr licensed, ?_⟩
  · change Run h.program (Act g h.original) = some (Act g z)
    rw [AASC.SMOriginalCurrentLicense165.whole_run, reached]
    rfl
  · intro T
    change (Run h.program h.original).map (fun y => Read law y (.fermionCurrent T)) = _
    rw [reached, Option.map_some]
    exact congrArg some (registered_current_pullback a s Ω n I law g z T).symm

/-- Original preparation before evaluation supplies the licence and both full current responses. -/
theorem prepared_current_receipt (law : LocalLaw.LocalLawParameters) (g : Five)
    (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
    (p : CoordinatePoint) (d : p ∈ Ω) (A : FormedConnectionAt p) (H : BosonicJet.FormedHiggsAt p) :
    let h := preparedHistory a s Ω n I z F μ p d A H
    constructedLicensing (task a s Ω n I law) h (actualMetric a s Ω n I h) ∧
    constructedLicensing (task a s Ω n I law) (HistAct g h) (actualMetric a s Ω n I h) ∧
    ∀ T : Direction,
      Answers law (HistAct g h) (.original (.fermionCurrent (rebaseDirection I g T))) =
        some (Read law (Act g h.original) (.fermionCurrent (rebaseDirection I g T))) ∧
      Answers law h (.original (.fermionCurrent T)) =
        some (Pull (BasisOf g) (Read law (Act g h.original) (.fermionCurrent (rebaseDirection I g T)))) := by
  let h := preparedHistory a s Ω n I z F μ p d A H
  refine ⟨actual_prepared_current_law_is_canonically_licensed a s Ω n I law z F μ p d A H,
    AASC.SMOriginalCurrentLicense165.original_preparation_license a s Ω n I law g z F μ p d A H, ?_⟩
  intro T
  exact ⟨rfl, congrArg some (registered_current_pullback a s Ω n I law g h.original T).symm⟩

/-- The class of source implementers remains exactly the one computed from the full fields
when every registered current direction travels with the marked question on every programme. -/
theorem implementer_with_all_current_queries (law : LocalLaw.LocalLawParameters) (x y : Src) :
    (∃! g : Five,
      (g ∈ SourceQualified.LiftFamily.implementingMaps (Packet law (FieldOf x)) (Packet law (FieldOf y)) ∧
        Act g x = y) ∧
      ∀ (w : Word Ω n) (T : Direction),
        (Answers law (⟨y, w⟩ : Hist) (.original (.fermionCurrent (rebaseDirection I g T)))).map
          (fun q => Pull (BasisOf g) q) = Answers law (⟨x, w⟩ : Hist) (.original (.fermionCurrent T))) ↔
    Normalize (FieldOf x) = Normalize (FieldOf y) ∧ x.higgs.value = y.higgs.value := by
  have attach := AASC.SMOriginalMarkedHiggs166.full_original_implementer_exists_unique a s Ω n I law x y
  constructor
  · rintro ⟨g, ⟨lifted, _⟩, _⟩
    obtain ⟨normal, higgs, _⟩ := (AASC.SMOriginalMarkedHiggs166.lifted_implementer_iff a s Ω n I law g x y).mp lifted
    exact ⟨normal, higgs⟩
  · intro retained
    obtain ⟨g, lifted, unique⟩ := attach.mpr retained
    refine ⟨g, ⟨lifted, ?_⟩, fun j hj => unique j hj.1⟩
    intro w T
    rw [← lifted.2]
    exact partial_current_pullback a s Ω n I law g (⟨x, w⟩ : Hist) T

end AASC.SMOriginalCurrentHistory167

#check AASC.SMOriginalMarkedCurrent167.rebaseDirection
#print axioms AASC.SMOriginalMarkedCurrent167.rebaseDirection
#check AASC.SMOriginalMarkedCurrent167.real_kinetic_pullback
#print axioms AASC.SMOriginalMarkedCurrent167.real_kinetic_pullback
#check AASC.SMOriginalMarkedCurrent167.kinetic_increment_pullback
#print axioms AASC.SMOriginalMarkedCurrent167.kinetic_increment_pullback
#check AASC.SMOriginalMarkedCurrent167.frame_direction_square
#print axioms AASC.SMOriginalMarkedCurrent167.frame_direction_square
#check AASC.SMOriginalMarkedCurrent167.registered_current_is_formed_increment
#print axioms AASC.SMOriginalMarkedCurrent167.registered_current_is_formed_increment
#check AASC.SMOriginalMarkedCurrent167.registered_current_pullback
#print axioms AASC.SMOriginalMarkedCurrent167.registered_current_pullback
#check AASC.SMOriginalFixedCurrent167.recoverDirection
#print axioms AASC.SMOriginalFixedCurrent167.recoverDirection
#check AASC.SMOriginalFixedCurrent167.registered_direction_readback
#print axioms AASC.SMOriginalFixedCurrent167.registered_direction_readback
#check AASC.SMOriginalFixedCurrent167.registered_directions_equal_iff
#print axioms AASC.SMOriginalFixedCurrent167.registered_directions_equal_iff
#check AASC.SMOriginalFixedCurrent167.fixed_direction_iff_commutes
#print axioms AASC.SMOriginalFixedCurrent167.fixed_direction_iff_commutes
#check AASC.SMOriginalFixedCurrent167.registered_fixed_current_iff
#print axioms AASC.SMOriginalFixedCurrent167.registered_fixed_current_iff
#check AASC.SMOriginalFixedCurrent167.history_fixed_current_iff
#print axioms AASC.SMOriginalFixedCurrent167.history_fixed_current_iff
#check AASC.SMOriginalFixedCurrent167.attained_noncommuting_probe
#print axioms AASC.SMOriginalFixedCurrent167.attained_noncommuting_probe
#check AASC.SMOriginalCurrentHistory167.reached_operands
#print axioms AASC.SMOriginalCurrentHistory167.reached_operands
#check AASC.SMOriginalCurrentHistory167.future_first_failure
#print axioms AASC.SMOriginalCurrentHistory167.future_first_failure
#check AASC.SMOriginalCurrentHistory167.partial_current_pullback
#print axioms AASC.SMOriginalCurrentHistory167.partial_current_pullback
#check AASC.SMOriginalCurrentHistory167.licensed_current_endpoint
#print axioms AASC.SMOriginalCurrentHistory167.licensed_current_endpoint
#check AASC.SMOriginalCurrentHistory167.prepared_current_receipt
#print axioms AASC.SMOriginalCurrentHistory167.prepared_current_receipt
#check AASC.SMOriginalCurrentHistory167.implementer_with_all_current_queries
#print axioms AASC.SMOriginalCurrentHistory167.implementer_with_all_current_queries
