import SSMOriginalHistoryLift172Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalPhaseStep173

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricityOriginalAssembly
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.BosonicJet
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open SSMOriginalCurrentLawCanonical AASC.SMOriginalOrbit169
open scoped ComplexOrder MatrixOrder

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Raw" => neutralToRaw a s Ω n I
local notation "Charged" => representedChargedParameters a s Ω n I
local notation "Exec" => SSMOriginalCurrentLawSource.execute a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Fail" => SSMOriginalCurrentLawSource.firstFailure a s Ω n I

def flipSource (x : Src) : Src :=
  {x with original := {x.original with phases := flipDiagonal I x.original.phases}}

def flipHistory (h : Hist) : Hist :=
  {h with original := flipSource a s Ω n I h.original}

local notation "Flip" => flipSource a s Ω n I
local notation "FlipH" => flipHistory a s Ω n I

/-- Diagonal entries of the positive-response matrix come from the fixed
    separated diagonal. Every off-diagonal phase retains its original value. -/
theorem charged_factor_flip (z : EdgePhases I) :
    uniformChargedFactor (flipDiagonal I z) = uniformChargedFactor z := by
  have response : uniformChargedResponse (flipDiagonal I z) = uniformChargedResponse z := by
    apply Matrix.ext
    intro i j
    by_cases same : i = j
    · subst j
      exact (phaseResponse_diag _ separatedDiagonal i).trans (phaseResponse_diag z separatedDiagonal i).symm
    · exact (phaseResponse_off _ separatedDiagonal same).trans
        ((if_neg same).trans (phaseResponse_off z separatedDiagonal same).symm)
  exact congrArg (fun M : Matrix I I ℂ => CFC.sqrt M) response

theorem charged_same (x : Src) : Charged (Flip x).original = Charged x.original := by
  exact congrArg (fun m : Matrix I I ℂ =>
    ({up := reexpressFamilyArrow x.original.basis.familyBasis .upRight .quarkLeft upYukawa
      down := reexpressFamilyArrow x.original.basis.familyBasis .downRight .quarkLeft m
      chargedLepton := reexpressFamilyArrow x.original.basis.familyBasis .chargedRight .leptonLeft leptonYukawa}
      : ChargedSM.YukawaParameters I)) (charged_factor_flip I x.original.phases)

/-- The neutral operation receives the identical raw diagram, including the
    complete represented charged parameters at the original stored basis. -/
theorem raw_same (x : Src) : Raw (Flip x).original = Raw x.original :=
  congrArg (fun c : ChargedSM.YukawaParameters I =>
    (⟨x.original.native, x.original.old, c⟩ : RawDiagramSource a s Ω n I)) (charged_same a s Ω n I x)

theorem packet_same (law : LocalLaw.LocalLawParameters) (x : Src) :
    actualNeutralCoefficientPacket a s Ω n I law (Flip x).original =
      actualNeutralCoefficientPacket a s Ω n I law x.original := by
  apply ChargedNeutralPacket.ext
  · exact congrArg (fun c : ChargedSM.YukawaParameters I => (⟨c.up, c.down⟩ : Flavor.YukawaPair I))
      (charged_same a s Ω n I x)
  · apply Subtype.ext
    apply MajoranaPair.ext
    · exact congrArg ChargedSM.YukawaParameters.chargedLepton (charged_same a s Ω n I x)
    · rfl

/-- The successful original raw operation writes precisely the returned native
    and old records. The formed fields and phase history survive that write. -/
theorem execute_flip (op : SourceOperation Ω n) (x : Src) :
    Exec op (Flip x) = (Exec op x).map Flip := by
  unfold SSMOriginalCurrentLawSource.execute neutralExecute
  rw [raw_same]
  cases AASCKleinGordon.StructuralSM.RetainedSource.execute a s Ω n I op (Raw x.original) <;> rfl

theorem run_flip (word : List (SourceOperation Ω n)) (x : Src) :
    Run word (Flip x) = (Run word x).map Flip := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
    simp only [SSMOriginalCurrentLawSource.run, execute_flip]
    cases SSMOriginalCurrentLawSource.execute a s Ω n I op x with
    | none => rfl
    | some y => exact ih y

theorem failure_flip (word : List (SourceOperation Ω n)) (x : Src) :
    Fail word (Flip x) = Fail word x := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
    simp only [SSMOriginalCurrentLawSource.firstFailure, execute_flip]
    cases SSMOriginalCurrentLawSource.execute a s Ω n I op x with
    | none => rfl
    | some y => exact congrArg (Option.map Nat.succ) (ih y)

theorem source_gate_flip (x : Src) :
    neutralSourceGate a s Ω n I (Flip x).original ↔ neutralSourceGate a s Ω n I x.original := by
  unfold neutralSourceGate
  rw [raw_same]

theorem history_gate_flip (h : Hist) :
    SSMOriginalCurrentLawSource.historyGate a s Ω n I (FlipH h) ↔
      SSMOriginalCurrentLawSource.historyGate a s Ω n I h := by
  change (neutralSourceGate a s Ω n I (Flip h.original).original ∧
    Fail h.program (Flip h.original) = none) ↔
    (neutralSourceGate a s Ω n I h.original.original ∧ Fail h.program h.original = none)
  rw [source_gate_flip, failure_flip]

theorem metric_flip (h : Hist) :
    actualMetric a s Ω n I (FlipH h) = actualMetric a s Ω n I h := by
  change (Run h.program (Flip h.original)).map (fun x => currentMetric a s Ω n I (Raw x.original)) =
    (Run h.program h.original).map (fun x => currentMetric a s Ω n I (Raw x.original))
  rw [run_flip]
  cases Run h.program h.original with
  | none => rfl
  | some x =>
    exact congrArg (fun d : RawDiagramSource a s Ω n I => some (currentMetric a s Ω n I d))
      (raw_same a s Ω n I x)

theorem license_flip (law : LocalLaw.LocalLawParameters) (h : Hist) (m : Option MetricField) :
    constructedLicensing (task a s Ω n I law) (FlipH h) m ↔
      constructedLicensing (task a s Ω n I law) h m := by
  rw [canonical_license_exact_original_metric_projection, canonical_license_exact_original_metric_projection,
    history_gate_flip, metric_flip]

end AASC.SMOriginalPhaseStep173

namespace AASC.SMOriginalPhaseRead173

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration AASCMetricityOriginalAssembly
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.GradedGauge
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASCKleinGordon.StructuralSM.BosonicJet AASCKleinGordon.StructuralSM.CommonBosonicJet
open AASCKleinGordon.StructuralSM.CommonBosonicDensity
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASC.SMOriginalPhaseStep173 AASC.SMOriginalCurrentLicense165 AASC.SMOriginalNeutralBoundary166

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Flip" => flipSource a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.observe a s Ω n I
local notation "Complete" => SSMOriginalCurrentLawQuestions.completeObserve a s Ω n I
local notation "Step" => SSMOriginalCurrentLawSource.execute a s Ω n I

/-- Packet equality reflects every older registered context here because the
    original native history, apparatus record and mass are kept literally. -/
theorem old_context_read_flip (law : LocalLaw.LocalLawParameters) (x : Src)
    (q : SRContextQuery (NeutralQuestion Ω n I) (SourceOperation Ω n)) :
    Read law (Flip x) (.old q) = Read law x (.old q) := by
  let y := Flip x
  let one := changeSource a s Ω n I (1 : FiveUnitaryCoefficientGroup I) y
  have same : one = y := by
    simp only [one, changeSource, change_neutral_basis_one]
  have reflected :
      (Read law one .chargedPolynomial = Read law x .chargedPolynomial ∧
        Read law one (.old (.original .weinberg)) = Read law x (.old (.original .weinberg))) ↔
      ∀ u, Read law one (.old u) = Read law x (.old u) :=
    two_registered_readers_iff_neutral_contexts a s Ω n I law (1 : FiveUnitaryCoefficientGroup I)
      y x rfl rfl rfl
  rw [same] at reflected
  exact reflected.mp ((two_registered_readers_iff_packet a s Ω n I law y x).mpr
    (packet_same a s Ω n I law x)) q

/-- The formed kinetic term uses the same original metric, point and
    connection. Only the charged coefficient slot requires an equality. -/
theorem fermion_polynomial_flip (x : Src) :
    sameEHFermionPolynomial a s Ω n I (Flip x) = sameEHFermionPolynomial a s Ω n I x := by
  unfold sameEHFermionPolynomial
  rw [charged_same a s Ω n I x]
  rfl

/-- The complete mixed polynomial retains its bosonic summand and the entire
    included fermion polynomial at the original endpoint. -/
theorem common_polynomial_flip (law : LocalLaw.LocalLawParameters) (x : Src) :
    commonSameEHLocalLaw a s Ω n I law (Flip x) = commonSameEHLocalLaw a s Ω n I law x := by
  unfold commonSameEHLocalLaw
  rw [fermion_polynomial_flip a s Ω n I x]
  rfl

theorem primitive_read_flip (law : LocalLaw.LocalLawParameters) (x : Src)
    (q : SSMOriginalCurrentLawQuestions.Question Ω n I) :
    Read law (Flip x) q = Read law x q := by
  cases q with
  | old u => exact old_context_read_flip a s Ω n I law x u
  | chargedPolynomial => exact congrArg (physicalChargedLaw I) (charged_same a s Ω n I x)
  | fermionPolynomial => exact fermion_polynomial_flip a s Ω n I x
  | commonPolynomial => exact common_polynomial_flip a s Ω n I law x
  | higgsDensity => rfl
  | yangMillsComponents => rfl
  | bosonicDensity => rfl
  | higgsCurrent mark => rfl
  | fermionCurrent mark => rfl

/-- Domain queries read the native step's success bit. Each future query
    preserves none, or compares the original successor and its literal flip. -/
theorem complete_read_flip (law : LocalLaw.LocalLawParameters) (x : Src)
    (q : SSMOriginalCurrentLawQuestions.CompleteQuestion Ω n I) :
    Complete law (Flip x) q = Complete law x q := by
  induction q generalizing x with
  | original q => exact primitive_read_flip a s Ω n I law x q
  | domain op =>
    change (Step op (Flip x)).isSome = (Step op x).isSome
    rw [execute_flip a s Ω n I op x]
    cases Step op x <;> rfl
  | after op q ih =>
    change (Step op (Flip x)).map (fun y => Complete law y q) =
      (Step op x).map (fun y => Complete law y q)
    rw [execute_flip a s Ω n I op x]
    cases Step op x with
    | none => rfl
    | some y => exact congrArg some (ih y)

end AASC.SMOriginalPhaseRead173

namespace AASC.SMOriginalPhaseExperiments173

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricityOriginalAssembly
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.PhysicalOperative AASCKleinGordon.StructuralSM.BosonicJet
open AASC.SMOriginalCurrentLicense165 AASC.SMOriginalMetricRange169 AASC.SMOriginalOrbit169
open AASC.SMOriginalWeakCPPreparations170 AASC.SMOriginalPhasePair172
open AASC.SMOriginalPhaseStep173 AASC.SMOriginalPhaseRead173 SSMOriginalCurrentLawCanonical

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Word" => SSMOriginalCurrentLawSource.Word Ω n
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Append" => SSMOriginalCurrentLawSource.append a s Ω n I
local notation "Ans" => SSMOriginalCurrentLawQuestions.answers a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.completeObserve a s Ω n I
local notation "SourceFlip" => flipSource a s Ω n I
local notation "HistFlip" => flipHistory a s Ω n I
local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Scale" => {r : ℝ // 0 < r}
local notation "Failure" => SSMOriginalCurrentLawCanonical.historyFirstFailure a s Ω n I
local notation "Licence" => AASCMetricityOriginalAssembly.constructedLicensing
local notation "Task" => SSMOriginalCurrentLawCanonical.task a s Ω n I

theorem answers_flip (law : LocalLaw.LocalLawParameters) (h : Hist)
    (q : SSMOriginalCurrentLawQuestions.CompleteQuestion Ω n I) :
    Ans law (HistFlip h) q = Ans law h q := by
  change (Run h.program (SourceFlip h.original)).map (fun x => Read law x q) =
    (Run h.program h.original).map (fun x => Read law x q)
  rw [run_flip]
  cases reached : Run h.program h.original with
  | none => rfl
  | some y => exact congrArg some (complete_read_flip a s Ω n I law y q)

/-- Includes the originally returned metric and every question in the native dependent output. -/
theorem complete_output_flip (law : LocalLaw.LocalLawParameters) (h : Hist) :
    actualCompleteOutput a s Ω n I law (HistFlip h) = actualCompleteOutput a s Ω n I law h := by
  funext q
  cases q with
  | inl tag => exact metric_flip a s Ω n I h
  | inr question => exact answers_flip a s Ω n I law h question

/-- Run exactly the same appended finite programme on both original histories. -/
theorem suffix_licence_and_failure (law : LocalLaw.LocalLawParameters) (h : Hist) (w : Word)
    (m : Option MetricField) :
    Failure (Append (HistFlip h) w) = Failure (Append h w) ∧
      (Licence (Task law) (Append (HistFlip h) w) m ↔ Licence (Task law) (Append h w) m) := by
  exact ⟨failure_flip a s Ω n I (h.program ++ w) h.original, license_flip a s Ω n I law (Append h w) m⟩

/-- Each word indexes the original full dependent profile and the original boundary's first failure. -/
def suffixProfile (law : LocalLaw.LocalLawParameters) (h : Hist) :=
  ((fun w : Word => actualCompleteOutput a s Ω n I law (Append h w)), (Task law).boundaryWork h)

theorem suffix_profile_flip (law : LocalLaw.LocalLawParameters) (h : Hist) :
    suffixProfile a s Ω n I law (HistFlip h) = suffixProfile a s Ω n I law h := by
  apply Prod.ext
  · funext w
    exact complete_output_flip a s Ω n I law (Append h w)
  · funext w
    exact failure_flip a s Ω n I (h.program ++ w) h.original

theorem tested_flip_is_original_preparation (p : CoordinatePoint) (hp : p ∈ Ω)
    (A : FormedConnectionAt p) (H : FormedHiggsAt p) (target : AdmittedMetricTarget Ω)
    (z : EdgePhases I) (μ : Scale) (g : Five) :
    HistFlip (testedHistory a s Ω n I p hp A H target z μ g) =
      testedHistory a s Ω n I p hp A H target (flipDiagonal I z) μ g := rfl

theorem licensed_pair_all_suffixes [Nonempty I] (law : LocalLaw.LocalLawParameters)
    (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
    (target : AdmittedMetricTarget Ω) (z : EdgePhases I) (μ : Scale) (g : Five) :
    let h := testedHistory a s Ω n I p hp A H target z μ g
    let k := testedHistory a s Ω n I p hp A H target (flipDiagonal I z) μ g
    let m := some (originalEHActMetric target.val)
    Licence (Task law) h m ∧ Licence (Task law) k m ∧
      suffixProfile a s Ω n I law k = suffixProfile a s Ω n I law h ∧
      (∀ w : Word, ∀ metric : Option MetricField,
        Licence (Task law) (Append k w) metric ↔ Licence (Task law) (Append h w) metric) ∧
      (∀ b : Five, changeHistory a s Ω n I b k ≠ h ∧ changeHistory a s Ω n I b h ≠ k) := by
  intro h k m
  obtain ⟨left,right,_,_,_,_,_,apart⟩ := licensed_flip_pair a s Ω n I law p hp A H target z μ g
  have form : HistFlip h = k := tested_flip_is_original_preparation a s Ω n I p hp A H target z μ g
  refine ⟨left.2.2.2.1, right.2.2.2.1, ?_, ?_, apart⟩
  · rw [← form]
    exact suffix_profile_flip a s Ω n I law h
  · intro w metric
    rw [← form]
    exact (suffix_licence_and_failure a s Ω n I law h w metric).2

theorem no_separating_registered_question (law : LocalLaw.LocalLawParameters)
    (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
    (target : AdmittedMetricTarget Ω) (z : EdgePhases I) (μ : Scale) (g : Five) :
    let h := testedHistory a s Ω n I p hp A H target z μ g
    let k := testedHistory a s Ω n I p hp A H target (flipDiagonal I z) μ g
    ¬ ∃ (w : Word) (q : SSMOriginalCurrentLawQuestions.CompleteQuestion Ω n I),
      Ans law (Append k w) q ≠ Ans law (Append h w) q := by
  intro h k
  rintro ⟨w,q,different⟩
  exact different (answers_flip a s Ω n I law (Append h w) q)

/-- A reached, licensed history can issue a further original one-step retarget to
    any independently admitted metric. The partner takes that very same call. -/
theorem joint_next_metric (law : LocalLaw.LocalLawParameters) (h : Hist) (x : Src)
    (m : Option MetricField) (licensed : Licence (Task law) h m)
    (reached : Run h.program h.original = some x) (target : AdmittedMetricTarget Ω) :
    let op := SourceOperation.varyMetric (n := n) (metricJump a s Ω n I
      (neutralToRaw a s Ω n I x.original) target)
    let y := metricEndpoint a s Ω n I x target
    let k := Append h [op]
    let l := Append (HistFlip h) [op]
    Run k.program k.original = some y ∧ Run l.program l.original = some (SourceFlip y) ∧
      Licence (Task law) k (some (originalEHActMetric target.val)) ∧
      Licence (Task law) l (some (originalEHActMetric target.val)) ∧
      (∀ q, Ans law l q = Ans law k q) := by
  intro op y k l
  have single : Run [op] x = some y := by
    change (SSMOriginalCurrentLawSource.execute a s Ω n I op x).bind (Run []) = some y
    exact congrArg (fun possible : Option Src => possible.bind (Run [])) (targeted_step a s Ω n I x target)
  have realRun : Run k.program k.original = some y := by
    change Run (h.program ++ [op]) h.original = some y
    exact (SSMOriginalCurrentLawSource.actual_run_append a s Ω n I h.program [op] h.original).trans
      ((congrArg (fun result : Option Src => result.bind (Run [op])) reached).trans single)
  have otherRun : Run l.program l.original = some (SourceFlip y) := by
    change Run k.program (SourceFlip k.original) = some (SourceFlip y)
    rw [run_flip, realRun, Option.map_some]
  have startGate := ((canonical_license_exact_original_metric_projection a s Ω n I law h m).mp licensed).1
  have endGate : SSMOriginalCurrentLawSource.historyGate a s Ω n I k :=
    ⟨startGate.1, (SSMOriginalCurrentLawSource.actual_no_failure_iff_endpoint a s Ω n I k.program k.original).mpr
      ⟨y,realRun⟩⟩
  have endLicence : Licence (Task law) k (some (originalEHActMetric target.val)) := by
    apply (canonical_license_exact_original_metric_projection a s Ω n I law k _).mpr
    refine ⟨endGate, ?_⟩
    exact (congrArg (fun result : Option Src => result.map
      (fun t => currentMetric a s Ω n I (neutralToRaw a s Ω n I t.original))) realRun).symm
  exact ⟨realRun, otherRun, endLicence, (license_flip a s Ω n I law k _).mpr endLicence,
    fun q => answers_flip a s Ω n I law k q⟩

/-- An actual further metric call on the two tested histories has matching readouts
    and licences, and still returns unequal original diagonal data at the given label. -/
theorem tested_second_metric (law : LocalLaw.LocalLawParameters)
    (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
    (first second : AdmittedMetricTarget Ω) (z : EdgePhases I) (μ : Scale) (g : Five) (i : I) :
    let h := testedHistory a s Ω n I p hp A H first z μ g
    let k := testedHistory a s Ω n I p hp A H first (flipDiagonal I z) μ g
    let x := metricEndpoint a s Ω n I h.original first
    let y := metricEndpoint a s Ω n I x second
    let op := SourceOperation.varyMetric (n := n) (metricJump a s Ω n I
      (neutralToRaw a s Ω n I x.original) second)
    let l := Append h [op]
    let r := Append k [op]
    Run l.program l.original = some y ∧ Run r.program r.original = some (SourceFlip y) ∧
      Licence (Task law) l (some (originalEHActMetric second.val)) ∧
      Licence (Task law) r (some (originalEHActMetric second.val)) ∧
      (∀ q, Ans law r q = Ans law l q) ∧
      y.original.phases.value i i ≠ (SourceFlip y).original.phases.value i i := by
  intro h k x y op l r
  have actual := actual_targeted_readback a s Ω n I law p hp A H first z μ g
  obtain ⟨success, other, lic, otherLic, responses⟩ := joint_next_metric a s Ω n I law h x
    (some (originalEHActMetric first.val)) actual.2.2.2.1 actual.1 second
  exact ⟨success, other, lic, otherLic, responses,
    Ne.symm (AASC.SMOriginalPhaseProvenance172.flipped_diagonal_differs y.original.phases i)⟩

/-- Even on the licensed fibre of one metric, its full registered suffix profile
    cannot decide whether a five-unitary map relates two original histories. -/
theorem history_lift_does_not_descend [Nonempty I] (law : LocalLaw.LocalLawParameters)
    (p : CoordinatePoint) (hp : p ∈ Ω) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
    (target : AdmittedMetricTarget Ω) (z : EdgePhases I) (μ : Scale) (g : Five) :
    let m := some (originalEHActMetric target.val)
    ¬ ∃ classify : _ → _ → Prop, ∀ h k : Hist,
      Licence (Task law) h m → Licence (Task law) k m →
        (classify (suffixProfile a s Ω n I law h) (suffixProfile a s Ω n I law k) ↔
          ∃ b : Five, changeHistory a s Ω n I b h = k) := by
  intro m
  rintro ⟨classify, exactTest⟩
  let h := testedHistory a s Ω n I p hp A H target z μ g
  let k := testedHistory a s Ω n I p hp A H target (flipDiagonal I z) μ g
  obtain ⟨lh,lk,same,_,apart⟩ := licensed_pair_all_suffixes a s Ω n I law p hp A H target z μ g
  have self := (exactTest h h lh lh).mpr ⟨1, history_one a s Ω n I h⟩
  have accepted : classify (suffixProfile a s Ω n I law h) (suffixProfile a s Ω n I law k) := by
    rw [show suffixProfile a s Ω n I law k = suffixProfile a s Ω n I law h from same]
    exact self
  obtain ⟨b,carry⟩ := (exactTest h k lh lk).mp accepted
  exact (apart b).2 carry

end AASC.SMOriginalPhaseExperiments173

#check AASC.SMOriginalPhaseStep173.flipSource
#print axioms AASC.SMOriginalPhaseStep173.flipSource
#check AASC.SMOriginalPhaseStep173.flipHistory
#print axioms AASC.SMOriginalPhaseStep173.flipHistory
#check AASC.SMOriginalPhaseStep173.charged_factor_flip
#print axioms AASC.SMOriginalPhaseStep173.charged_factor_flip
#check AASC.SMOriginalPhaseStep173.charged_same
#print axioms AASC.SMOriginalPhaseStep173.charged_same
#check AASC.SMOriginalPhaseStep173.raw_same
#print axioms AASC.SMOriginalPhaseStep173.raw_same
#check AASC.SMOriginalPhaseStep173.packet_same
#print axioms AASC.SMOriginalPhaseStep173.packet_same
#check AASC.SMOriginalPhaseStep173.execute_flip
#print axioms AASC.SMOriginalPhaseStep173.execute_flip
#check AASC.SMOriginalPhaseStep173.run_flip
#print axioms AASC.SMOriginalPhaseStep173.run_flip
#check AASC.SMOriginalPhaseStep173.failure_flip
#print axioms AASC.SMOriginalPhaseStep173.failure_flip
#check AASC.SMOriginalPhaseStep173.source_gate_flip
#print axioms AASC.SMOriginalPhaseStep173.source_gate_flip
#check AASC.SMOriginalPhaseStep173.history_gate_flip
#print axioms AASC.SMOriginalPhaseStep173.history_gate_flip
#check AASC.SMOriginalPhaseStep173.metric_flip
#print axioms AASC.SMOriginalPhaseStep173.metric_flip
#check AASC.SMOriginalPhaseStep173.license_flip
#print axioms AASC.SMOriginalPhaseStep173.license_flip
#check AASC.SMOriginalPhaseRead173.old_context_read_flip
#print axioms AASC.SMOriginalPhaseRead173.old_context_read_flip
#check AASC.SMOriginalPhaseRead173.fermion_polynomial_flip
#print axioms AASC.SMOriginalPhaseRead173.fermion_polynomial_flip
#check AASC.SMOriginalPhaseRead173.common_polynomial_flip
#print axioms AASC.SMOriginalPhaseRead173.common_polynomial_flip
#check AASC.SMOriginalPhaseRead173.primitive_read_flip
#print axioms AASC.SMOriginalPhaseRead173.primitive_read_flip
#check AASC.SMOriginalPhaseRead173.complete_read_flip
#print axioms AASC.SMOriginalPhaseRead173.complete_read_flip
#check AASC.SMOriginalPhaseExperiments173.answers_flip
#print axioms AASC.SMOriginalPhaseExperiments173.answers_flip
#check AASC.SMOriginalPhaseExperiments173.complete_output_flip
#print axioms AASC.SMOriginalPhaseExperiments173.complete_output_flip
#check AASC.SMOriginalPhaseExperiments173.suffix_licence_and_failure
#print axioms AASC.SMOriginalPhaseExperiments173.suffix_licence_and_failure
#check AASC.SMOriginalPhaseExperiments173.suffixProfile
#print axioms AASC.SMOriginalPhaseExperiments173.suffixProfile
#check AASC.SMOriginalPhaseExperiments173.suffix_profile_flip
#print axioms AASC.SMOriginalPhaseExperiments173.suffix_profile_flip
#check AASC.SMOriginalPhaseExperiments173.tested_flip_is_original_preparation
#print axioms AASC.SMOriginalPhaseExperiments173.tested_flip_is_original_preparation
#check AASC.SMOriginalPhaseExperiments173.licensed_pair_all_suffixes
#print axioms AASC.SMOriginalPhaseExperiments173.licensed_pair_all_suffixes
#check AASC.SMOriginalPhaseExperiments173.no_separating_registered_question
#print axioms AASC.SMOriginalPhaseExperiments173.no_separating_registered_question
#check AASC.SMOriginalPhaseExperiments173.joint_next_metric
#print axioms AASC.SMOriginalPhaseExperiments173.joint_next_metric
#check AASC.SMOriginalPhaseExperiments173.tested_second_metric
#print axioms AASC.SMOriginalPhaseExperiments173.tested_second_metric
#check AASC.SMOriginalPhaseExperiments173.history_lift_does_not_descend
#print axioms AASC.SMOriginalPhaseExperiments173.history_lift_does_not_descend
