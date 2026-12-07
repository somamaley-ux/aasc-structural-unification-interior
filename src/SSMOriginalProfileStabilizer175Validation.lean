import SSMOriginalCochainLift174Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalPacketStep175

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.BosonicJet
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASC.SMOriginalCurrentLicense165

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Word" => SSMOriginalCurrentLawSource.Word Ω n
local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Exec" => SSMOriginalCurrentLawSource.execute a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Packet" => actualNeutralCoefficientPacket a s Ω n I
local notation "X" => changeSource a s Ω n I

/-- The native step writes the raw successor's native and old data. Its
    retained family operands and whole law-indexed packet function survive. -/
theorem step_family_data (op : SourceOperation Ω n) (x y : Src) (hit : Exec op x = some y) :
    (y.original.phases, y.original.basis, y.original.massScale) =
      (x.original.phases, x.original.basis, x.original.massScale) ∧
    (fun law : LocalLaw.LocalLawParameters => Packet law y.original) =
      (fun law : LocalLaw.LocalLawParameters => Packet law x.original) := by
  unfold SSMOriginalCurrentLawSource.execute neutralExecute at hit
  cases raw : AASCKleinGordon.StructuralSM.RetainedSource.execute a s Ω n I op
      (neutralToRaw a s Ω n I x.original) with
  | none =>
    simp only [raw, Option.map_none] at hit
    cases hit
  | some v =>
    simp only [raw, Option.map_some, Option.some.injEq] at hit
    subst y
    exact ⟨rfl, rfl⟩

theorem step_packet (law : LocalLaw.LocalLawParameters) (op : SourceOperation Ω n)
    (x y : Src) (hit : Exec op x = some y) : Packet law y.original = Packet law x.original :=
  congrFun (step_family_data a s Ω n I op x y hit).2 law

theorem reached_packet (law : LocalLaw.LocalLawParameters) (w : Word) (x y : Src)
    (hit : Run w x = some y) : Packet law y.original = Packet law x.original := by
  induction w generalizing x with
  | nil => exact congrArg (fun t : Src => Packet law t.original) (Option.some.inj hit).symm
  | cons op tail ih =>
    cases step : Exec op x with
    | none =>
      simp only [SSMOriginalCurrentLawSource.run, step, Option.bind_none] at hit
      cases hit
    | some v =>
      simp only [SSMOriginalCurrentLawSource.run, step, Option.bind_some] at hit
      exact (ih v hit).trans (step_packet a s Ω n I law op x v step)

/-- The changed basis follows the identical operation, including its failure
    branch, at the level of the original complete formed source. -/
theorem execute_basis (b : Five) (op : SourceOperation Ω n) (x : Src) :
    Exec op (X b x) = (Exec op x).map (X b) := by
  unfold SSMOriginalCurrentLawSource.execute
  change (neutralExecute a s Ω n I op (changeNeutralBasis a s Ω n I b x.original)).map _ =
    ((neutralExecute a s Ω n I op x.original).map _).map _
  rw [actual_changed_source_operation_square]
  cases neutralExecute a s Ω n I op x.original <;> rfl

theorem reached_fixed_iff (law : LocalLaw.LocalLawParameters) (b : Five) (w : Word)
    (x y : Src) (hit : Run w x = some y) :
    b • Packet law y.original = Packet law y.original ↔
      b • Packet law x.original = Packet law x.original := by
  rw [reached_packet a s Ω n I law w x y hit]

/-- On an arbitrary word the optional packet responses agree exactly when
    execution failed or the basis fixes the packet of the actual input. -/
theorem future_packet_equal_iff (law : LocalLaw.LocalLawParameters) (b : Five)
    (w : Word) (x : Src) :
    (Run w (X b x)).map (fun y => Packet law y.original) =
        (Run w x).map (fun y => Packet law y.original) ↔
      Run w x = none ∨ b • Packet law x.original = Packet law x.original := by
  rw [whole_run]
  cases hit : Run w x with
  | none => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  | some y =>
    have action : Packet law (X b y).original = b • Packet law y.original :=
      actual_neutral_packet_basis_square a s Ω n I law b y.original
    have fixes := reached_fixed_iff a s Ω n I law b w x y hit
    constructor
    · intro answer
      exact Or.inr (fixes.mp (action.symm.trans (Option.some.inj answer)))
    · rintro (failed | fixed)
      · cases failed
      · exact congrArg some (action.trans (fixes.mpr fixed))

end AASC.SMOriginalPacketStep175

namespace AASC.SMOriginalFixedRead175

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration AASCMetricityOriginalAssembly
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.GradedGauge
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASCKleinGordon.StructuralSM.BosonicJet AASCKleinGordon.StructuralSM.CommonBosonicJet
open AASCKleinGordon.StructuralSM.CommonBosonicDensity AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.PhysicalConnection AASCKleinGordon.StructuralSM.CustodialFamilyReception
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open SSMOriginalCurrentLawSource SSMOriginalCurrentLawQuestions
open AASC.SMOriginalCurrentLicense165 AASC.SMOriginalNeutralBoundary166 AASC.SMOriginalPacketStep175

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "X" => changeSource a s Ω n I
local notation "Packet" => actualNeutralCoefficientPacket a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.observe a s Ω n I
local notation "Complete" => SSMOriginalCurrentLawQuestions.completeObserve a s Ω n I
local notation "Step" => SSMOriginalCurrentLawSource.execute a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I

/-- The two original questions read the unchanged packet in the two genuinely
    occupied charts. In particular the complete charged polynomial agrees. -/
theorem registered_pair_fixed (law : LocalLaw.LocalLawParameters) (g : Five) (x : Src)
    (fixed : g • Packet law x.original = Packet law x.original) :
    Read law (X g x) .chargedPolynomial = Read law x .chargedPolynomial ∧
      Read law (X g x) (.old (.original .weinberg)) = Read law x (.old (.original .weinberg)) :=
  (two_registered_readers_iff_packet a s Ω n I law (X g x) x).mpr
    ((actual_neutral_packet_basis_square a s Ω n I law g x.original).trans fixed)

/-- Both original kinetic arguments and the volume at the marked point
    survive the chart change. The fixed packet supplies the charged summand. -/
theorem fermion_read_fixed (law : LocalLaw.LocalLawParameters) (g : Five) (x : Src)
    (fixed : g • Packet law x.original = Packet law x.original) :
    sameEHFermionPolynomial a s Ω n I (X g x) = sameEHFermionPolynomial a s Ω n I x := by
  unfold sameEHFermionPolynomial
  apply congrArg₂ (fun K V : FermionJetLaw I => K + V)
  · rfl
  · exact congrArg (fun Y : ChargedSM.LawAlgebra I =>
      (nativeRealClockVolume (sameEHMetric a s Ω n I x) : ℂ) • fermionJetLawInclude I Y)
      (registered_pair_fixed a s Ω n I law g x fixed).1

/-- Keep the original bosonic summand and the full fermion polynomial in
    their common algebra at the same source. -/
theorem common_read_fixed (law : LocalLaw.LocalLawParameters) (g : Five) (x : Src)
    (fixed : g • Packet law x.original = Packet law x.original) :
    commonSameEHLocalLaw a s Ω n I law (X g x) = commonSameEHLocalLaw a s Ω n I law x := by
  unfold commonSameEHLocalLaw
  apply congrArg₂ (fun B F : CommonJetLaw I => B + F)
  · rfl
  · exact congrArg (fun J : FermionJetLaw I => commonFermionLawInclude I J)
      (fermion_read_fixed a s Ω n I law g x fixed)

/-- Compare every native primitive at the identical supplied mark. The
    fixed-label old neutral tests use the actual native/old/mass cohort. -/
theorem primitive_read_fixed (law : LocalLaw.LocalLawParameters) (g : Five) (x : Src)
    (fixed : g • Packet law x.original = Packet law x.original)
    (q : SSMOriginalCurrentLawQuestions.Question Ω n I) :
    Read law (X g x) q = Read law x q := by
  cases q with
  | old u =>
    exact (two_registered_readers_iff_neutral_contexts a s Ω n I law g x x rfl rfl rfl).mp
      (registered_pair_fixed a s Ω n I law g x fixed) u
  | chargedPolynomial => exact (registered_pair_fixed a s Ω n I law g x fixed).1
  | fermionPolynomial => exact fermion_read_fixed a s Ω n I law g x fixed
  | commonPolynomial => exact common_read_fixed a s Ω n I law g x fixed
  | higgsDensity => rfl
  | yangMillsComponents => rfl
  | bosonicDensity => rfl
  | higgsCurrent mark => rfl
  | fermionCurrent mark => rfl

/-- The original domain test is equivariant. Each successful step has the
    same packet at its successor, and hence the very same stabilizer element
    applies at every subsequent question. A failed step returns none. -/
theorem complete_read_fixed (law : LocalLaw.LocalLawParameters) (g : Five) (x : Src)
    (fixed : g • Packet law x.original = Packet law x.original)
    (q : SSMOriginalCurrentLawQuestions.CompleteQuestion Ω n I) :
    Complete law (X g x) q = Complete law x q := by
  induction q generalizing x with
  | original q => exact primitive_read_fixed a s Ω n I law g x fixed q
  | domain op =>
    change (Step op (X g x)).isSome = (Step op x).isSome
    rw [execute_basis a s Ω n I g op x]
    cases Step op x <;> rfl
  | after op q ih =>
    change (Step op (X g x)).map (fun y => Complete law y q) =
      (Step op x).map (fun y => Complete law y q)
    rw [execute_basis a s Ω n I g op x]
    cases step : Step op x with
    | none => rfl
    | some y =>
      have reached : Run [op] x = some y := by
        simp only [SSMOriginalCurrentLawSource.run, step, Option.bind_some]
      have retained := reached_packet a s Ω n I law [op] x y reached
      have nextFixed : g • Packet law y.original = Packet law y.original :=
        (congrArg (fun P : ChargedNeutralPacket I => g • P) retained).trans (fixed.trans retained.symm)
      exact congrArg some (ih y nextFixed)

end AASC.SMOriginalFixedRead175

namespace AASC.SMOriginalProfileStabilizer175

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricityOriginalAssembly
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASCKleinGordon.StructuralSM.PhysicalOperative AASCKleinGordon.StructuralSM.BosonicJet
open SSMOriginalCurrentLawCanonical
open AASC.SMOriginalCurrentLicense165 AASC.SMOriginalLicensedStabilizer165
open AASC.SMOriginalNeutralBoundary166 AASC.SMOriginalPhasePair172 AASC.SMOriginalHistoryFibre172
open AASC.SMOriginalPhaseExperiments173 AASC.SMOriginalPacketStep175 AASC.SMOriginalFixedRead175

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Append" => SSMOriginalCurrentLawSource.append a s Ω n I
local notation "Word" => SSMOriginalCurrentLawSource.Word Ω n
local notation "Ans" => SSMOriginalCurrentLawQuestions.answers a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.observe a s Ω n I
local notation "Complete" => SSMOriginalCurrentLawQuestions.completeObserve a s Ω n I
local notation "ActualOutput" => actualCompleteOutput a s Ω n I
local notation "Profile" => suffixProfile a s Ω n I
local notation "Task" => SSMOriginalCurrentLawCanonical.task a s Ω n I
local notation "Licence" => AASCMetricityOriginalAssembly.constructedLicensing
local notation "Packet" => actualNeutralCoefficientPacket a s Ω n I
local notation "X" => changeSource a s Ω n I
local notation "Act" => AASC.SMOriginalCurrentLicense165.changeHistory a s Ω n I
local notation "Five" => FiveUnitaryCoefficientGroup I

theorem fixed_history_output (law : LocalLaw.LocalLawParameters) (b : Five) (h : Hist)
    (fixed : b • Packet law h.original.original = Packet law h.original.original) :
    ActualOutput law (Act b h) = ActualOutput law h := by
  funext tag
  cases tag with
  | inl u => exact changed_metric a s Ω n I b h
  | inr q =>
    change (Run h.program (X b h.original)).map (fun x => Complete law x q) =
      (Run h.program h.original).map (fun x => Complete law x q)
    rw [whole_run]
    cases hit : Run h.program h.original with
    | none => rfl
    | some x =>
      have same := reached_packet a s Ω n I law h.program h.original x hit
      have atX : b • Packet law x.original = Packet law x.original := by rw [same, fixed]
      exact congrArg some (complete_read_fixed a s Ω n I law b x atX q)

/-- The same original word and all of its native failure positions are used on both sides. -/
theorem fixed_suffix_profile (law : LocalLaw.LocalLawParameters) (b : Five) (h : Hist)
    (fixed : b • Packet law h.original.original = Packet law h.original.original) :
    Profile law (Act b h) = Profile law h := by
  apply Prod.ext
  · funext w
    exact fixed_history_output a s Ω n I law b (Append h w) fixed
  · funext w
    exact changed_first_failure a s Ω n I b (Append h w)

/-- At an actual endpoint the two existing returned answers detect every change
    to the entire packet without adding a question to the original signature. -/
theorem two_returned_answers_iff (law : LocalLaw.LocalLawParameters) (b : Five) (h : Hist) (x : Src)
    (reached : Run h.program h.original = some x) :
    (Ans law (Act b h) (.original .chargedPolynomial) = Ans law h (.original .chargedPolynomial) ∧
      Ans law (Act b h) (.original (.old (.original .weinberg))) =
        Ans law h (.original (.old (.original .weinberg)))) ↔ b • Packet law x.original = Packet law x.original := by
  have moved : Run (Act b h).program (Act b h).original = some (X b x) :=
    (whole_run a s Ω n I b h.program h.original).trans (by rw [reached, Option.map_some])
  have question (q : SSMOriginalCurrentLawQuestions.Question Ω n I) :
      (Ans law (Act b h) (.original q) = Ans law h (.original q)) ↔ Read law (X b x) q = Read law x q := by
    simp only [SSMOriginalCurrentLawQuestions.actual_question_response_is_partial_endpoint, moved, reached,
      Option.map_some, Option.some.injEq]
  rw [question .chargedPolynomial, question (.old (.original .weinberg)),
    two_registered_readers_iff_packet]
  change Packet law (changeNeutralBasis a s Ω n I b x.original) = Packet law x.original ↔ _
  rw [actual_neutral_packet_basis_square]

theorem separating_registered_answer (law : LocalLaw.LocalLawParameters) (b : Five) (h : Hist)
    (x : Src) (reached : Run h.program h.original = some x)
    (different : b • Packet law x.original ≠ Packet law x.original) :
    Ans law (Act b h) (.original .chargedPolynomial) ≠ Ans law h (.original .chargedPolynomial) ∨
      Ans law (Act b h) (.original (.old (.original .weinberg))) ≠
        Ans law h (.original (.old (.original .weinberg))) := by
  classical
  by_cases same : Ans law (Act b h) (.original .chargedPolynomial) = Ans law h (.original .chargedPolynomial)
  · exact Or.inr (fun tensor => different ((two_returned_answers_iff a s Ω n I law b h x reached).mp ⟨same,tensor⟩))
  · exact Or.inl same

theorem reached_profile_iff (law : LocalLaw.LocalLawParameters) (b : Five) (h : Hist) (x : Src)
    (reached : Run h.program h.original = some x) :
    Profile law (Act b h) = Profile law h ↔ b • Packet law x.original = Packet law x.original := by
  constructor
  · intro profile
    have outs := congrFun (congrArg Prod.fst profile) ([] : Word)
    change ActualOutput law (Append (Act b h) []) = ActualOutput law (Append h []) at outs
    have emptyWord (k : Hist) : Append k [] = k := by
      cases k
      simp [SSMOriginalCurrentLawSource.append]
    rw [emptyWord,emptyWord] at outs
    have same (q : SSMOriginalCurrentLawQuestions.CompleteQuestion Ω n I) :
        Ans law (Act b h) q = Ans law h q := congrFun outs (.inr q)
    exact (two_returned_answers_iff a s Ω n I law b h x reached).mp ⟨same _,same _⟩
  · intro fixed
    rw [reached_packet a s Ω n I law h.program h.original x reached] at fixed
    exact fixed_suffix_profile a s Ω n I law b h fixed

/-- Membership is literal equality of the complete registered profile. Closure is
    proved using the two original questions and the successful program endpoint. -/
def profileGroup (law : LocalLaw.LocalLawParameters) (h : Hist) (x : Src)
    (reached : Run h.program h.original = some x) : Subgroup Five where
  carrier := {b | Profile law (Act b h) = Profile law h}
  one_mem' := congrArg (Profile law) (history_one a s Ω n I h)
  mul_mem' := by
    intro b j hb hj
    exact (reached_profile_iff a s Ω n I law _ h x reached).mpr
      ((MulAction.stabilizer Five (Packet law x.original)).mul_mem
        ((reached_profile_iff a s Ω n I law b h x reached).mp hb)
        ((reached_profile_iff a s Ω n I law j h x reached).mp hj))
  inv_mem' := by
    intro b hb
    exact (reached_profile_iff a s Ω n I law _ h x reached).mpr
      ((MulAction.stabilizer Five (Packet law x.original)).inv_mem
        ((reached_profile_iff a s Ω n I law b h x reached).mp hb))

theorem profile_group_eq (law : LocalLaw.LocalLawParameters) (h : Hist) (x : Src)
    (reached : Run h.program h.original = some x) :
    profileGroup a s Ω n I law h x reached = MulAction.stabilizer Five (Packet law x.original) := by
  ext b
  exact reached_profile_iff a s Ω n I law b h x reached

variable [Nonempty I]

/-- Identify the group with the original phase and order-two phase factors. -/
def profile_residual_group (law : LocalLaw.LocalLawParameters) (h : Hist) (x : Src)
    (reached : Run h.program h.original = some x) :
    unitary ℂ × involutivePhases ≃* profileGroup a s Ω n I law h x reached := by
  rw [profile_group_eq]
  exact field_packet_residual_group a s Ω n I law (preField a s Ω n I x)

theorem licensed_profile_group (law : LocalLaw.LocalLawParameters) (h : Hist) (m : Option MetricField)
    (licensed : Licence (Task law) h m) :
    ∃ (x : Src) (hit : Run h.program h.original = some x),
      m = some (currentMetric a s Ω n I (neutralToRaw a s Ω n I x.original)) ∧
      profileGroup a s Ω n I law h x hit = MulAction.stabilizer Five (Packet law x.original) ∧
      Nonempty (unitary ℂ × involutivePhases ≃* profileGroup a s Ω n I law h x hit) := by
  obtain ⟨x, hit, metric⟩ := licensed_current_law_metric_has_actual_endpoint a s Ω n I law h m licensed
  exact ⟨x, hit, metric, profile_group_eq a s Ω n I law h x hit, ⟨profile_residual_group a s Ω n I law h x hit⟩⟩

/-- A residual action is invisible at all fixed native questions even though it
    changes the original stored history. Its original metric licence persists. -/
theorem licensed_nonidentity_change (law : LocalLaw.LocalLawParameters) (h : Hist) (m : Option MetricField)
    (licensed : Licence (Task law) h m) :
    ∃ b : Five, b ≠ 1 ∧ Act b h ≠ h ∧ Licence (Task law) (Act b h) m ∧
      Profile law (Act b h) = Profile law h := by
  obtain ⟨x, hit, _, _, ⟨e⟩⟩ := licensed_profile_group a s Ω n I law h m licensed
  let r : unitary ℂ × involutivePhases := (-1,1)
  have nontrivial : r ≠ 1 := by
    intro same
    have impossible := congrArg (fun t : unitary ℂ × involutivePhases => (t.1 : ℂ)) same
    change (-1 : ℂ) = 1 at impossible
    norm_num at impossible
  let b : Five := (e r).val
  have diff : b ≠ 1 := by
    intro identity
    apply nontrivial
    apply e.injective
    rw [e.map_one]
    exact Subtype.ext identity
  refine ⟨b, diff, ?_, (original_metric_license a s Ω n I law b h m).mpr licensed, (e r).property⟩
  intro same
  have chart := ((history_change_iff a s Ω n I b h h).mp same).2
  exact diff (by simpa only [relativeBasis, mul_inv_cancel] using chart)

/-- The original three-label preparation with an independently attained nonzero
    metric has different whole histories and identical registered suffix profiles. -/
theorem occupied_profile_witness (law : LocalLaw.LocalLawParameters) :
    ∃ (h : SSMOriginalCurrentLawSource.History a s ⊤ 1 (Fin 3))
      (target : AdmittedMetricTarget (⊤ : Opens CoordinatePoint)) (b : FiveUnitaryCoefficientGroup (Fin 3)),
      target.val ≠ 0 ∧ Licence (SSMOriginalCurrentLawCanonical.task a s ⊤ 1 (Fin 3) law) h
        (some (originalEHActMetric target.val)) ∧ b ≠ 1 ∧
      AASC.SMOriginalCurrentLicense165.changeHistory a s ⊤ 1 (Fin 3) b h ≠ h ∧
      suffixProfile a s ⊤ 1 (Fin 3) law (AASC.SMOriginalCurrentLicense165.changeHistory a s ⊤ 1 (Fin 3) b h) =
        suffixProfile a s ⊤ 1 (Fin 3) law h := by
  let c := ComparisonCochain.gradient (fun _ : Fin 3 => (0 : PhaseAdditive))
  let μ : {r : ℝ // 0 < r} := ⟨1,zero_lt_one⟩
  obtain ⟨_,target,_,_,nonzero⟩ := AASC.SMOriginalLiveOrder160.positive_live_metric_target
  let h := AASC.SMOriginalCochainLift174.cochainHistory a s ⊤ 1 (Fin 3) 0 (by trivial)
    (occupiedConnectionAt 0) AASC.SMOriginalMarkedHiggs166.quadraticHiggs target c μ 1
  have lic := (AASC.SMOriginalCochainLift174.cochain_registration a s ⊤ 1 (Fin 3) 0 (by trivial)
    (occupiedConnectionAt 0) AASC.SMOriginalMarkedHiggs166.quadraticHiggs target law c μ 1).2.2.2.1
  obtain ⟨b, different, changes, _, profile⟩ :=
    licensed_nonidentity_change a s ⊤ 1 (Fin 3) law h (some (originalEHActMetric target.val)) lic
  exact ⟨h,target,b,nonzero,lic,different,changes,profile⟩

open AASCKleinGordon.StructuralSM.CommonBosonicJet AASCKleinGordon.StructuralSM.CommonBosonicDensity
open AASCKleinGordon.StructuralSM.CustodialFamilyReception AASC.SMOriginalCommonPolynomial168
open AASC.SMOriginalFixedCommon168

/-- At any licensed input the quark-left sign changes a displayed registered
    answer, while pulling that answer back to the original variables recovers it. -/
theorem licensed_sign_control (law : LocalLaw.LocalLawParameters) (h : Hist) (m : Option MetricField)
    (licensed : Licence (Task law) h m) :
    let b := quarkLeftSign I
    Licence (Task law) (Act b h) m ∧
      Ans law (Act b h) (.original .commonPolynomial) ≠ Ans law h (.original .commonPolynomial) ∧
      (Ans law (Act b h) (.original .commonPolynomial)).map
        (fun P : CommonJetLaw I => familyCommonEquiv I (originalFamilyBasisOfFive b) P) =
          Ans law h (.original .commonPolynomial) := by
  intro b
  obtain ⟨x, hit, _⟩ := licensed_current_law_metric_has_actual_endpoint a s Ω n I law h m licensed
  have moved : Run (Act b h).program (Act b h).original = some (X b x) :=
    (whole_run a s Ω n I b h.program h.original).trans (by rw [hit,Option.map_some])
  have control := sign_separates_display a s Ω n I law x
  refine ⟨(original_metric_license a s Ω n I law b h m).mpr licensed, ?_, ?_⟩
  · intro displayed
    apply control.1
    apply Option.some.inj
    simpa only [SSMOriginalCurrentLawQuestions.actual_question_response_is_partial_endpoint, moved, hit,
      Option.map_some] using displayed
  · simpa only [SSMOriginalCurrentLawQuestions.actual_question_response_is_partial_endpoint, moved, hit,
      Option.map_some] using congrArg some control.2

end AASC.SMOriginalProfileStabilizer175

#check AASC.SMOriginalPacketStep175.step_family_data
#print axioms AASC.SMOriginalPacketStep175.step_family_data
#check AASC.SMOriginalPacketStep175.step_packet
#print axioms AASC.SMOriginalPacketStep175.step_packet
#check AASC.SMOriginalPacketStep175.reached_packet
#print axioms AASC.SMOriginalPacketStep175.reached_packet
#check AASC.SMOriginalPacketStep175.execute_basis
#print axioms AASC.SMOriginalPacketStep175.execute_basis
#check AASC.SMOriginalPacketStep175.reached_fixed_iff
#print axioms AASC.SMOriginalPacketStep175.reached_fixed_iff
#check AASC.SMOriginalPacketStep175.future_packet_equal_iff
#print axioms AASC.SMOriginalPacketStep175.future_packet_equal_iff
#check AASC.SMOriginalFixedRead175.registered_pair_fixed
#print axioms AASC.SMOriginalFixedRead175.registered_pair_fixed
#check AASC.SMOriginalFixedRead175.fermion_read_fixed
#print axioms AASC.SMOriginalFixedRead175.fermion_read_fixed
#check AASC.SMOriginalFixedRead175.common_read_fixed
#print axioms AASC.SMOriginalFixedRead175.common_read_fixed
#check AASC.SMOriginalFixedRead175.primitive_read_fixed
#print axioms AASC.SMOriginalFixedRead175.primitive_read_fixed
#check AASC.SMOriginalFixedRead175.complete_read_fixed
#print axioms AASC.SMOriginalFixedRead175.complete_read_fixed
#check AASC.SMOriginalProfileStabilizer175.fixed_history_output
#print axioms AASC.SMOriginalProfileStabilizer175.fixed_history_output
#check AASC.SMOriginalProfileStabilizer175.fixed_suffix_profile
#print axioms AASC.SMOriginalProfileStabilizer175.fixed_suffix_profile
#check AASC.SMOriginalProfileStabilizer175.two_returned_answers_iff
#print axioms AASC.SMOriginalProfileStabilizer175.two_returned_answers_iff
#check AASC.SMOriginalProfileStabilizer175.separating_registered_answer
#print axioms AASC.SMOriginalProfileStabilizer175.separating_registered_answer
#check AASC.SMOriginalProfileStabilizer175.reached_profile_iff
#print axioms AASC.SMOriginalProfileStabilizer175.reached_profile_iff
#check AASC.SMOriginalProfileStabilizer175.profileGroup
#print axioms AASC.SMOriginalProfileStabilizer175.profileGroup
#check AASC.SMOriginalProfileStabilizer175.profile_group_eq
#print axioms AASC.SMOriginalProfileStabilizer175.profile_group_eq
#check AASC.SMOriginalProfileStabilizer175.profile_residual_group
#print axioms AASC.SMOriginalProfileStabilizer175.profile_residual_group
#check AASC.SMOriginalProfileStabilizer175.licensed_profile_group
#print axioms AASC.SMOriginalProfileStabilizer175.licensed_profile_group
#check AASC.SMOriginalProfileStabilizer175.licensed_nonidentity_change
#print axioms AASC.SMOriginalProfileStabilizer175.licensed_nonidentity_change
#check AASC.SMOriginalProfileStabilizer175.occupied_profile_witness
#print axioms AASC.SMOriginalProfileStabilizer175.occupied_profile_witness
#check AASC.SMOriginalProfileStabilizer175.licensed_sign_control
#print axioms AASC.SMOriginalProfileStabilizer175.licensed_sign_control
