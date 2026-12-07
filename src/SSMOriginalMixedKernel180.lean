import SSMOriginalInteraction179

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace AASC.SMOriginalMixedKernel180
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace AASCMetricConstruction
open AASCKleinGordon.StructuralSM LocalLaw RetainedSource
open AASCMetricityOriginalAssembly SSMOriginalCurrentLawCanonical
open AASC.SMOriginalCurrentLicense165 AASC.SMOriginalPhasePair172

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "H" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "W" => SSMOriginalCurrentLawSource.Word Ω n
local notation "Q" => SSMOriginalCurrentLawQuestions.CompleteQuestion Ω n I
local notation "OldQ" => SSMOriginalReceivingNeutralMetricTask.WholeQuestion Ω n I
local notation "Ap" => SSMOriginalCurrentLawSource.append a s Ω n I
local notation "Forget" => SSMOriginalCurrentLawSource.forgetHistory a s Ω n I
local notation "Gate" => SSMOriginalCurrentLawSource.historyGate a s Ω n I
local notation "Failure" => SSMOriginalCurrentLawCanonical.historyFirstFailure a s Ω n I
local notation "Metric" => SSMOriginalCurrentLawCanonical.actualMetric a s Ω n I
local notation "Answer" => SSMOriginalCurrentLawCanonical.actualAnswers a s Ω n I
local notation "Task" => task a s Ω n I
local notation "Edge" => continuationEdge a s Ω n I
local notation "OldAnswer" => SSMOriginalReceivingNeutralMetricTask.actualAnswers a s Ω n I
local notation "OldMetric" => SSMOriginalReceivingNeutralMetricTask.actualMetric a s Ω n I

/-- The complete original dependent answers and the two diagnostics at one history. -/
def SameTests (law : LocalLawParameters) (h k : H) : Prop :=
  Metric h = Metric k ∧ (∀ q : Q, Answer law h q = Answer law k q) ∧
  (Gate h ↔ Gate k) ∧ Failure h = Failure k

/-- Observational equivalence under every actual native continuation context. -/
def MixedRel (law : LocalLawParameters) (h k : H) : Prop :=
  ∀ w : W, SameTests a s Ω n I law (Ap h w) (Ap k w)

def mixedSetoid (law : LocalLawParameters) : Setoid H where
  r := MixedRel a s Ω n I law
  iseqv := ⟨fun _ _ => ⟨rfl,fun _ => rfl,Iff.rfl,rfl⟩,
    fun h w => ⟨(h w).1.symm,fun q => ((h w).2.1 q).symm,(h w).2.2.1.symm,(h w).2.2.2.symm⟩,
    fun h k w => ⟨(h w).1.trans (k w).1,fun q => ((h w).2.1 q).trans ((k w).2.1 q),
      (h w).2.2.1.trans (k w).2.2.1,(h w).2.2.2.trans (k w).2.2.2⟩⟩

theorem append_preserves_mixed (law : LocalLawParameters) (h k : H)
    (rel : MixedRel a s Ω n I law h k) (w : W) :
    MixedRel a s Ω n I law (Ap h w) (Ap k w) := by
  intro v
  simpa only [SSMOriginalCurrentLawSource.append,List.append_assoc] using rel (w ++ v)

/-- Greatness among relations reflecting the original tests and closed under native append. -/
theorem greatest_mixed (law : LocalLawParameters) (R : H → H → Prop)
    (reflect : ∀ h k, R h k → SameTests a s Ω n I law h k)
    (stable : ∀ h k w, R h k → R (Ap h w) (Ap k w)) :
    ∀ h k, R h k → MixedRel a s Ω n I law h k :=
  fun h k eq w => reflect _ _ (stable h k w eq)

def restrictMixed (law : LocalLawParameters) (w : W) :
    Quotient (mixedSetoid a s Ω n I law) → Quotient (mixedSetoid a s Ω n I law) :=
  Quotient.map (fun h => Ap h w) (fun h k eq => append_preserves_mixed a s Ω n I law h k eq w)

theorem restriction_readback (law : LocalLawParameters) (w : W) (h : H) :
    restrictMixed a s Ω n I law w (Quotient.mk (mixedSetoid a s Ω n I law) h) =
      Quotient.mk (mixedSetoid a s Ω n I law) (Ap h w) := rfl

/-- Read the inherited neutral side through the original forgetful map.
    The other side keeps every additional typed context and both diagnostics. -/
theorem exact_inherited_mixed_intersection (law : LocalLawParameters) (h k : H) :
    MixedRel a s Ω n I law h k ↔
      (∀ w : W, OldMetric (Forget (Ap h w)) = OldMetric (Forget (Ap k w)) ∧
        ∀ q : OldQ, OldAnswer law (Forget (Ap h w)) q = OldAnswer law (Forget (Ap k w)) q) ∧
      ∀ w : W, (Gate (Ap h w) ↔ Gate (Ap k w)) ∧ Failure (Ap h w) = Failure (Ap k w) ∧
        ∀ q : Q, (∀ old : OldQ, q ≠ .original (.old old)) →
          Answer law (Ap h w) q = Answer law (Ap k w) q := by
  classical
  constructor
  · intro rel
    refine ⟨?_,fun w => ⟨(rel w).2.2.1,(rel w).2.2.2,fun q _ => (rel w).2.1 q⟩⟩
    intro w
    refine ⟨?_,?_⟩
    · simpa only [actual_metric_retraction] using (rel w).1
    · intro q
      simpa only [actual_all_old_answers_retracted] using (rel w).2.1 (.original (.old q))
  · rintro ⟨old,mixed⟩ w
    refine ⟨?_,?_,(mixed w).1,(mixed w).2.1⟩
    · rw [actual_metric_retraction,actual_metric_retraction]
      exact (old w).1
    · intro q
      by_cases inherited : ∃ t : OldQ, q = .original (.old t)
      · obtain ⟨t,rfl⟩ := inherited
        rw [actual_all_old_answers_retracted,actual_all_old_answers_retracted]
        exact (old w).2 t
      · exact (mixed w).2.2 q (fun t eq => inherited ⟨t,eq⟩)

theorem original_domains_reflected (law : LocalLawParameters) (h k : H)
    (eq : MixedRel a s Ω n I law h k) (w : W) :
    (∀ m : Option MetricField, constructedLicensing (Task law) (Ap h w) m ↔
      constructedLicensing (Task law) (Ap k w) m) ∧
    (∀ b c : Bool, Edge (h,b) w (Ap h w,c) ↔ Edge (k,b) w (Ap k w,c)) := by
  constructor
  · intro m
    rw [canonical_license_exact_original_metric_projection,
      canonical_license_exact_original_metric_projection, (eq w).1]
    exact and_congr (eq w).2.2.1 Iff.rfl
  · intro b c
    change (_ = _ ∧ _) ↔ (_ = _ ∧ _)
    simp only [true_and,eq_self]
    rw [← SSMOriginalCurrentLawSource.actual_no_failure_iff_endpoint,
      ← SSMOriginalCurrentLawSource.actual_no_failure_iff_endpoint]
    change Failure (Ap h w) = none ↔ Failure (Ap k w) = none
    rw [(eq w).2.2.2]

/-- The fixed packet branch of the recovered-chart comparison induces equality
    in this original observational quotient, preserving admission as well. -/
theorem fixed_chart_descends (law : LocalLawParameters) (g : SourceQualified.Stabilizer.FiveUnitaryCoefficientGroup I)
    (h : H) (x : SSMOriginalCurrentLawSource.Source a s Ω n I)
    (hit : SSMOriginalCurrentLawSource.run a s Ω n I h.program h.original = some x)
    (fixes : g • SourceQualified.FamilyReflection.actualNeutralCoefficientPacket a s Ω n I law x.original =
      SourceQualified.FamilyReflection.actualNeutralCoefficientPacket a s Ω n I law x.original) :
    Quotient.mk (mixedSetoid a s Ω n I law) (changeHistory a s Ω n I g h) =
      Quotient.mk (mixedSetoid a s Ω n I law) h := by
  apply Quotient.sound
  intro w
  have profiles := (AASC.SMOriginalProfileStabilizer175.reached_profile_iff a s Ω n I law g h x hit).mpr fixes
  have out := congrFun (congrArg Prod.fst profiles) w
  exact ⟨congrFun out (.inl ()),fun q => congrFun out (.inr q),
    changed_gate a s Ω n I g (Ap h w),changed_first_failure a s Ω n I g (Ap h w)⟩

theorem recovered_fixed_chart_on_mixed (law : LocalLawParameters)
    (M : RetainedSource.GaugeFactorCommutant.ChiralFamilyCarrier I →ₗ[ℂ]
      RetainedSource.GaugeFactorCommutant.ChiralFamilyCarrier I)
    (gauge : ∀ g : ActualGauge.SMGroup, M.comp (RetainedSource.GaugeFactorCommutant.chiralFamilyAction I g) =
      (RetainedSource.GaugeFactorCommutant.chiralFamilyAction I g).comp M)
    (kinetic : ∀ x y, RetainedSource.GaugeFactorCommutant.chiralKineticForm (M x) (M y) =
      RetainedSource.GaugeFactorCommutant.chiralKineticForm x y)
    (h k : H) (x y : SSMOriginalCurrentLawSource.Source a s Ω n I)
    (hit : SSMOriginalCurrentLawSource.run a s Ω n I h.program h.original = some x)
    (hit' : SSMOriginalCurrentLawSource.run a s Ω n I k.program k.original = some y)
    (fixed : SourceQualified.FamilyReflection.actualNeutralCoefficientPacket a s Ω n I law y.original =
      SourceQualified.FamilyReflection.actualNeutralCoefficientPacket a s Ω n I law x.original) :
    ∃ F : LocalLaw.ChiralSpecies → Matrix.unitaryGroup I ℂ,
      M = RetainedSource.GaugeFactorCommutant.fiveChiralFamilyMix (fun f => (F f).val) ∧
      (AASC.SMOriginalHistoryFibre172.HistoryFieldsAgree a s Ω n I h k →
        AASC.SMOriginalChiralChart178.recoveredChart I F =
          AASC.SMOriginalHistoryFibre172.relativeBasis a s Ω n I h.original k.original →
        Quotient.mk (mixedSetoid a s Ω n I law) k = Quotient.mk (mixedSetoid a s Ω n I law) h) := by
  obtain ⟨F,formed,_,_,exactPair⟩ :=
    AASC.SMOriginalInteraction179.recovered_exact_comparison a s Ω n I law M gauge kinetic
  refine ⟨F,formed,?_⟩
  intro keep chart
  obtain ⟨mem,carried,_⟩ := (exactPair h k x y hit hit').mpr ⟨keep,chart⟩
  have same : AASC.SMOriginalChiralChart178.recoveredChart I F •
      SourceQualified.FamilyReflection.actualNeutralCoefficientPacket a s Ω n I law x.original =
      SourceQualified.FamilyReflection.actualNeutralCoefficientPacket a s Ω n I law y.original := mem
  rw [← carried]
  exact fixed_chart_descends a s Ω n I law _ h x hit (same.trans fixed)

end AASC.SMOriginalMixedKernel180


#check AASC.SMOriginalMixedKernel180.SameTests
#print axioms AASC.SMOriginalMixedKernel180.SameTests
#check AASC.SMOriginalMixedKernel180.MixedRel
#print axioms AASC.SMOriginalMixedKernel180.MixedRel
#check AASC.SMOriginalMixedKernel180.mixedSetoid
#print axioms AASC.SMOriginalMixedKernel180.mixedSetoid
#check AASC.SMOriginalMixedKernel180.append_preserves_mixed
#print axioms AASC.SMOriginalMixedKernel180.append_preserves_mixed
#check AASC.SMOriginalMixedKernel180.greatest_mixed
#print axioms AASC.SMOriginalMixedKernel180.greatest_mixed
#check AASC.SMOriginalMixedKernel180.restrictMixed
#print axioms AASC.SMOriginalMixedKernel180.restrictMixed
#check AASC.SMOriginalMixedKernel180.restriction_readback
#print axioms AASC.SMOriginalMixedKernel180.restriction_readback
#check AASC.SMOriginalMixedKernel180.exact_inherited_mixed_intersection
#print axioms AASC.SMOriginalMixedKernel180.exact_inherited_mixed_intersection
#check AASC.SMOriginalMixedKernel180.original_domains_reflected
#print axioms AASC.SMOriginalMixedKernel180.original_domains_reflected
#check AASC.SMOriginalMixedKernel180.fixed_chart_descends
#print axioms AASC.SMOriginalMixedKernel180.fixed_chart_descends
#check AASC.SMOriginalMixedKernel180.recovered_fixed_chart_on_mixed
#print axioms AASC.SMOriginalMixedKernel180.recovered_fixed_chart_on_mixed
