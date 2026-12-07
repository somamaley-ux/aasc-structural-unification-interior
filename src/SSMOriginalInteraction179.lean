import SSMOriginalChiralChart178

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace AASC.SMOriginalInteraction179

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM
open LocalLaw ActualGauge RetainedSource RetainedSource.GaugeFactorCommutant GenerationPacket
open SourceQualified.Stabilizer SourceQualified.FamilyReflection
open CustodialFamilyReception CommonBosonicJet
open AASCMetricConstruction AASCMetricityOriginalAssembly SSMOriginalCurrentLawCanonical
open AASC.SMOriginalChiralChart178 AASC.SMOriginalHistoryFibre172
open AASC.SMOriginalCurrentLicense165 AASC.SMOriginalCommonHistory168

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Carrier" => ChiralFamilyCarrier I
local notation "Blocks" => ChiralSpecies → Matrix.unitaryGroup I ℂ
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Act" => changeHistory a s Ω n I
local notation "X" => changeSource a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Append" => SSMOriginalCurrentLawSource.append a s Ω n I
local notation "FirstFail" => SSMOriginalCurrentLawCanonical.historyFirstFailure a s Ω n I
local notation "Packet" => actualNeutralCoefficientPacket a s Ω n I
local notation "Licence" => AASCMetricityOriginalAssembly.constructedLicensing
local notation "Task" => task a s Ω n I
local notation "Edge" => continuationEdge a s Ω n I

/-- One gauge and kinetic operator determines the chart before either endpoint
    is observed. The retained comparison uses that chart on both original runs. -/
theorem recovered_exact_comparison (law : LocalLawParameters) (M : Carrier →ₗ[ℂ] Carrier)
    (gauge : ∀ g : SMGroup, M.comp (chiralFamilyAction I g) = (chiralFamilyAction I g).comp M)
    (kinetic : ∀ x y, chiralKineticForm (M x) (M y) = chiralKineticForm x y) :
    ∃ F : Blocks, M = fiveChiralFamilyMix (fun f => (F f).val) ∧
      (∀ G : Blocks, M = fiveChiralFamilyMix (fun f => (G f).val) → G = F) ∧
      let b := recoveredChart I F
      (∀ v, flatten I (M v) =
        (internalFamilyMatrix I (originalFamilyBasisOfFive b)).mulVec (flatten I v)) ∧
      ∀ (h k : Hist) (x y : Src), Run h.program h.original = some x → Run k.program k.original = some y →
        ((b ∈ SourceQualified.LiftFamily.implementingMaps (Packet law x.original) (Packet law y.original) ∧
          Act b h = k ∧ X b x = y) ↔
          HistoryFieldsAgree a s Ω n I h k ∧ b = relativeBasis a s Ω n I h.original k.original) := by
  obtain ⟨F,formed,_,unique,slots⟩ := recover_from_gauge_and_kinetic I M gauge kinetic
  refine ⟨F,formed,unique,slots,?_⟩
  intro h k x y hit endHit
  let b := recoveredChart I F
  have exactPair := exact_reached_implementer a s Ω n I law b h k x y hit endHit
  constructor
  · rintro ⟨coeff,carried,_⟩
    exact exactPair.mp ⟨coeff,carried⟩
  · intro agreement
    obtain ⟨coeff,carried⟩ := exactPair.mpr agreement
    have target := (implemented_endpoint_answers a s Ω n I law b h k carried x hit).1
    exact ⟨coeff,carried,Option.some.inj (target.symm.trans endHit)⟩

/-- The exact chart determined by the operator carries the admitted history
    to a retained target at the required relative basis. It carries the
    original restricted graphs and first failures for every appended word. -/
theorem recovered_interaction_licences (law : LocalLawParameters) (M : Carrier →ₗ[ℂ] Carrier)
    (gauge : ∀ g : SMGroup, M.comp (chiralFamilyAction I g) = (chiralFamilyAction I g).comp M)
    (kinetic : ∀ x y, chiralKineticForm (M x) (M y) = chiralKineticForm x y)
    (h : Hist) (m : Option MetricField) (licensed : Licence (Task law) h m) :
    ∃ (F : Blocks) (x : Src), M = fiveChiralFamilyMix (fun f => (F f).val) ∧
      Run h.program h.original = some x ∧ m = some (currentMetric a s Ω n I (neutralToRaw a s Ω n I x.original)) ∧
      let b := recoveredChart I F
      ∀ k : Hist, HistoryFieldsAgree a s Ω n I h k → b = relativeBasis a s Ω n I h.original k.original →
        Run k.program k.original = some (X b x) ∧ Licence (Task law) k m ∧
        b ∈ SourceQualified.LiftFamily.implementingMaps (Packet law x.original) (Packet law (X b x).original) ∧
        ∀ w : SSMOriginalCurrentLawSource.Word Ω n,
          let p := Append h w
          let q := Append k w
          Run q.program q.original = (Run p.program p.original).map (X b) ∧
          FirstFail q = FirstFail p ∧
          (∀ metric, Licence (Task law) q metric ↔ Licence (Task law) p metric) ∧
          (∀ flags flags' : Bool, Edge (h,flags) w (p,flags') ↔ Edge (k,flags) w (q,flags')) ∧
          ∀ v : Option (CommonJetLaw I),
            (Task law).originalAnswer q (.inr (.original .commonPolynomial)) v ↔
              (Task law).originalAnswer p (.inr (.original .commonPolynomial))
                (v.map (fun t => familyCommonEquiv I (originalFamilyBasisOfFive b) t)) := by
  obtain ⟨F,formed,_,_,_⟩ := recover_from_gauge_and_kinetic I M gauge kinetic
  obtain ⟨x,hit,metric⟩ := licensed_current_law_metric_has_actual_endpoint a s Ω n I law h m licensed
  refine ⟨F,x,formed,hit,metric,?_⟩
  intro b k fields chart
  have carried := (history_change_iff a s Ω n I b h k).mpr ⟨fields,chart⟩
  have target := (implemented_endpoint_answers a s Ω n I law b h k carried x hit).1
  have coeff := ((exact_reached_implementer a s Ω n I law b h k x (X b x) hit target).mpr ⟨fields,chart⟩).1
  refine ⟨target,?_,coeff,?_⟩
  · rw [← carried]
    exact (original_metric_license a s Ω n I law b h m).mpr licensed
  · rw [← carried]
    intro w
    let p := Append h w
    have append_action : Append (Act b h) w = Act b p := rfl
    rw [append_action]
    exact ⟨whole_run a s Ω n I b p.program p.original,
      AASC.SMOriginalPhasePair172.changed_first_failure a s Ω n I b p,
      original_metric_license a s Ω n I law b p,
      fun f g => (continuation_warrant_iff a s Ω n I b h p f g w).symm,
      original_answer_graph_iff a s Ω n I law b p⟩

end AASC.SMOriginalInteraction179


#check AASC.SMOriginalInteraction179.recovered_exact_comparison
#print axioms AASC.SMOriginalInteraction179.recovered_exact_comparison
#check AASC.SMOriginalInteraction179.recovered_interaction_licences
#print axioms AASC.SMOriginalInteraction179.recovered_interaction_licences
