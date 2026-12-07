import SSMOriginalMixedGauge206

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace AASC.SMOriginalGaugeReaders207
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace AASCMetricConstruction
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.BosonicJet
open AASCKleinGordon.StructuralSM.PhysicalConnection AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.CommonBosonicDensity AASCKleinGordon.StructuralSM.GradedGauge
open AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalCurrentLawSource SSMOriginalCurrentLawQuestions SSMOriginalReceivingNeutralHistories
open AASC.SMOriginalMixedContext205 AASC.SMOriginalMixedGauge206

variable {U : Opens CoordinatePoint} {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable (a : Parameters) (s : ℝ)

def mixedSquare (law : LocalLaw.LocalLawParameters) (g : GlobalPhysicalGaugeFunction)
    (h : History a s U n I) (extra : Word U n) (q changed : Question U n I)
    (pullback : Value a s U n I changed → Value a s U n I q) : Prop :=
  let w := h.program ++ extra
  let left := completeObserve a s U n I law h.original (afterWord w (.original q))
  let right := completeObserve a s U n I law (changeBosonicSource a s U n I g h.original)
    (afterWord w (.original changed))
  (contextEndpoint a s (.original changed) w right).map pullback =
    contextEndpoint a s (.original q) w left ∧
  contextFirstFailure a s (.original changed) w right =
    contextFirstFailure a s (.original q) w left

private theorem liftGauge (law : LocalLaw.LocalLawParameters) (g : GlobalPhysicalGaugeFunction)
    (h : History a s U n I) (extra : Word U n) (q changed : Question U n I)
    (pullback : Value a s U n I changed → Value a s U n I q)
    (localLaw : ∀ y : NeutralSource a s U n I,
      let x := replaceOriginal a s U n I h.original y
      pullback (observe a s U n I law (changeBosonicSource a s U n I g x) changed) =
        observe a s U n I law x q) :
    mixedSquare a s law g h extra q changed pullback := by
  unfold mixedSquare
  dsimp only
  have l := original_mixed_context_eval_and_failure a s law (h.program ++ extra) h.original
    (.original q)
  have r := original_mixed_context_eval_and_failure a s law (h.program ++ extra)
    (changeBosonicSource a s U n I g h.original) (.original changed)
  constructor
  · rw [l.1, r.1, original_mixed_gauge_endpoint, actual_run_is_original_run]
    cases neutralRun a s U n I (h.program ++ extra) h.original.original with
    | none => rfl
    | some y => exact congrArg some (localLaw y)
  · rw [l.2, r.2, actual_exact_original_first_failure,
      actual_exact_original_first_failure a s U n I (h.program ++ extra) h.original]
    rfl

theorem mixed_original_fixed_readers (law : LocalLaw.LocalLawParameters)
    (g : GlobalPhysicalGaugeFunction) (h : History a s U n I) (extra : Word U n)
    (old : SRContextQuery (NeutralQuestion U n I) (SourceOperation U n)) :
    mixedSquare a s law g h extra (.old old) (.old old) id ∧
    mixedSquare a s law g h extra .chargedPolynomial .chargedPolynomial id ∧
    mixedSquare a s law g h extra .higgsDensity .higgsDensity id ∧
    mixedSquare a s law g h extra .yangMillsComponents .yangMillsComponents id ∧
    mixedSquare a s law g h extra .bosonicDensity .bosonicDensity id := by
  refine ⟨liftGauge a s law g h extra _ _ id (fun _ => rfl),
    liftGauge a s law g h extra _ _ id (fun _ => rfl), ?_, ?_, ?_⟩
  · exact liftGauge a s law g h extra _ _ id (fun y =>
      actual_same_eh_higgs_density_invariant a s U n I law g (replaceOriginal a s U n I h.original y))
  · exact liftGauge a s law g h extra _ _ id (fun y =>
      actual_same_eh_yang_mills_densities_invariant a s U n I law g (replaceOriginal a s U n I h.original y))
  · exact liftGauge a s law g h extra _ _ id (fun y =>
      actual_same_eh_complete_bosonic_density_invariant a s U n I law g
        (replaceOriginal a s U n I h.original y))

theorem mixed_fermion_polynomial_covariance (law : LocalLaw.LocalLawParameters)
    (g : GlobalPhysicalGaugeFunction) (h : History a s U n I) (extra : Word U n) :
    mixedSquare a s law g h extra .fermionPolynomial .fermionPolynomial
      (actualFermionRowFirstLawEquiv I (g.value h.original.point)⁻¹
        (fermionFormedCorrection I h.original.point g)) :=
  liftGauge a s law g h extra _ _ _ (fun y =>
    actual_same_eh_formed_fermion_polynomial_covariance a s U n I g
      (replaceOriginal a s U n I h.original y))

theorem mixed_fermion_current_covariance (law : LocalLaw.LocalLawParameters)
    (g : GlobalPhysicalGaugeFunction) (h : History a s U n I) (extra : Word U n)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) :
    let p := h.original.point
    mixedSquare a s law g h extra (.fermionCurrent T)
      (.fermionCurrent (fermionActualGaugeMatrix I (g.value p) * T *
        fermionActualGaugeMatrix I (g.value p)⁻¹))
      (actualFermionRowFirstLawEquiv I (g.value p)⁻¹ (fermionFormedCorrection I p g)) := by
  intro p
  apply liftGauge
  intro y
  simpa only [inv_inv] using actual_fermion_first_eh_current_density_covariance I
    (g.value p)⁻¹ (fermionFormedCorrection I p g) y.old.data.metric.val
    y.old.data.metric.property p T

theorem mixed_higgs_current_covariance (law : LocalLaw.LocalLawParameters)
    (g : GlobalPhysicalGaugeFunction) (h : History a s U n I) (extra : Word U n)
    (C : HiggsConnectionJet) :
    let p := h.original.point
    mixedSquare a s law g h extra (.higgsCurrent C)
      (.higgsCurrent (fun mu => higgsMatrix (g.value p) * C mu * higgsMatrixInverse (g.value p))) id := by
  intro p
  apply liftGauge
  intro y
  let x := replaceOriginal a s U n I h.original y
  change fullHiggsCurrent (sameEHMetric a s U n I x)
    (formedRawHiggsConnection p (transformedFormedConnection p x.connection g))
    (fun mu => higgsMatrix (g.value p) * C mu * higgsMatrixInverse (g.value p))
    ((higgsMatrix (g.value p)).mulVec (x.higgs.value p))
    (formedHiggsFirstJet p (transformedFormedHiggs p x.higgs g)) = _
  rw [actual_transformed_formed_higgs_first_jet,
    funext (fun mu => actual_formed_raw_higgs_connection_image p x.connection g mu)]
  exact actual_full_higgs_current_invariant _ _ _ _ _ _ _

end AASC.SMOriginalGaugeReaders207

#check AASC.SMOriginalGaugeReaders207.mixedSquare
#print axioms AASC.SMOriginalGaugeReaders207.mixedSquare
#check AASC.SMOriginalGaugeReaders207.mixed_original_fixed_readers
#print axioms AASC.SMOriginalGaugeReaders207.mixed_original_fixed_readers
#check AASC.SMOriginalGaugeReaders207.mixed_fermion_polynomial_covariance
#print axioms AASC.SMOriginalGaugeReaders207.mixed_fermion_polynomial_covariance
#check AASC.SMOriginalGaugeReaders207.mixed_fermion_current_covariance
#print axioms AASC.SMOriginalGaugeReaders207.mixed_fermion_current_covariance
#check AASC.SMOriginalGaugeReaders207.mixed_higgs_current_covariance
#print axioms AASC.SMOriginalGaugeReaders207.mixed_higgs_current_covariance
