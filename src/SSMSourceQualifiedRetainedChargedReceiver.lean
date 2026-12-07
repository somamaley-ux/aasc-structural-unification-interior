import SSMSourceQualifiedRetainedChargedAction

/-! Actual five-arrow consumer on the received complete-context quotient.
The proof uses the concrete source operations and charged polynomial's proved
injectivity, including every future context. It does not receive a desired
descent/compatibility/source-licence certificate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource

open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCMetricConstruction AASC.KernelReference
open SourceQualified.Stabilizer
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace
variable {I : Type} [Fintype I] [DecidableEq I]
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)

theorem actual_five_lift_preserves_complete_context_relation
    (law : LocalLaw.LocalLawParameters) (g : FiveUnitaryCoefficientGroup I)
    (x y : RawDiagramSource a s Ω n I)
    (same : ∀ q, completeObserve a s Ω n I law x q = completeObserve a s Ω n I law y q) :
    ∀ q, completeObserve a s Ω n I law (rawFiveAction a s Ω n g x) q =
      completeObserve a s Ω n I law (rawFiveAction a s Ω n g y) q := by
  intro context
  induction context generalizing x y with
  | original question =>
    cases question with
    | old q => exact same (.original (.old q))
    | nativeUse word => exact same (.original (.nativeUse word))
    | nativeTest word => exact same (.original (.nativeTest word))
    | nativeFailure => exact same (.original .nativeFailure)
    | nativeOriginal => exact same (.original .nativeOriginal)
    | nativeLength => exact same (.original .nativeLength)
    | metric => exact same (.original .metric)
    | potential H => rfl
    | charged =>
      have coefficients : x.coefficients = y.coefficients :=
        ChargedSM.actual_charged_tensor_reconstruction I (same (.original .charged))
      change ChargedSM.chargedOperation I (chargedFiveAct g x.coefficients) =
        ChargedSM.chargedOperation I (chargedFiveAct g y.coefficients)
      rw [coefficients]
  | domain op =>
    change (execute a s Ω n I op (rawFiveAction a s Ω n g x)).isSome =
      (execute a s Ω n I op (rawFiveAction a s Ω n g y)).isSome
    rw [actual_five_lift_domain_exact, actual_five_lift_domain_exact]
    exact same (.domain op)
  | after op context ih =>
    change (execute a s Ω n I op (rawFiveAction a s Ω n g x)).map
        (fun r => completeObserve a s Ω n I law r context) =
      (execute a s Ω n I op (rawFiveAction a s Ω n g y)).map
        (fun r => completeObserve a s Ω n I law r context)
    rw [actual_five_lift_operation_square, actual_five_lift_operation_square]
    simp only [Option.map_map, Function.comp_def]
    cases hx : execute a s Ω n I op x with
    | none =>
      cases hy : execute a s Ω n I op y with
      | none => rfl
      | some y' =>
        have domains := same (.domain op)
        simp [completeObserve, srCompleteOriginalContextObserve, hx,hy] at domains
    | some x' =>
      cases hy : execute a s Ω n I op y with
      | none =>
        have domains := same (.domain op)
        simp [completeObserve, srCompleteOriginalContextObserve, hx,hy] at domains
      | some y' =>
        simp only [Option.map_some]
        apply congrArg some
        apply ih
        intro q
        have continued := same (.after op q)
        exact Option.some.inj (by
          simpa only [completeObserve, srCompleteOriginalContextObserve, hx,hy,Option.map_some]
            using continued)

def receiverFiveAction (law : LocalLaw.LocalLawParameters) (g : FiveUnitaryCoefficientGroup I) :
    SourceReceiver a s Ω n I law → SourceReceiver a s Ω n I law :=
  Quotient.map (rawFiveAction a s Ω n g)
    (actual_five_lift_preserves_complete_context_relation a s Ω n law g)

theorem actual_five_receiver_square (law : LocalLaw.LocalLawParameters)
    (g : FiveUnitaryCoefficientGroup I) (x : RawDiagramSource a s Ω n I) :
    receiverFiveAction a s Ω n law g (present a s Ω n I law x) =
      present a s Ω n I law (rawFiveAction a s Ω n g x) := rfl

theorem actual_five_receiver_old_square (law : LocalLaw.LocalLawParameters)
    (g : FiveUnitaryCoefficientGroup I) (r : SourceReceiver a s Ω n I law) :
    oldReceiver a s Ω n I law (receiverFiveAction a s Ω n law g r) =
      oldReceiver a s Ω n I law r := by
  induction r using Quotient.inductionOn with
  | h x => rfl

theorem actual_five_receiver_native_square (law : LocalLaw.LocalLawParameters)
    (g : FiveUnitaryCoefficientGroup I) (r : SourceReceiver a s Ω n I law) :
    nativeReceiver a s Ω n I law (receiverFiveAction a s Ω n law g r) =
      nativeReceiver a s Ω n I law r := by
  induction r using Quotient.inductionOn with
  | h x => rfl

end AASCKleinGordon.StructuralSM.RetainedSource
