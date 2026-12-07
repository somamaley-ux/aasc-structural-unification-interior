import SSMRetainedRawDiagramSource
import OSRNetworkEvolution

/-! The complete received profile registers actual native and old-context
queries before quotienting. No old reader is factored through a native-only
relation. Charged coefficients are recovered from the actual retained charged
operator by its proved injectivity. All registered partial operations descend
through the full source-context relation on their exact domains. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR AASC.KernelReference
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawProfile SSMOriginalSourceRawAdmission
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

inductive SourceQuestion (n : ℕ) (I : Type) where
  | old : NetworkContext n → SourceQuestion n I
  | nativeUse : List Operation → SourceQuestion n I
  | nativeTest : List Operation → SourceQuestion n I
  | nativeFailure : SourceQuestion n I
  | nativeOriginal : SourceQuestion n I
  | nativeLength : SourceQuestion n I
  | metric : SourceQuestion n I
  | charged : SourceQuestion n I
  | potential : LocalLaw.Higgs.Doublet → SourceQuestion n I

def SourceValue : SourceQuestion n I → Type
  | .old q => NetworkContextValue a s Ω n q
  | .nativeUse _ => Prop
  | .nativeTest _ => Prop
  | .nativeFailure => Option Nat
  | .nativeOriginal => FiniteParticleCore
  | .nativeLength => Nat
  | .metric => MetricField
  | .charged => ChargedSM.LawAlgebra I
  | .potential _ => ℝ

def observe (law : LocalLaw.LocalLawParameters) (x : RawDiagramSource a s Ω n I) :
    (q : SourceQuestion n I) → SourceValue a s Ω n I q
  | .old q => networkCompleteObserve a s Ω n x.old q
  | .nativeUse word => NativeUseGate a (append x.native word)
  | .nativeTest word => Success a (endpoint a x.native) word
  | .nativeFailure => failureReadout a x.native
  | .nativeOriginal => x.native.original
  | .nativeLength => x.native.program.length
  | .metric => currentMetric a s Ω n I x
  | .charged => chargedLaw a s Ω n I x
  | .potential H => higgsPotential law H

abbrev SourceContext := SRContextQuery (SourceQuestion n I) (SourceOperation Ω n)
abbrev SourceContextValue := srContextValue (Op := SourceOperation Ω n) (SourceValue a s Ω n I)
abbrev completeObserve (law : LocalLaw.LocalLawParameters) :=
  srCompleteOriginalContextObserve (observe a s Ω n I law) (execute a s Ω n I)
abbrev SourceReceiver (law : LocalLaw.LocalLawParameters) :=
  ContextualQuotient.CanonicalQuotient (completeObserve a s Ω n I law)
def present (law : LocalLaw.LocalLawParameters) :=
  ContextualQuotient.classify (completeObserve a s Ω n I law)

theorem presentation_surjective (law : LocalLaw.LocalLawParameters) :
    Function.Surjective (present a s Ω n I law) := ContextualQuotient.classify_surjective _

def oldReceiver (law : LocalLaw.LocalLawParameters) :
    SourceReceiver a s Ω n I law → NetworkReceiver a s Ω n :=
  ContextualQuotient.descend (completeObserve a s Ω n I law)
    (fun x => presentNetwork a s Ω n x.old) (by
      intro x y same
      apply (ContextualQuotient.classify_eq_iff _ _ _).mpr
      intro q
      exact same (.original (.old q)))

theorem old_receiver_square (law : LocalLaw.LocalLawParameters)
    (x : RawDiagramSource a s Ω n I) :
    oldReceiver a s Ω n I law (present a s Ω n I law x) =
      presentNetwork a s Ω n x.old := rfl

def nativeReceiver (law : LocalLaw.LocalLawParameters) :
    SourceReceiver a s Ω n I law → ProfileClass a :=
  Quotient.lift (fun x => Quotient.mk (profileSetoid a) x.native) (by
    intro x y same
    apply Quotient.sound
    exact ⟨same (.original .nativeOriginal),same (.original .nativeLength),
      same (.original .nativeFailure),fun word => Iff.of_eq (same (.original (.nativeTest word)))⟩)

theorem native_receiver_square (law : LocalLaw.LocalLawParameters)
    (x : RawDiagramSource a s Ω n I) :
    nativeReceiver a s Ω n I law (present a s Ω n I law x) =
      Quotient.mk (profileSetoid a) x.native := rfl

def receiverCharged (law : LocalLaw.LocalLawParameters) :
    SourceReceiver a s Ω n I law → ChargedSM.LawAlgebra I :=
  ContextualQuotient.readCoordinate (completeObserve a s Ω n I law) (.original .charged)

def receiverCoefficients (law : LocalLaw.LocalLawParameters) :
    SourceReceiver a s Ω n I law → ChargedSM.YukawaParameters I :=
  Quotient.lift (fun x => x.coefficients) (by
    intro x y same
    apply ChargedSM.actual_charged_tensor_reconstruction I
    exact same (.original .charged))

theorem actual_coefficient_reconstruction_square (law : LocalLaw.LocalLawParameters)
    (x : RawDiagramSource a s Ω n I) :
    receiverCoefficients a s Ω n I law (present a s Ω n I law x) = x.coefficients := rfl

theorem receiver_charged_operator_reconstructed (law : LocalLaw.LocalLawParameters)
    (r : SourceReceiver a s Ω n I law) :
    ChargedSM.chargedOperation I (receiverCoefficients a s Ω n I law r) =
      receiverCharged a s Ω n I law r := by
  induction r using Quotient.inductionOn with
  | h x => rfl

theorem every_actual_native_use_is_retained (law : LocalLaw.LocalLawParameters)
    (x : RawDiagramSource a s Ω n I) (word : List Operation) :
    ContextualQuotient.readCoordinate (completeObserve a s Ω n I law)
        (.original (.nativeUse word)) (present a s Ω n I law x) =
      NativeUseGate a (append x.native word) := rfl

theorem every_actual_old_context_is_retained (law : LocalLaw.LocalLawParameters)
    (x : RawDiagramSource a s Ω n I) (q : NetworkContext n) :
    ContextualQuotient.readCoordinate (completeObserve a s Ω n I law)
        (.original (.old q)) (present a s Ω n I law x) =
      networkCompleteObserve a s Ω n x.old q := rfl

theorem operation_unique_exact_descent (law : LocalLaw.LocalLawParameters)
    (op : SourceOperation Ω n) :
    ∃! reduced : SourceReceiver a s Ω n I law → Option (SourceReceiver a s Ω n I law),
      ∀ x, reduced (present a s Ω n I law x) =
        (execute a s Ω n I op x).map (present a s Ω n I law) :=
  sr_registered_partial_operation_has_unique_exact_context_descent
    (observe a s Ω n I law) (execute a s Ω n I) op

def receiverOperation (law : LocalLaw.LocalLawParameters) (op : SourceOperation Ω n) :
    SourceReceiver a s Ω n I law → Option (SourceReceiver a s Ω n I law) :=
  Classical.choose (operation_unique_exact_descent a s Ω n I law op)

theorem receiver_operation_square (law : LocalLaw.LocalLawParameters)
    (op : SourceOperation Ω n) (x : RawDiagramSource a s Ω n I) :
    receiverOperation a s Ω n I law op (present a s Ω n I law x) =
      (execute a s Ω n I op x).map (present a s Ω n I law) :=
  (Classical.choose_spec (operation_unique_exact_descent a s Ω n I law op)).1 x

theorem receiver_operation_domain_exact (law : LocalLaw.LocalLawParameters)
    (op : SourceOperation Ω n) (x : RawDiagramSource a s Ω n I) :
    (receiverOperation a s Ω n I law op (present a s Ω n I law x)).isSome = true ↔
      (execute a s Ω n I op x).isSome = true := by
  rw [receiver_operation_square]
  simp

theorem old_operation_receiver_square (law : LocalLaw.LocalLawParameters)
    (op : NetworkOperation n) (r : SourceReceiver a s Ω n I law) :
    (receiverOperation a s Ω n I law (.old op) r).map (oldReceiver a s Ω n I law) =
      networkReceiverOperation a s Ω n op (oldReceiver a s Ω n I law r) := by
  induction r using Quotient.inductionOn with
  | h x =>
      change (receiverOperation a s Ω n I law (.old op) (present a s Ω n I law x)).map
          (oldReceiver a s Ω n I law) =
        networkReceiverOperation a s Ω n op
          (oldReceiver a s Ω n I law (present a s Ω n I law x))
      rw [receiver_operation_square, old_receiver_square, network_receiver_operation_square]
      simp [execute,Option.map_map,Function.comp_def,old_receiver_square]

end AASCKleinGordon.StructuralSM.RetainedSource
