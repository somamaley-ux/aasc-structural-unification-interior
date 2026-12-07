import SSMRetainedNeutralOperations
import SSMRetainedSourceObservations

/-! The charged/apparatus and fixed-parameter neutral readers are registered
on one source before quotienting. Their operation square is derived from
actual execution, with all old domains unchanged. These are concrete common
source restrictions, not the unproved full original physical admission gate. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR GenerationPacket AASC.KernelReference
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

inductive NeutralQuestion (Ω : Opens CoordinatePoint) (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] where
  | base : SRContextQuery (SourceQuestion n I) (SourceOperation Ω n) → NeutralQuestion Ω n I
  | family : OriginalFamilyUse I → NeutralQuestion Ω n I
  | weinberg | mass | parameters
  | propagation : ℝ → ℝ → NeutralQuestion Ω n I

def NeutralValue : NeutralQuestion Ω n I → Type
  | .base q => SourceContextValue a s Ω n I q
  | .family _ => FamilyResult I
  | .weinberg => Matrix I I ℂ
  | .mass => Matrix I I ℂ
  | .parameters => OriginalFamilyParameters
  | .propagation _ _ => Option (Matrix I I ℂ)

def neutralObserve (law : LocalLaw.LocalLawParameters) (x : NeutralSource a s Ω n I) :
    (q : NeutralQuestion Ω n I) → NeutralValue a s Ω n I q
  | .base q => completeObserve a s Ω n I law (neutralToRaw a s Ω n I x) q
  | .family expression => sourceFamilyUse a s Ω n I law x expression
  | .weinberg => sourceWeinberg a s Ω n I law x
  | .mass => sourceNeutralMass a s Ω n I x
  | .parameters => fixedFamilyParameters a s Ω n I law x
  | .propagation L E => if 0 < E then some (sourceNeutralFlow a s Ω n I x L E) else none

theorem neutral_propagation_reader_domain_exact (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (L E : ℝ) :
    (neutralObserve a s Ω n I law x (.propagation L E)).isSome = true ↔ 0 < E := by
  by_cases energy : 0 < E <;> simp [neutralObserve,energy]

abbrev neutralCompleteObserve (law : LocalLaw.LocalLawParameters) :=
  srCompleteOriginalContextObserve (neutralObserve a s Ω n I law) (neutralExecute a s Ω n I)

abbrev NeutralReceiver (law : LocalLaw.LocalLawParameters) :=
  ContextualQuotient.CanonicalQuotient (neutralCompleteObserve a s Ω n I law)

def neutralPresent (law : LocalLaw.LocalLawParameters) :=
  ContextualQuotient.classify (neutralCompleteObserve a s Ω n I law)

def receiverRaw (law : LocalLaw.LocalLawParameters) :
    NeutralReceiver a s Ω n I law → SourceReceiver a s Ω n I law :=
  ContextualQuotient.descend (neutralCompleteObserve a s Ω n I law)
    (fun x => present a s Ω n I law (neutralToRaw a s Ω n I x)) (by
      intro x y same
      apply (ContextualQuotient.classify_eq_iff _ _ _).mpr
      intro q
      exact same (.original (.base q)))

theorem actual_neutral_raw_receiver_square (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) :
    receiverRaw a s Ω n I law (neutralPresent a s Ω n I law x) =
      present a s Ω n I law (neutralToRaw a s Ω n I x) := rfl

def receiverWeinberg (law : LocalLaw.LocalLawParameters) :
    NeutralReceiver a s Ω n I law → Matrix I I ℂ :=
  ContextualQuotient.readCoordinate (neutralCompleteObserve a s Ω n I law) (.original .weinberg)

def receiverNeutralMass (law : LocalLaw.LocalLawParameters) :
    NeutralReceiver a s Ω n I law → Matrix I I ℂ :=
  ContextualQuotient.readCoordinate (neutralCompleteObserve a s Ω n I law) (.original .mass)

def receiverFamilyParameters (law : LocalLaw.LocalLawParameters) :
    NeutralReceiver a s Ω n I law → OriginalFamilyParameters :=
  ContextualQuotient.readCoordinate (neutralCompleteObserve a s Ω n I law) (.original .parameters)

theorem received_neutral_vacuum_is_same_higgs (law : LocalLaw.LocalLawParameters)
    (r : NeutralReceiver a s Ω n I law) :
    (receiverFamilyParameters a s Ω n I law r).vacuum = law.higgsV := by
  induction r using Quotient.inductionOn with
  | h x => rfl

theorem received_actual_same_higgs_mass_receipt (law : LocalLaw.LocalLawParameters)
    (r : NeutralReceiver a s Ω n I law) :
    (((law.higgsV : ℂ)^2)/2) • receiverWeinberg a s Ω n I law r =
      receiverNeutralMass a s Ω n I law r := by
  induction r using Quotient.inductionOn with
  | h x => exact actual_same_higgs_neutral_mass_receipt a s Ω n I law x

theorem neutral_operation_unique_exact_descent (law : LocalLaw.LocalLawParameters)
    (op : SourceOperation Ω n) :
    ∃! reduced : NeutralReceiver a s Ω n I law → Option (NeutralReceiver a s Ω n I law),
      ∀ x,reduced (neutralPresent a s Ω n I law x) =
        (neutralExecute a s Ω n I op x).map (neutralPresent a s Ω n I law) :=
  sr_registered_partial_operation_has_unique_exact_context_descent
    (neutralObserve a s Ω n I law) (neutralExecute a s Ω n I) op

def neutralReceiverOperation (law : LocalLaw.LocalLawParameters) (op : SourceOperation Ω n) :
    NeutralReceiver a s Ω n I law → Option (NeutralReceiver a s Ω n I law) :=
  Classical.choose (neutral_operation_unique_exact_descent a s Ω n I law op)

theorem neutral_receiver_operation_square (law : LocalLaw.LocalLawParameters)
    (op : SourceOperation Ω n) (x : NeutralSource a s Ω n I) :
    neutralReceiverOperation a s Ω n I law op (neutralPresent a s Ω n I law x) =
      (neutralExecute a s Ω n I op x).map (neutralPresent a s Ω n I law) :=
  (Classical.choose_spec (neutral_operation_unique_exact_descent a s Ω n I law op)).1 x

theorem neutral_raw_operation_receiver_square (law : LocalLaw.LocalLawParameters)
    (op : SourceOperation Ω n) (r : NeutralReceiver a s Ω n I law) :
    (neutralReceiverOperation a s Ω n I law op r).map (receiverRaw a s Ω n I law) =
      receiverOperation a s Ω n I law op (receiverRaw a s Ω n I law r) := by
  induction r using Quotient.inductionOn with
  | h x =>
      change (neutralReceiverOperation a s Ω n I law op (neutralPresent a s Ω n I law x)).map
        (receiverRaw a s Ω n I law) =
        receiverOperation a s Ω n I law op (receiverRaw a s Ω n I law (neutralPresent a s Ω n I law x))
      rw [neutral_receiver_operation_square,actual_neutral_raw_receiver_square,receiver_operation_square]
      have square := congrArg (Option.map (present a s Ω n I law))
        (neutral_operation_exact_raw_square a s Ω n I op x)
      simpa only [Option.map_map,Function.comp_def,actual_neutral_raw_receiver_square] using square

theorem neutral_old_operation_receiver_domain_exact (law : LocalLaw.LocalLawParameters)
    (op : NetworkOperation n) (x : NeutralSource a s Ω n I) :
    (neutralReceiverOperation a s Ω n I law (.old op) (neutralPresent a s Ω n I law x)).isSome = true ↔
      (networkOperation a s Ω n op x.old).isSome = true := by
  rw [neutral_receiver_operation_square]
  simpa only [Option.isSome_map] using neutral_old_operation_domain_exact a s Ω n I op x

end AASCKleinGordon.StructuralSM.RetainedSource
