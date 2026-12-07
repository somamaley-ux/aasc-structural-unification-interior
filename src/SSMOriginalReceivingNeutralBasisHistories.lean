import SSMOriginalReceivingNeutralHistories
import SSMRetainedNeutralBasisAction

/-! Actual finite-word and boundary/reference reception for the linked-basis
action. Family responses transform by the SAME actual five-unitary action;
mixed first failure, source status, literal old/native records and fixed family
parameters are retained. These are source-port equations for A1 reception,
not a declaration of complete RPI/particle/field-mediation role coverage. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSMOriginalReceivingNeutralBasisHistories
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open GenerationPacket SourceQualified.Stabilizer
open SSMOriginalReceivingNeutralHistories
attribute [local instance] Classical.propDecidable

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

theorem actual_changed_neutral_word_square (g : FiveUnitaryCoefficientGroup I)
    (word : List (SourceOperation Ω n)) (source : NeutralSource a s Ω n I) :
    neutralRun a s Ω n I word (changeNeutralBasis a s Ω n I g source) =
      (neutralRun a s Ω n I word source).map (changeNeutralBasis a s Ω n I g) := by
  induction word generalizing source with
  | nil => rfl
  | cons operation rest ih =>
    simp only [neutralRun, actual_changed_source_operation_square]
    cases step : neutralExecute a s Ω n I operation source with
    | none => rfl
    | some next => simpa only [Option.map_some, Option.bind_some] using ih next

theorem actual_changed_neutral_word_domain (g : FiveUnitaryCoefficientGroup I)
    (word : List (SourceOperation Ω n)) (source : NeutralSource a s Ω n I) :
    (neutralRun a s Ω n I word (changeNeutralBasis a s Ω n I g source)).isSome =
      (neutralRun a s Ω n I word source).isSome := by
  rw [actual_changed_neutral_word_square]
  simp only [Option.isSome_map]

theorem actual_changed_neutral_first_failure (g : FiveUnitaryCoefficientGroup I)
    (word : List (SourceOperation Ω n)) (source : NeutralSource a s Ω n I) :
    neutralFirstFailure a s Ω n I word (changeNeutralBasis a s Ω n I g source) =
      neutralFirstFailure a s Ω n I word source := by
  induction word generalizing source with
  | nil => rfl
  | cons operation rest ih =>
    simp only [neutralFirstFailure, actual_changed_source_operation_square]
    cases step : neutralExecute a s Ω n I operation source with
    | none => rfl
    | some next => simpa only [Option.map_some] using congrArg (Option.map Nat.succ) (ih next)

def changeHistory (g : FiveUnitaryCoefficientGroup I) (history : NeutralHistory a s Ω n I) :
    NeutralHistory a s Ω n I := ⟨changeNeutralBasis a s Ω n I g history.original, history.program⟩

theorem changed_history_identity (history : NeutralHistory a s Ω n I) :
    changeHistory a s Ω n I 1 history = history := by
  cases history
  simp [changeHistory, change_neutral_basis_one]

theorem changed_history_composition (g h : FiveUnitaryCoefficientGroup I)
    (history : NeutralHistory a s Ω n I) :
    changeHistory a s Ω n I (g*h) history =
      changeHistory a s Ω n I g (changeHistory a s Ω n I h history) := by
  simp only [changeHistory, change_neutral_basis_composition]

def historyBasisEquiv (g : FiveUnitaryCoefficientGroup I) :
    NeutralHistory a s Ω n I ≃ NeutralHistory a s Ω n I where
  toFun := changeHistory a s Ω n I g
  invFun := changeHistory a s Ω n I g⁻¹
  left_inv := fun history => by
    rw [← changed_history_composition, inv_mul_cancel, changed_history_identity]
  right_inv := fun history => by
    rw [← changed_history_composition, mul_inv_cancel, changed_history_identity]

theorem changed_history_append_square (g : FiveUnitaryCoefficientGroup I)
    (history : NeutralHistory a s Ω n I) (word : List (SourceOperation Ω n)) :
    changeHistory a s Ω n I g (append a s Ω n I history word) =
      append a s Ω n I (changeHistory a s Ω n I g history) word := rfl

theorem changed_history_gate (g : FiveUnitaryCoefficientGroup I)
    (history : NeutralHistory a s Ω n I) :
    enrichedGate a s Ω n I (changeHistory a s Ω n I g history) ↔
      enrichedGate a s Ω n I history := by
  unfold enrichedGate changeHistory
  rw [actual_changed_source_gate, actual_changed_neutral_first_failure]

theorem changed_history_boundary (g : FiveUnitaryCoefficientGroup I)
    (history : NeutralHistory a s Ω n I) (word : List (SourceOperation Ω n)) :
    enrichedFirstFailure a s Ω n I (append a s Ω n I (changeHistory a s Ω n I g history) word) =
      enrichedFirstFailure a s Ω n I (append a s Ω n I history word) :=
  actual_changed_neutral_first_failure a s Ω n I g _ _

def observedFamilyUse (law : LocalLaw.LocalLawParameters) (history : NeutralHistory a s Ω n I)
    (expression : OriginalFamilyUse I) : Option (FamilyResult I) :=
  (neutralRun a s Ω n I history.program history.original).map
    (fun source => sourceFamilyUse a s Ω n I law source expression)

theorem actual_changed_observed_family_square (law : LocalLaw.LocalLawParameters)
    (g : FiveUnitaryCoefficientGroup I) (history : NeutralHistory a s Ω n I)
    (expression : OriginalFamilyUse I) :
    observedFamilyUse a s Ω n I law (changeHistory a s Ω n I g history) expression =
      (observedFamilyUse a s Ω n I law history expression).map
        (reexpressFamilyResult (actualFiveFamilyHom g)) := by
  unfold observedFamilyUse changeHistory
  rw [actual_changed_neutral_word_square]
  simp only [Option.map_map, Function.comp_def, actual_changed_source_family_use_square]

/-- Actual fixed-boundary reference outputs; truthful diagnostics and current
qualification are separate coordinates. The graph warrant is proved below. -/
structure BoundaryReference where
  failure : Option Nat
  qualification : Bool
  deriving DecidableEq

def boundaryReference (history : NeutralHistory a s Ω n I) (word : List (SourceOperation Ω n)) :
    BoundaryReference :=
  ⟨enrichedFirstFailure a s Ω n I (append a s Ω n I history word),
    decide (enrichedGate a s Ω n I (append a s Ω n I history word))⟩

def ReferenceWarrant (history : NeutralHistory a s Ω n I) (word : List (SourceOperation Ω n))
    (record : BoundaryReference) : Prop :=
  record.failure = enrichedFirstFailure a s Ω n I (append a s Ω n I history word) ∧
  (record.qualification = true ↔ enrichedGate a s Ω n I (append a s Ω n I history word))

theorem actual_fixed_boundary_reference_readback (history : NeutralHistory a s Ω n I)
    (word : List (SourceOperation Ω n)) :
    ReferenceWarrant a s Ω n I history word (boundaryReference a s Ω n I history word) := by
  simp [ReferenceWarrant, boundaryReference]

theorem actual_boundary_reference_unique (history : NeutralHistory a s Ω n I)
    (word : List (SourceOperation Ω n)) (record : BoundaryReference)
    (actual : ReferenceWarrant a s Ω n I history word record) :
    record = boundaryReference a s Ω n I history word := by
  rcases record with ⟨failure, qualification⟩
  obtain ⟨one,two⟩ := actual
  have qual : qualification = decide (enrichedGate a s Ω n I (append a s Ω n I history word)) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using two
  simp only [boundaryReference]
  exact congrArg₂ BoundaryReference.mk one qual

theorem actual_changed_reference_strict_square (g : FiveUnitaryCoefficientGroup I)
    (history : NeutralHistory a s Ω n I) (word : List (SourceOperation Ω n)) :
    boundaryReference a s Ω n I (changeHistory a s Ω n I g history) word =
      boundaryReference a s Ω n I history word := by
  unfold boundaryReference
  rw [changed_history_boundary]
  have same := propext (changed_history_gate a s Ω n I g (append a s Ω n I history word))
  rw [changed_history_append_square] at same
  rw [same]

end SSMOriginalReceivingNeutralBasisHistories
