import SSMOriginalReceivingNeutralBasisHistories

/-! Computed seven-port reception on the declared linked-basis law chart.
The family-response port is an actual covariant response quotient; comparison
retains the actual old receiver and native preparation class. The optional
particle port explicitly makes NO occupied-particle claim. Transport uses the
actual whole history gate, boundary and classification have exact readback,
and status is computed before any presentation arrow is tested.
These equations are A1 receiving components, not complete original RPI field
mediation, occupied-particle classification, site coverage or A2--A6/PSM.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSMOriginalReceivingA1BasisPorts
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.OperationalSR
open GenerationPacket SourceQualified.Stabilizer
open SSMOriginalReceivingNeutralHistories SSMOriginalReceivingNeutralBasisHistories
attribute [local instance] Classical.propDecidable

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

abbrev Response := OriginalFamilyUse I → Option (FamilyResult I)

def responseAction (g : FiveUnitaryCoefficientGroup I) (response : Response I) : Response I :=
  fun expression => (response expression).map (reexpressFamilyResult (actualFiveFamilyHom g))

theorem result_action_identity (value : FamilyResult I) :
    reexpressFamilyResult (actualFiveFamilyHom (1 : FiveUnitaryCoefficientGroup I)) value = value := by
  rw [map_one]
  cases value with
  | error failure => rfl
  | ok value =>
    cases value with
    | scalar value => rfl
    | arrow source target M => simp [reexpressFamilyResult, reexpressFamilyValue, reexpressFamilyArrow]

theorem response_action_identity (response : Response I) : responseAction I 1 response = response := by
  funext expression
  cases actual : response expression with
  | none => simp only [responseAction, actual, Option.map_none]
  | some value =>
    simp only [responseAction, actual, Option.map_some]
    exact congrArg some (result_action_identity I value)

theorem response_action_composition (g h : FiveUnitaryCoefficientGroup I) (response : Response I) :
    responseAction I (g*h) response = responseAction I g (responseAction I h response) := by
  funext expression
  cases actual : response expression with
  | none => simp only [responseAction, actual, Option.map_none]
  | some value =>
    simp only [responseAction, actual, Option.map_some]
    exact congrArg some (reexpress_family_result_composition I g h value)

def responseSetoid : Setoid (Response I) where
  r left right := ∃ g, left = responseAction I g right
  iseqv := ⟨fun response => ⟨1,(response_action_identity I response).symm⟩,
    fun same => by
      obtain ⟨g,same⟩ := same
      refine ⟨g⁻¹,?_⟩
      rw [same, ← response_action_composition, inv_mul_cancel, response_action_identity],
    fun one two => by
      obtain ⟨g,one⟩ := one
      obtain ⟨h,two⟩ := two
      exact ⟨g*h, by rw [one,two,response_action_composition]⟩⟩

def fieldResponses (law : LocalLaw.LocalLawParameters) (history : NeutralHistory a s Ω n I) :
    Quotient (responseSetoid I) :=
  Quotient.mk _ (observedFamilyUse a s Ω n I law history)

theorem actual_field_response_role_square (law : LocalLaw.LocalLawParameters)
    (g : FiveUnitaryCoefficientGroup I) (history : NeutralHistory a s Ω n I) :
    fieldResponses a s Ω n I law (changeHistory a s Ω n I g history) =
      fieldResponses a s Ω n I law history := by
  apply Quotient.sound
  refine ⟨g,?_⟩
  funext expression
  exact actual_changed_observed_family_square a s Ω n I law g history expression

def oldComparison (history : NeutralHistory a s Ω n I) : Option (NetworkReceiver a s Ω n) :=
  (neutralRun a s Ω n I history.program history.original).map
    (fun source => presentNetwork a s Ω n source.old)

def quantumPreparation (history : NeutralHistory a s Ω n I) :
    Option (SSMOriginalSourceRawProfile.ProfileClass a) :=
  (neutralRun a s Ω n I history.program history.original).map
    (fun source => Quotient.mk (SSMOriginalSourceRawProfile.profileSetoid a) source.native)

theorem actual_old_comparison_square (g : FiveUnitaryCoefficientGroup I)
    (history : NeutralHistory a s Ω n I) :
    oldComparison a s Ω n I (changeHistory a s Ω n I g history) = oldComparison a s Ω n I history := by
  unfold oldComparison changeHistory
  rw [actual_changed_neutral_word_square, Option.map_map]
  rfl

theorem actual_quantum_preparation_square (g : FiveUnitaryCoefficientGroup I)
    (history : NeutralHistory a s Ω n I) :
    quantumPreparation a s Ω n I (changeHistory a s Ω n I g history) =
      quantumPreparation a s Ω n I history := by
  unfold quantumPreparation changeHistory
  rw [actual_changed_neutral_word_square, Option.map_map]
  rfl

abbrev Comparison := Option (NetworkReceiver a s Ω n) ×
  Option (SSMOriginalSourceRawProfile.ProfileClass a) × Quotient (responseSetoid I)

def comparison (law : LocalLaw.LocalLawParameters) (history : NeutralHistory a s Ω n I) :
    Comparison a s Ω n I :=
  (oldComparison a s Ω n I history, quantumPreparation a s Ω n I history,
    fieldResponses a s Ω n I law history)

theorem actual_comparison_square (law : LocalLaw.LocalLawParameters)
    (g : FiveUnitaryCoefficientGroup I) (history : NeutralHistory a s Ω n I) :
    comparison a s Ω n I law (changeHistory a s Ω n I g history) = comparison a s Ω n I law history := by
  simp only [comparison, actual_old_comparison_square, actual_quantum_preparation_square,
    actual_field_response_role_square]

def transport (law : LocalLaw.LocalLawParameters) (history : NeutralHistory a s Ω n I)
    (word : List (SourceOperation Ω n)) : Option (Comparison a s Ω n I) :=
  if enrichedGate a s Ω n I (append a s Ω n I history word) then
    some (comparison a s Ω n I law (append a s Ω n I history word)) else none

theorem actual_transport_domain (law : LocalLaw.LocalLawParameters)
    (history : NeutralHistory a s Ω n I) (word : List (SourceOperation Ω n)) :
    (transport a s Ω n I law history word).isSome = true ↔
      enrichedGate a s Ω n I (append a s Ω n I history word) := by
  simp [transport]

theorem actual_transport_square (law : LocalLaw.LocalLawParameters)
    (g : FiveUnitaryCoefficientGroup I) (history : NeutralHistory a s Ω n I)
    (word : List (SourceOperation Ω n)) :
    transport a s Ω n I law (changeHistory a s Ω n I g history) word =
      transport a s Ω n I law history word := by
  unfold transport
  rw [← changed_history_append_square, changed_history_gate, actual_comparison_square]

inductive ParticleApplicability | noOccupiedParticleClaim

structure Ports where
  familyResponses : Quotient (responseSetoid I)
  particleApplicability : ParticleApplicability
  comparison : Comparison a s Ω n I
  transport : List (SourceOperation Ω n) → Option (Comparison a s Ω n I)
  boundary : List (SourceOperation Ω n) → Option Nat
  classification : List (SourceOperation Ω n) → BoundaryReference
  status : Prop

def ports (law : LocalLaw.LocalLawParameters) (history : NeutralHistory a s Ω n I) : Ports a s Ω n I where
  familyResponses := fieldResponses a s Ω n I law history
  particleApplicability := .noOccupiedParticleClaim
  comparison := comparison a s Ω n I law history
  transport := transport a s Ω n I law history
  boundary := fun word => enrichedFirstFailure a s Ω n I (append a s Ω n I history word)
  classification := boundaryReference a s Ω n I history
  status := enrichedGate a s Ω n I history

theorem actual_seven_port_preservation (law : LocalLaw.LocalLawParameters)
    (g : FiveUnitaryCoefficientGroup I) (history : NeutralHistory a s Ω n I) :
    (ports a s Ω n I law (changeHistory a s Ω n I g history)).familyResponses =
      (ports a s Ω n I law history).familyResponses ∧
    (ports a s Ω n I law (changeHistory a s Ω n I g history)).particleApplicability =
      (ports a s Ω n I law history).particleApplicability ∧
    (ports a s Ω n I law (changeHistory a s Ω n I g history)).comparison =
      (ports a s Ω n I law history).comparison ∧
    (ports a s Ω n I law (changeHistory a s Ω n I g history)).transport =
      (ports a s Ω n I law history).transport ∧
    (ports a s Ω n I law (changeHistory a s Ω n I g history)).boundary =
      (ports a s Ω n I law history).boundary ∧
    (ports a s Ω n I law (changeHistory a s Ω n I g history)).classification =
      (ports a s Ω n I law history).classification ∧
    (ports a s Ω n I law (changeHistory a s Ω n I g history)).status =
      (ports a s Ω n I law history).status := by
  exact ⟨actual_field_response_role_square a s Ω n I law g history, rfl,
    actual_comparison_square a s Ω n I law g history,
    funext (actual_transport_square a s Ω n I law g history),
    funext (changed_history_boundary a s Ω n I g history),
    funext (actual_changed_reference_strict_square a s Ω n I g history),
    propext (changed_history_gate a s Ω n I g history)⟩

theorem actual_primitive_composite_use_factorization (law : LocalLaw.LocalLawParameters)
    (source : NeutralSource a s Ω n I) (left right : OriginalFamilyUse I) :
    sourceFamilyUse a s Ω n I law source (.compose left right) =
      match sourceFamilyUse a s Ω n I law source left with
      | .error failure => .error failure
      | .ok one => match sourceFamilyUse a s Ω n I law source right with
        | .error failure => .error failure
        | .ok two => composeFamilyValues one two := rfl

theorem actual_finite_boundary_restriction (history : NeutralHistory a s Ω n I)
    (smaller larger : Finset (List (SourceOperation Ω n)))
    (included : smaller ⊆ larger) (word : {w // w ∈ smaller}) :
    (fun w : {w // w ∈ larger} => boundaryReference a s Ω n I history w.val)
        ⟨word.val, included word.property⟩ = boundaryReference a s Ω n I history word.val := rfl

/-- An admitted presentation is the subtype of the independently computed
original gate. Its actual inhabitants were constructed in NeutralHistories. -/
abbrev AdmittedPresentation := {history : NeutralHistory a s Ω n I // enrichedGate a s Ω n I history}

def admittedBasisEquiv (g : FiveUnitaryCoefficientGroup I) :
    AdmittedPresentation a s Ω n I ≃ AdmittedPresentation a s Ω n I where
  toFun := fun history => ⟨changeHistory a s Ω n I g history.val,
    (changed_history_gate a s Ω n I g history.val).mpr history.property⟩
  invFun := fun history => ⟨changeHistory a s Ω n I g⁻¹ history.val,
    (changed_history_gate a s Ω n I g⁻¹ history.val).mpr history.property⟩
  left_inv := fun history => Subtype.ext ((historyBasisEquiv a s Ω n I g).left_inv history.val)
  right_inv := fun history => Subtype.ext ((historyBasisEquiv a s Ω n I g).right_inv history.val)

end SSMOriginalReceivingA1BasisPorts
