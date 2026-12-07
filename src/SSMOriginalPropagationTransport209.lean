import SSMOriginalMassFlow208

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalPropagationTransport209
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.RetainedSource
open AASC.SMOriginalNetworkCoverage AASC.SMOriginalNeutralContextTransport
open AASC.SMOriginalMassFlow208 AASC.SMOriginalCurrentLicense165
open SSMOriginalCurrentLawSource SSMOriginalReceivingNeutralBasisHistories

variable (a : Parameters) (s : ℝ) (U : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

abbrev PropagationResult :=
  (ℕ × (Σ _ : SourceName I, FamilyFailure)) ⊕ Matrix I I ℂ

def propagationOutcome (law : LocalLaw.LocalLawParameters)
    (h : History a s U n I) (L E : ℝ) : Option (PropagationResult I) :=
  (run a s U n I h.program h.original).map (fun endpoint =>
    let x := endpoint.original
    evaluateProgram (sourceInventory x.phases (fixedFamilyParameters a s U n I law x))
      (out := SourceSort.mass)
      (propagationProgram a s U n I law x L E) ())

theorem original_propagation_full_transport
    (law : LocalLaw.LocalLawParameters) (g : FiveUnitaryCoefficientGroup I)
    (h : History a s U n I) (L E : ℝ) :
    propagationOutcome a s U n I law (changeHistory a s U n I g h) L E =
      (propagationOutcome a s U n I law h L E).map
        (Sum.map id (reexpressFamilyArrow (actualFiveFamilyHom g) .leptonLeft .leptonLeft)) ∧
    firstFailure a s U n I (changeHistory a s U n I g h).program
        (changeHistory a s U n I g h).original =
      firstFailure a s U n I h.program h.original := by
  constructor
  · unfold propagationOutcome
    change (run a s U n I h.program (changeSource a s U n I g h.original)).map _ = _
    rw [whole_run]
    cases run a s U n I h.program h.original with
    | none => rfl
    | some endpoint =>
      simp only [Option.map_some]
      change some (evaluateProgram (sourceInventory _ _) (out := SourceSort.mass)
        (propagationProgram a s U n I law (changeNeutralBasis a s U n I g endpoint.original) L E) ()) =
        some (Sum.map id (reexpressFamilyArrow (actualFiveFamilyHom g) .leptonLeft .leptonLeft)
          (evaluateProgram (sourceInventory _ _) (out := SourceSort.mass)
            (propagationProgram a s U n I law endpoint.original L E) ()))
      simp only [original_propagation_program_contract]
      by_cases positive : 0 < E
      · simp only [if_pos positive, Sum.map_inr]
        exact congrArg (fun M => some (.inr M : PropagationResult I))
          (actual_changed_source_propagation_square a s U n I law g endpoint.original L E positive)
      · simp only [if_neg positive, Sum.map_inl, id_eq]
  · change firstFailure a s U n I h.program (changeSource a s U n I g h.original) = _
    rw [actual_exact_original_first_failure,
      actual_exact_original_first_failure a s U n I h.program h.original]
    exact actual_changed_neutral_first_failure a s U n I g h.program h.original.original

theorem original_propagation_registered_projection
    (law : LocalLaw.LocalLawParameters) (h : History a s U n I) (L E : ℝ) :
    SSMOriginalCurrentLawCanonical.actualAnswers a s U n I law h
      (.original (.old (.original (.propagation L E)))) =
    (propagationOutcome a s U n I law h L E).map (fun outcome =>
      match outcome with
      | .inl _ => none
      | .inr value => some value) := by
  rw [registered_propagation_reads_original_program]
  unfold propagationOutcome
  rw [Option.map_map]
  cases run a s U n I h.program h.original with
  | none => rfl
  | some endpoint =>
    simp only [Option.map_some, Function.comp_apply]
    cases evaluateProgram
      (sourceInventory endpoint.original.phases
        (fixedFamilyParameters a s U n I law endpoint.original))
      (out := SourceSort.mass)
      (propagationProgram a s U n I law endpoint.original L E) () <;> rfl

end AASC.SMOriginalPropagationTransport209

#check AASC.SMOriginalPropagationTransport209.propagationOutcome
#print axioms AASC.SMOriginalPropagationTransport209.propagationOutcome
#check AASC.SMOriginalPropagationTransport209.original_propagation_full_transport
#print axioms AASC.SMOriginalPropagationTransport209.original_propagation_full_transport
#check AASC.SMOriginalPropagationTransport209.original_propagation_registered_projection
#print axioms AASC.SMOriginalPropagationTransport209.original_propagation_registered_projection
