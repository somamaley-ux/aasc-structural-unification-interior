import SSMOriginalGaugeReaders207

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalMassFlow208
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASC.SMOriginalNetworkCoverage AASC.SMOriginalNeutralContextTransport

variable (a : Parameters) (s : ℝ) (U : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

private theorem diagnostic_of_error {V : Type} (r : Except FamilyFailure V)
    (bad : ¬ ∃ value, r = .ok value) (e : FamilyFailure) (result : r = .error e) :
    resultError r bad = e := by
  cases result
  rfl

def propagationProgram (law : LocalLaw.LocalLawParameters) (x : NeutralSource a s U n I)
    (L E : ℝ) :
    Program (sourceInventory x.phases (fixedFamilyParameters a s U n I law x)) .mass [] :=
  .call (.massFlow L E)
    (Fin.cases (.fixed (sourceNeutralMass a s U n I x)) (fun i => Fin.elim0 i))
    (.done (.reference .here))

theorem original_propagation_program_contract (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s U n I) (L E : ℝ) :
    evaluateProgram (sourceInventory x.phases (fixedFamilyParameters a s U n I law x))
      (propagationProgram a s U n I law x L E) () =
      if 0 < E then .inr (sourceNeutralFlow a s U n I x L E)
      else .inl (0, ⟨.massFlow L E, .parameterDomain⟩) := by
  classical
  let J := sourceInventory x.phases (fixedFamilyParameters a s U n I law x)
  let args : SourceArgs x.phases (fixedFamilyParameters a s U n I law x) (.massFlow L E) :=
    Fin.cases (sourceNeutralMass a s U n I x) (fun i => Fin.elim0 i)
  change (if h : J.Domain (.massFlow L E) args then
      (Sum.inr (J.output (.massFlow L E) args h) : ProgramResult J .mass)
    else .inl (0, ⟨.massFlow L E, J.diagnostic (.massFlow L E) args h⟩)) = _
  by_cases positive : 0 < E
  · have call : sourceResult x.phases (fixedFamilyParameters a s U n I law x)
        (.massFlow L E) args = .ok (sourceNeutralFlow a s U n I x L E) := by
      simp only [sourceResult, if_pos positive]
      rfl
    have domain : J.Domain (.massFlow L E) args := ⟨_, call⟩
    have output : J.output (.massFlow L E) args domain = sourceNeutralFlow a s U n I x L E :=
      Except.ok.inj ((resultValue_readback _ domain).symm.trans call)
    rw [dif_pos domain, output, if_pos positive]
  · have call : sourceResult x.phases (fixedFamilyParameters a s U n I law x)
        (.massFlow L E) args = .error .parameterDomain := by
      simp only [sourceResult, if_neg positive]
    have bad : ¬ J.Domain (.massFlow L E) args := by
      rintro ⟨value, ok⟩
      rw [call] at ok
      cases ok
    have diagnostic : J.diagnostic (.massFlow L E) args bad = .parameterDomain :=
      diagnostic_of_error _ bad _ call
    rw [dif_neg bad, diagnostic, if_neg positive]

theorem registered_propagation_reads_original_program (law : LocalLaw.LocalLawParameters)
    (h : SSMOriginalCurrentLawSource.History a s U n I) (L E : ℝ) :
    SSMOriginalCurrentLawCanonical.actualAnswers a s U n I law h
      (.original (.old (.original (.propagation L E)))) =
      (SSMOriginalCurrentLawSource.run a s U n I h.program h.original).map (fun endpoint =>
        let x := endpoint.original
        match evaluateProgram (sourceInventory x.phases (fixedFamilyParameters a s U n I law x))
            (propagationProgram a s U n I law x L E) () with
        | .inr value => some value
        | .inl _ => none) := by
  change (SSMOriginalCurrentLawSource.run a s U n I h.program h.original).map
    (fun endpoint => neutralObserve a s U n I law endpoint.original (.propagation L E)) = _
  cases SSMOriginalCurrentLawSource.run a s U n I h.program h.original with
  | none => rfl
  | some endpoint =>
    simp only [Option.map_some, original_propagation_program_contract]
    by_cases positive : 0 < E
    · simp only [neutralObserve, if_pos positive]
    · simp only [neutralObserve, if_neg positive]

end AASC.SMOriginalMassFlow208

#check AASC.SMOriginalMassFlow208.propagationProgram
#print axioms AASC.SMOriginalMassFlow208.propagationProgram
#check AASC.SMOriginalMassFlow208.original_propagation_program_contract
#print axioms AASC.SMOriginalMassFlow208.original_propagation_program_contract
#check AASC.SMOriginalMassFlow208.registered_propagation_reads_original_program
#print axioms AASC.SMOriginalMassFlow208.registered_propagation_reads_original_program
