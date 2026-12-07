import SSMOriginalReachedCurrent225

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalOccurrenceFormation226

open AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.AnonymousNeutral
open AASC.SMA5 AASC.SMOriginalNeutralSourceInputs AASC.SMOriginalNeutralSourceRoot
open AASC.SMOriginalNeutralCanonicalCore AASC.SMOriginalNeutralComparison
open AASC.SMOriginalNeutralReceipt AASC.SMOriginalNeutralMixedHistory
open AASC.SMOriginalNeutralContextTransport AASC.SMOriginalNetworkCoverage
open AASC.SMOriginalNeutralField AASC.SMOriginalLicensedLoop214 AASC.SMOriginalLicensedMixed224

variable {U : Type} {D : U} {y : OriginalYD U D} {owner : y.a1.Presentation y.target}
variable {J : Type} {raw : ComparisonCochain J PhaseAdditive}

/-- The original raw live comparison produces a single formed source at the
specified occurrence. Occupation, loop and mixed execution are outputs on
that same source. The boundary starts at that original occurrence. -/
theorem original_occurrence_has_formed_role_and_operations
    (entry : SourceEntry y owner) (live : ¬ raw.doubled.IsGradient)
    (p : OriginalFamilyParameters) (E : ℝ) (positive : 0 < E) (v : J) :
    ∃ model : MinimalArchitecture raw, ∃ root : Support model,
      let z := sourcePhases model
      let formed := sourceFormation entry model p
      let receipt := sourceReceipt entry model p E positive (.base .empty)
      let occupied := occupationEquiv entry z p receipt root
      (rootIndex z p occupied.val).val = v ∧
      Nonempty (actualRoleLicence entry.inherited
        (typeRoleDatum z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p)
          (entry.chargedRequest (Support model) z p) (entry.extraRequest (Support model) z p))) ∧
      (∃ r s t : OccN entry z p formed E,
        r.val ≠ s.val ∧ s.val ≠ t.val ∧ t.val ≠ r.val ∧
        Nonempty (programAuthority (sourceInventory z p)
          (sourcePermission z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p))
          (loopProgram z p r.val s.val t.val) ()) ∧
        evaluateProgram (sourceInventory z p) (out := SourceSort.family)
          (loopProgram z p r.val s.val t.val) () = .inr (.scalar (loopValue z p r.val s.val t.val)) ∧
        (loopValue z p r.val s.val t.val).im ≠ 0) ∧
      (∀ target : Support model, ∃ used : entry.ChargedDomain (Support model) z p,
        let boundary := canonicalBoundaryInput z p
          (rootIndex z p occupied.val) target (commonLength (I := Support model) p E positive) E
        let program := mixedProgram z p (entry.chargedRequest (Support model) z p used) boundary
        Nonempty (programAuthority (sourceInventory z p)
          (sourcePermission z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p))
          program ()) ∧
        evaluateProgram (sourceInventory z p) (out := SourceSort.family) program () =
          .inr (.scalar (fieldBoundaryTrace z p boundary))) := by
  obtain ⟨model, located⟩ := every_ambient_occurrence_has_a_minimal_support live v
  let root : Support model := ⟨v, located⟩
  let z := sourcePhases model
  let formed := sourceFormation entry model p
  let receipt := sourceReceipt entry model p E positive (.base .empty)
  refine ⟨model, root, ?_, ⟨receivedRoleLicence entry z p formed⟩,
    occupied_live_loop_has_issued_program z p entry formed receipt, ?_⟩
  · change (rootIndex z p (canonicalCandidateEquiv z p root)).val = v
    rw [root_index_apply]
  · intro target
    exact formed_copy_mixed_program_realized z p entry formed E positive
      (rootIndex z p (occupationEquiv entry z p receipt root).val) target

end AASC.SMOriginalOccurrenceFormation226



#check AASC.SMOriginalOccurrenceFormation226.original_occurrence_has_formed_role_and_operations
#print axioms AASC.SMOriginalOccurrenceFormation226.original_occurrence_has_formed_role_and_operations
