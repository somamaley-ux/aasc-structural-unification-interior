import SSMOriginalChargedQuotient222

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalCurrentQuotient223

open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
open AASC.SMOriginalBridgeWitnessReduction AASC.SMOriginalNativeSourceBinding
open AASC.SMOriginalJointSourceBridge AASC.SMOriginalNeutralSourceInputs
open AASC.SMOriginalRootedRestrictions AASC.SMOriginalPolynomialRoles
open AASC.SMOriginalChargedQuotient222 AASC.SMOriginalNeutralContextTransport
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.ActualGauge
open AASCKleinGordon.StructuralSM.ActualLawReception
open AASCKleinGordon.StructuralSM.GenerationPacket AASCKleinGordon.StructuralSM.GradedGauge

variable {U : Type} {D : U} {y : OriginalYD U D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  {m : SourceModules y} {red : ReductionData y b vs v assemble} {rs : ResidualSchema red}
  {src : SourceCandidate m red rs} {d : DeformationInput src}
  {o : OriginalOrderInput d} {a : OriginalBridgeInput o}
  {owner : y.a1.Presentation y.target} {entry : SourceEntry y owner}
  {I T : Type} [Fintype I] [DecidableEq I]
  {z : EdgePhases I} {p : OriginalFamilyParameters} {formed : entry.CopyDomain I z p}
local notation "Source" => CompleteSource (a := a) (entry := entry) (z := z) (p := p) (formed := formed)

/-- Use the four original rooted restrictions of one complete source. The
input is the full field rather than independently varying sibling values. -/
def currentRoles (source : Source) (mark : T ≃ I) (x : ActualFieldTuple I) :
    T × Fin 2 → CellPorts :=
  fun cell =>
    (operand ⟨source, mark, cell.1, .neutralWeak⟩ x cell.2,
     operand ⟨source, mark, cell.1, .colorlessCharged⟩ x cell.2,
     operand ⟨source, mark, cell.1, .coloredUp⟩ x cell.2,
     operand ⟨source, mark, cell.1, .coloredDown⟩ x cell.2)

theorem current_roles_reconstruct_complete_field (source : Source) (mark : T ≃ I)
    (x : ActualFieldTuple I) :
    AASC.SMOriginalPolynomialRoles.assemble (fun cell => currentRoles source mark x (mark.symm cell.1, cell.2)) = x := by
  have rewind : (fun cell : I × Fin 2 => currentRoles source mark x (mark.symm cell.1, cell.2)) =
      ports x := by
    funext cell
    rcases cell with ⟨i, spin⟩
    change ((ports x (mark (mark.symm i), spin)).1,
      (ports x (mark (mark.symm i), spin)).2.1,
      (ports x (mark (mark.symm i), spin)).2.2.1,
      (ports x (mark (mark.symm i), spin)).2.2.2) = ports x (i, spin)
    rw [Equiv.apply_symm_apply]
  rw [rewind, assemble_ports]

theorem current_roles_faithful_on_complete_fields (source : Source) (mark : T ≃ I)
    (x y : ActualFieldTuple I) :
    currentRoles source mark x = currentRoles source mark y ↔ x = y := by
  constructor
  · intro h
    calc
      x = AASC.SMOriginalPolynomialRoles.assemble (fun cell => currentRoles source mark x (mark.symm cell.1, cell.2)) :=
        (current_roles_reconstruct_complete_field source mark x).symm
      _ = AASC.SMOriginalPolynomialRoles.assemble (fun cell => currentRoles source mark y (mark.symm cell.1, cell.2)) :=
        congrArg (fun (rows : T × Fin 2 → CellPorts) => AASC.SMOriginalPolynomialRoles.assemble (fun cell : I × Fin 2 => rows (mark.symm cell.1, cell.2))) h
      _ = y := current_roles_reconstruct_complete_field source mark y
  · intro h
    exact congrArg (currentRoles source mark) h

theorem original_quotient_action_readback_at_all_currents (source : Source) (mark : T ≃ I)
    (law : LocalLaw.LocalLawParameters) (g : SMGroup) (x : ActualFieldTuple I) (i : T) (spin : Fin 2) :
    currentRoles source mark (selectedFieldRepresentation law (QuotientGroup.mk g) x) (i, spin) =
      (operatedOperand ⟨source, mark, i, .neutralWeak⟩ g x spin,
       operatedOperand ⟨source, mark, i, .colorlessCharged⟩ g x spin,
       operatedOperand ⟨source, mark, i, .coloredUp⟩ g x spin,
       operatedOperand ⟨source, mark, i, .coloredDown⟩ g x spin) :=
  rfl

theorem all_current_replies_compare_exact_native_field_actions (source : Source)
    (mark : T ≃ I) (law : LocalLaw.LocalLawParameters)
    (g h : SMGroup) (x y : ActualFieldTuple I) :
    currentRoles source mark (selectedFieldRepresentation law (QuotientGroup.mk g) x) =
      currentRoles source mark (selectedFieldRepresentation law (QuotientGroup.mk h) y) ↔
    sourceResult z p (.fieldAction g) (fun i => Fin.cases x (fun j => Fin.elim0 j) i) =
      sourceResult z p (.fieldAction h) (fun i => Fin.cases y (fun j => Fin.elim0 j) i) := by
  rw [current_roles_faithful_on_complete_fields]
  constructor
  · intro same
    exact congrArg Except.ok same
  · intro same
    exact Except.ok.inj same

end AASC.SMOriginalCurrentQuotient223

#check AASC.SMOriginalCurrentQuotient223.currentRoles
#print axioms AASC.SMOriginalCurrentQuotient223.currentRoles
#check AASC.SMOriginalCurrentQuotient223.current_roles_reconstruct_complete_field
#print axioms AASC.SMOriginalCurrentQuotient223.current_roles_reconstruct_complete_field
#check AASC.SMOriginalCurrentQuotient223.current_roles_faithful_on_complete_fields
#print axioms AASC.SMOriginalCurrentQuotient223.current_roles_faithful_on_complete_fields
#check AASC.SMOriginalCurrentQuotient223.original_quotient_action_readback_at_all_currents
#print axioms AASC.SMOriginalCurrentQuotient223.original_quotient_action_readback_at_all_currents
#check AASC.SMOriginalCurrentQuotient223.all_current_replies_compare_exact_native_field_actions
#print axioms AASC.SMOriginalCurrentQuotient223.all_current_replies_compare_exact_native_field_actions
