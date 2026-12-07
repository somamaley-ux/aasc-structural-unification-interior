import SSMOriginalRoleReplay218

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalGraphApplication219

open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
open AASC.SMOriginalBridgeWitnessReduction AASC.SMOriginalNativeSourceBinding
open AASC.SMOriginalJointSourceBridge AASC.SMOriginalNeutralSourceInputs
open AASC.SMOriginalCouplingBinding AASC.SMOriginalMarkedRoleIncidence
open AASC.SMOriginalNeutralReceipt AASC.SMOriginalNeutralContextTransport AASC.SMOriginalNeutralInventory
open AASC.SMOriginalNetworkCoverage AASC.SMOriginalChargedProgram185
open AASC.SMOriginalRoleReplay218
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.ActualLawReception

variable {U : Type} {D : U} {y : OriginalYD U D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  {m : SourceModules y} {red : ReductionData y b vs v assemble} {rs : ResidualSchema red}
  {src : SourceCandidate m red rs} {d : DeformationInput src}
  {o : OriginalOrderInput d} {a : OriginalBridgeInput o}
  {owner : y.a1.Presentation y.target} {entry : SourceEntry y owner}
  {I T V : Type} [Fintype I] [DecidableEq I]
  {z : EdgePhases I} {p : OriginalFamilyParameters} {formed : entry.CopyDomain I z p}
  (c : OriginalCouplingInput a entry z p formed) (s : OriginalRoleInput c)

/-- An interface test only. Vary only the unconstrained application field
while retaining the original slot, status, graph, source and chart licence. -/
private def noApplication : OriginalRoleInput c :=
  { s with Application := fun _ _ _ => Empty }

theorem marked_receipts_independent_of_application
    (mark : T ≃ I) (kind : MatterKind) (i : T) (r : RoleFibre c s mark kind i) :
    AdmittedRequest (markedStatus c (noApplication c s) mark) (i, kind) =
      AdmittedRequest (markedStatus c s mark) (i, kind) ∧
    AdmittedRequest (slotProtocol c (noApplication c s) mark kind i) r =
      AdmittedRequest (slotProtocol c s mark kind i) r ∧
    protocolSignature (markedStatus c (noApplication c s) mark) (i, kind) =
      protocolSignature (markedStatus c s mark) (i, kind) ∧
    IsEmpty (GraphApplication c (noApplication c s) r.1) := by
  refine ⟨rfl, rfl, rfl, ⟨?_⟩⟩
  intro x
  exact x.2.2.elim

/-- From an actual graph application, bind the original charged formation
licence to the exact program arguments reconstructed from its full ports. -/
def actualGraphProgramAuthority (mark : T ≃ I) (kind : MatterKind) (i : T)
    (r : RoleFibre c s mark kind i) (app : GraphApplication c s r.1) :
    programAuthority (sourceInventory z p)
      (sourcePermission z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p))
      (contractionProgram (z := z) (p := p))
      (chargedEnvironment c ⟨s.slot r.1, app.1⟩ app.2.1) := by
  classical
  let w : CouplingWitness c := ⟨s.slot r.1, app.1⟩
  let req : ApplicationReceipt c w := app.2.1
  change programAuthority (sourceInventory z p)
    (sourcePermission z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p))
    (contractionProgram (z := z) (p := p)) (chargedEnvironment c w req)
  unfold contractionProgram
  rw [programAuthority]
  refine ⟨?_, ?_⟩
  · change sourcePermission z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p)
      .contraction (fun j => readOperand (contractionOperands (z := z) (p := p) j)
        (chargedEnvironment c w req))
    erw [original_arguments_read c w req]
    change (permissions entry.inherited z p).charged
      ⟨(invocation c w req).higgs,
        (fieldCoordinates z p).symm (fieldCoordinates z p (invocation c w req).left),
        (fieldCoordinates z p).symm (fieldCoordinates z p (invocation c w req).right)⟩
    simpa only [LinearEquiv.symm_apply_apply] using permission c w req
  · split <;> exact ()

def markedGraphProgramAuthority (mark : T ≃ I) (kind : MatterKind) (i : T)
    (r : RoleFibre c s mark kind i) (app : GraphApplication c s r.1) :
    let J := sourceInventory z p
    let u := sourceMark z p mark
    let permit := sourcePermission z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p)
    programAuthority (markedInventory z p mark) (markedPermission z p mark permit)
      (pulledProgram J _ u (contractionProgram (z := z) (p := p)))
      (pulledEnvironment J _ u (chargedEnvironment c ⟨s.slot r.1, app.1⟩ app.2.1)) := by
  dsimp only
  rw [concrete_generated_authority_transport]
  exact actualGraphProgramAuthority c s mark kind i r app

theorem actual_marked_graph_program_replays_native_reply (mark : T ≃ I)
    (kind : MatterKind) (i : T) (r : RoleFibre c s mark kind i)
    (app : GraphApplication c s r.1) :
    let J := sourceInventory z p
    let u := sourceMark z p mark
    let program := contractionProgram (z := z) (p := p)
    let env := chargedEnvironment c ⟨s.slot r.1, app.1⟩ app.2.1
    let permit := sourcePermission z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p)
    let event := actualEvent c s r.1 app
    Nonempty (programAuthority (markedInventory z p mark) (markedPermission z p mark permit)
      (pulledProgram J _ u program) (pulledEnvironment J _ u env)) ∧
    evaluateProgram (markedInventory z p mark)
      (pulledProgram J _ u program) (pulledEnvironment J _ u env) =
      .inr (u .scalar event.1.1.value) ∧
    (∀ failure, evaluateProgram (markedInventory z p mark)
      (pulledProgram J _ u program) (pulledEnvironment J _ u env) = .inl failure ↔
      evaluateProgram J program env = .inl failure) ∧
    event.2.1 = app.2.2 ∧ event.2.2 = s.licence := by
  dsimp only
  refine ⟨⟨markedGraphProgramAuthority c s mark kind i r app⟩, ?_, ?_, rfl, rfl⟩
  · exact original_marked_program_value c ⟨s.slot r.1, app.1⟩ app.2.1 mark
  · exact original_program_failure_exact c ⟨s.slot r.1, app.1⟩ app.2.1 mark

end AASC.SMOriginalGraphApplication219

#check AASC.SMOriginalGraphApplication219.marked_receipts_independent_of_application
#print axioms AASC.SMOriginalGraphApplication219.marked_receipts_independent_of_application
#check AASC.SMOriginalGraphApplication219.actualGraphProgramAuthority
#print axioms AASC.SMOriginalGraphApplication219.actualGraphProgramAuthority
#check AASC.SMOriginalGraphApplication219.markedGraphProgramAuthority
#print axioms AASC.SMOriginalGraphApplication219.markedGraphProgramAuthority
#check AASC.SMOriginalGraphApplication219.actual_marked_graph_program_replays_native_reply
#print axioms AASC.SMOriginalGraphApplication219.actual_marked_graph_program_replays_native_reply
