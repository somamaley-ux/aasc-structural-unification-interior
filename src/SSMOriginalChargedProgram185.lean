import SSMOriginalBridgeReply183

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AASC.SMOriginalChargedProgram185
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
open AASC.SMOriginalNativeSourceBinding AASC.SMOriginalJointSourceBridge
open AASC.SMOriginalNeutralSourceInputs AASC.SMOriginalNeutralInventory
open AASC.SMOriginalNeutralCanonicalCore AASC.SMOriginalNeutralContextTransport
open AASC.SMOriginalNeutralReceipt AASC.SMOriginalNeutralField
open AASC.SMOriginalCouplingBinding AASC.SMOriginalNetworkCoverage
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.ActualGauge
open AASCKleinGordon.StructuralSM.GradedGauge AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.InvariantTrilinears

variable {U : Type} {D : U} {y : OriginalYD U D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  {m : SourceModules y} {red : ReductionData y b vs v assemble} {rs : ResidualSchema red}
  {src : SourceCandidate m red rs} {d : DeformationInput src} {o : OriginalOrderInput d}
  {a : OriginalBridgeInput o} {owner : y.a1.Presentation y.target} {entry : SourceEntry y owner}
  {I : Type} [Fintype I] [DecidableEq I]
  {z : EdgePhases I} {p : OriginalFamilyParameters} {formed : entry.CopyDomain I z p}
  (c : OriginalCouplingInput a entry z p formed) (w : CouplingWitness c)
  (q : ApplicationReceipt c w)

local notation "J" => sourceInventory z p
local notation "Γ" => [SourceSort.higgs, SourceSort.fields, SourceSort.fields]

/-- Both fields are read from the complete ports of this exact charged receipt. -/
def chargedEnvironment : Environment J Γ :=
  ((invocation c w q).higgs,
    AASC.SMOriginalPolynomialRoles.assemble (leftPorts c w q),
    AASC.SMOriginalPolynomialRoles.assemble (rightPorts c w q), ())

def contractionOperands : (i : Fin 3) →
    Operand J Γ ((J).input .contraction i) :=
  Fin.cases (.reference .here)
    (Fin.cases (.reference (.there .here))
      (Fin.cases (.reference (.there (.there .here))) (fun i => Fin.elim0 i)))

/-- A single original call, with its result returned through the first reference. -/
def contractionProgram : Program J .scalar Γ :=
  .call .contraction (contractionOperands (z := z) (p := p)) (.done (.reference .here))

theorem original_arguments_read :
    (fun i => readOperand (contractionOperands (z := z) (p := p) i)
      (chargedEnvironment c w q)) = arguments c w q := by
  have h := both_operands_reconstruct c w q
  simp only [chargedEnvironment, h.1, h.2]
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun i => Fin.elim0 i) k) j) i
  · rfl
  · rfl
  · rfl

theorem original_program_value :
    evaluateProgram J (contractionProgram (z := z) (p := p)) (chargedEnvironment c w q) =
      .inr (contractionValue z p (invocation c w q)) := by
  let xs : SourceArgs z p .contraction :=
    fun i => readOperand (contractionOperands (z := z) (p := p) i) (chargedEnvironment c w q)
  have hcall : sourceResult z p .contraction xs = .ok (contractionValue z p (invocation c w q)) := by
    have hargs : xs = arguments c w q := original_arguments_read c w q
    rw [hargs]
    exact literal_operation_application c w q
  have hdom : (J).Domain .contraction xs := ⟨_, hcall⟩
  have hv : (J).output .contraction xs hdom = contractionValue z p (invocation c w q) := by
    apply Except.ok.inj
    exact (resultValue_readback _ hdom).symm.trans hcall
  classical
  change (if h : (J).Domain .contraction xs then
      (Sum.inr ((J).output .contraction xs h) : ProgramResult J .scalar)
    else .inl (0, ⟨.contraction, (J).diagnostic .contraction xs h⟩)) = _
  rw [dif_pos hdom, hv]

theorem original_program_failure_exact {T : Type} (mark : T ≃ I)
    (failure : Failure J) :
    evaluateProgram (markedInventory z p mark)
      (pulledProgram J _ (sourceMark z p mark) (contractionProgram (z := z) (p := p)))
      (pulledEnvironment J _ (sourceMark z p mark) (chargedEnvironment c w q))
        = .inl failure ↔
    evaluateProgram J (contractionProgram (z := z) (p := p)) (chargedEnvironment c w q)
        = .inl failure :=
  concrete_generated_failure_exact z p mark _ _ failure

theorem original_marked_program_value {T : Type} (mark : T ≃ I) :
    evaluateProgram (markedInventory z p mark)
      (pulledProgram J _ (sourceMark z p mark) (contractionProgram (z := z) (p := p)))
      (pulledEnvironment J _ (sourceMark z p mark) (chargedEnvironment c w q)) =
      .inr (sourceMark z p mark .scalar (contractionValue z p (invocation c w q))) := by
  rw [concrete_generated_context_transport, original_program_value c w q]
  rfl

end AASC.SMOriginalChargedProgram185

#check AASC.SMOriginalChargedProgram185.chargedEnvironment
#print axioms AASC.SMOriginalChargedProgram185.chargedEnvironment
#check AASC.SMOriginalChargedProgram185.contractionOperands
#print axioms AASC.SMOriginalChargedProgram185.contractionOperands
#check AASC.SMOriginalChargedProgram185.contractionProgram
#print axioms AASC.SMOriginalChargedProgram185.contractionProgram
#check AASC.SMOriginalChargedProgram185.original_arguments_read
#print axioms AASC.SMOriginalChargedProgram185.original_arguments_read
#check AASC.SMOriginalChargedProgram185.original_program_value
#print axioms AASC.SMOriginalChargedProgram185.original_program_value
#check AASC.SMOriginalChargedProgram185.original_program_failure_exact
#print axioms AASC.SMOriginalChargedProgram185.original_program_failure_exact
#check AASC.SMOriginalChargedProgram185.original_marked_program_value
#print axioms AASC.SMOriginalChargedProgram185.original_marked_program_value
