import SSMOriginalGraphApplication219

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalStopContinuation220

open AASCKleinGordon.StructuralSM.GenerationPacket
open AASC.SMOriginalNetworkCoverage AASC.SMOriginalNeutralContextTransport
open AASC.SMOriginalNeutralReceipt AASC.SMSourceOwnedRegisteredProgramStop095

variable {I : Type} [Fintype I] [DecidableEq I]
variable (z : EdgePhases I) (p : OriginalFamilyParameters)
local notation "J" => sourceInventory z p

/-- Replace the continuation only at a return boundary. Every earlier original
primitive, operand reference and extended environment stays literal. -/
def continueAtReturn {out target : SourceSort}
    (next : {Γ : List SourceSort} → Operand J Γ out → Program J target Γ) :
    {Γ : List SourceSort} → Program J out Γ → Program J target Γ
  | _, .done operand => next operand
  | _, .call head ports rest => .call head ports (continueAtReturn (fun {_Γ} => next) rest)

variable (permit : (g : SourceName I) → SourceArgs z p g → Type)

def carryNativeStop {out target : SourceSort}
    (next : {Γ : List SourceSort} → Operand J Γ out → Program J target Γ) :
    {Γ : List SourceSort} → {program : Program J out Γ} → {env : Environment J Γ} →
    {failure : Failure J} → SourceStop z p permit program env failure →
      SourceStop z p permit (continueAtReturn z p next program) env failure
  | _, _, _, _, .here head ports rest env auth tag signed =>
      .here head ports (continueAtReturn z p next rest) env auth tag signed
  | _, _, _, _, .step head ports rest env auth domain value graph failure later =>
      .step head ports (continueAtReturn z p next rest) env auth domain value graph failure
        (carryNativeStop (fun {_Γ} => next) later)

theorem continuation_retains_exact_failed_operand {out target : SourceSort}
    (next : {Γ : List SourceSort} → Operand J Γ out → Program J target Γ)
    {Γ : List SourceSort} {program : Program J out Γ} {env : Environment J Γ}
    {failure : Failure J} (actual : SourceStop z p permit program env failure) :
    focusFailure z p permit (carryNativeStop z p permit next actual) =
      focusFailure z p permit actual := by
  induction actual with
  | here => simp only [carryNativeStop, focusFailure]
  | step head ports rest env auth domain value graph failure later ih =>
    simpa only [carryNativeStop, focusFailure] using ih

theorem continuation_cannot_repair_licensed_stop {out target : SourceSort}
    (next : {Γ : List SourceSort} → Operand J Γ out → Program J target Γ)
    {Γ : List SourceSort} {program : Program J out Γ} {env : Environment J Γ}
    (authority : programAuthority J permit program env)
    (failure : Failure J) (stopped : evaluateProgram J program env = .inl failure) :
    ∃ actual : SourceStop z p permit (continueAtReturn z p next program) env failure,
      evaluateProgram J (continueAtReturn z p next program) env = .inl failure ∧
      focusFailure z p permit actual =
        focusFailure z p permit (recoverStop z p permit program env authority failure stopped) := by
  let original := recoverStop z p permit program env authority failure stopped
  let retained := carryNativeStop z p permit next original
  exact ⟨retained, stop_is_original_first_failure z p permit retained,
    continuation_retains_exact_failed_operand z p permit next original⟩

open AASC.SMOriginalOwnedSourceInputsIndependent731b

theorem original_issued_word_retains_failure_under_continuation
    {Interior : Type} {D : Interior} {C : OwnCore Interior D}
    (s : SourceInputs C I z p) (x : s.entry.ExtraDomain I z p)
    {target : SourceSort}
    (next : {Γ : List SourceSort} → Operand J Γ (ownedProgram z p s x).out → Program J target Γ)
    (failure : Failure J)
    (stopped : useSignature z p (ownedProgram z p s x) = .inl failure) :
    let native := ownedProgram z p s x
    let permit := ownedPermit z p s
    ∃ actual : SourceStop z p permit (continueAtReturn z p next native.program) native.arguments failure,
      evaluateProgram J (continueAtReturn z p next native.program) native.arguments = .inl failure ∧
      focusFailure z p permit actual =
        focusFailure z p permit
          (recoverStop z p permit native.program native.arguments (ownedAuthority z p s x) failure stopped) :=
  continuation_cannot_repair_licensed_stop z p (ownedPermit z p s) next
    (ownedAuthority z p s x) failure stopped

end AASC.SMOriginalStopContinuation220

#check AASC.SMOriginalStopContinuation220.continueAtReturn
#print axioms AASC.SMOriginalStopContinuation220.continueAtReturn
#check AASC.SMOriginalStopContinuation220.carryNativeStop
#print axioms AASC.SMOriginalStopContinuation220.carryNativeStop
#check AASC.SMOriginalStopContinuation220.continuation_retains_exact_failed_operand
#print axioms AASC.SMOriginalStopContinuation220.continuation_retains_exact_failed_operand
#check AASC.SMOriginalStopContinuation220.continuation_cannot_repair_licensed_stop
#print axioms AASC.SMOriginalStopContinuation220.continuation_cannot_repair_licensed_stop
#check AASC.SMOriginalStopContinuation220.original_issued_word_retains_failure_under_continuation
#print axioms AASC.SMOriginalStopContinuation220.original_issued_word_retains_failure_under_continuation
