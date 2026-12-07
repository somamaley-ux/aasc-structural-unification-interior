import SSMOriginalFamilyUnary211

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalBoundaryProgram212

open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASC.SMOriginalNetworkCoverage AASC.SMOriginalNeutralContextTransport
open AASC.SMOriginalNeutralBoundaryUse AASC.SMOriginalNeutralBoundaryRecord
open AASC.SMOriginalNeutralCanonicalCore AASC.SMOriginalNeutralMixedHistory
open AASC.SMOriginalNeutralReceipt AASC.SMOriginalNeutralField

variable {I : Type} [Fintype I] [DecidableEq I]
variable (z : EdgePhases I) (p : OriginalFamilyParameters)

def boundaryProgram (q : BoundaryInput (canonicalSource z p)) :
    Program (sourceInventory z p) .family [] :=
  .call .boundaryRead (fun i => Fin.cases (.fixed q) (fun j => Fin.elim0 j) i)
    (.done (.reference .here))

theorem boundary_program_matches_source_record
    (a : Permissions.{0,0,0,0,0} z p) (prior : OriginalFamilyHistory z p)
    (q : BoundaryInput (canonicalSource z p)) (permit : a.boundary q) :
    evaluateProgram (sourceInventory z p) (out := SourceSort.family) (boundaryProgram z p q) () =
      match (nativeRecord z p prior q permit).status with
      | .ok value => .inr value
      | .error f => .inl (0, ⟨.boundaryRead, f⟩) := by
  classical
  let J := sourceInventory z p
  let args : SourceArgs z p .boundaryRead :=
    fun i => readOperand (J := J) (Γ := []) (Fin.cases (.fixed q) (fun j => Fin.elim0 j) i) ()
  have literal : sourceResult z p .boundaryRead args = evalOriginalFamilyUse z p (boundaryExpression q) := rfl
  change (if h : J.Domain .boundaryRead args then
    Sum.inr (J.output .boundaryRead args h)
    else .inl (0, ⟨.boundaryRead, J.diagnostic .boundaryRead args h⟩) : ProgramResult J .family) = _
  rw [native_record_actual_status]
  cases hr : evalOriginalFamilyUse z p (boundaryExpression q) with
  | ok v =>
    have call : sourceResult z p .boundaryRead args = .ok v := literal.trans hr
    have dom : J.Domain .boundaryRead args := ⟨v, call⟩
    have output : J.output .boundaryRead args dom = v :=
      Except.ok.inj ((resultValue_readback _ dom).symm.trans call)
    rw [dif_pos dom, output]
  | error f =>
    have call : sourceResult z p .boundaryRead args = .error f := literal.trans hr
    have bad : ¬ J.Domain .boundaryRead args := by
      rintro ⟨v, ok⟩
      change sourceResult z p .boundaryRead args = .ok v at ok
      rw [call] at ok
      cases ok
    have errorValue {V : Type} (r : Except FamilyFailure V)
        (absent : ¬ ∃ v, r = .ok v) (exactError : r = .error f) :
        resultError r absent = f := by
      cases exactError
      rfl
    have diagnostic : J.diagnostic .boundaryRead args bad = f := errorValue _ bad call
    rw [dif_neg bad, diagnostic]

def boundaryProgramAuthority (a : Permissions.{0,0,0,0,0} z p)
    (primitive : (g : SourceName I) → SourceArgs z p g → Type)
    (q : BoundaryInput (canonicalSource z p)) (permit : a.boundary q) :
    programAuthority (sourceInventory z p) (sourcePermission z p a primitive)
      (boundaryProgram z p q) () := by
  classical
  unfold boundaryProgram
  rw [programAuthority]
  refine ⟨permit, ?_⟩
  split <;> exact ()

private theorem firstFailureAppend (a : Permissions.{0,0,0,0,0} z p)
    (xs ys : List (Event z p a)) (pos : Nat) :
    firstFailureFrom z p a pos (xs ++ ys) =
      match firstFailureFrom z p a pos xs with
      | some f => some f
      | none => firstFailureFrom z p a (pos + xs.length) ys := by
  induction xs generalizing pos with
  | nil => simp only [List.nil_append, firstFailureFrom, List.length_nil, Nat.add_zero]
  | cons x xs ih =>
    cases hx : eventFailure z p a x with
    | some f => simp only [List.cons_append, firstFailureFrom, hx]
    | none =>
      simp only [List.cons_append, firstFailureFrom, hx]
      have position : pos + 1 + xs.length = pos + (x :: xs).length := by
        simp only [List.length_cons]
        omega
      rw [ih, position]

theorem boundary_append_reflects_first_failure
    (a : Permissions.{0,0,0,0,0} z p) (prior : History z p a)
    (q : BoundaryInput (canonicalSource z p)) (permit : a.boundary q) :
    firstFailureFrom z p a 0 (entries z p a (.append prior (.boundary q permit))) =
      match firstFailureFrom z p a 0 (entries z p a prior) with
      | some f => some f
      | none =>
        match evaluateProgram (sourceInventory z p) (out := SourceSort.family) (boundaryProgram z p q) () with
        | .inl (pos, ⟨_, f⟩) => some ((entries z p a prior).length + pos, f)
        | .inr _ => none := by
  change firstFailureFrom z p a 0
      (entries z p a prior ++ [.boundary q (nativeRecord z p (matrixProjection z p a prior) q permit)]) = _
  rw [firstFailureAppend, boundary_program_matches_source_record z p a (matrixProjection z p a prior) q permit]
  cases firstFailureFrom z p a 0 (entries z p a prior) with
  | some f => rfl
  | none =>
    simp only [Nat.zero_add, firstFailureFrom, eventFailure]
    cases (nativeRecord z p (matrixProjection z p a prior) q permit).status <;> rfl

theorem boundary_program_exact_nonpositive_energy
    (a : Permissions.{0,0,0,0,0} z p) (prior : OriginalFamilyHistory z p)
    (q : BoundaryInput (canonicalSource z p)) (permit : a.boundary q)
    (hE : q.energy ≤ 0) :
    evaluateProgram (sourceInventory z p) (out := SourceSort.family) (boundaryProgram z p q) () =
      .inl (0, ⟨.boundaryRead, .parameterDomain⟩) ∧
    (nativeRecord z p prior q permit).diagnostics = [.parameterDomain] ∧
    ¬ SourceAdmitted (nativeRecord z p prior q permit) := by
  have status := native_record_energy_error z p prior q permit hE
  refine ⟨?_, ?_, native_record_nonpositive_not_admitted z p prior q permit hE⟩
  · rw [boundary_program_matches_source_record z p a prior q permit, status]
  · change resultDiagnostics (nativeRecord z p prior q permit).status = _
    rw [status]
    rfl

open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
open AASC.SMOriginalBridgeWitnessReduction AASC.SMOriginalNativeSourceBinding
open AASC.SMOriginalJointSourceBridge AASC.SMOriginalNeutralSourceInputs
open AASC.SMOriginalNeutralInventory AASC.SMOriginalNeutralComparison
open AASCKleinGordon.StructuralSM.ActualLawReception
open AASC.SMOriginalOccupiedBoundary192

variable {U : Type} {D : U} {y : OriginalYD U D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  {m : SourceModules y} {red : ReductionData y b vs v assemble} {rs : ResidualSchema red}
  {src : SourceCandidate m red rs} {d : DeformationInput src}
  {o : OriginalOrderInput d} {a : OriginalBridgeInput o}
  {owner : y.a1.Presentation y.target} {entry : SourceEntry y owner}

theorem occupied_boundary_program_uses_original_authority
    {formed : entry.CopyDomain I z p} {E : ℝ}
    (receipt : Receipt entry z p formed E)
    (bnd : CommonBoundary z p (permissions entry.inherited z p) receipt.assignment E)
    (r t : AASC.SMOriginalNeutralSourceInputs.OccN entry z p formed E)
    (primitive : (g : SourceName I) → SourceArgs z p g → Type) :
    let q := occupiedBoundaryInput receipt bnd r t
    Nonempty (programAuthority (sourceInventory z p)
      (sourcePermission z p (permissions entry.inherited z p) primitive) (boundaryProgram z p q) ()) ∧
    evaluateProgram (sourceInventory z p) (out := SourceSort.family) (boundaryProgram z p q) () =
      .inr (.scalar (fieldBoundaryTrace z p q)) := by
  intro q
  have occupied := occupied_boundary_retains_licence_and_response receipt bnd r t
  obtain ⟨⟨permit⟩, readout, _⟩ := occupied
  have authority : (permissions entry.inherited z p).boundary q := permit
  refine ⟨⟨boundaryProgramAuthority z p _ primitive q authority⟩, ?_⟩
  rw [boundary_program_matches_source_record z p _ .empty q authority,
    native_record_actual_status, readout]

end AASC.SMOriginalBoundaryProgram212

#check AASC.SMOriginalBoundaryProgram212.boundaryProgram
#print axioms AASC.SMOriginalBoundaryProgram212.boundaryProgram
#check AASC.SMOriginalBoundaryProgram212.boundary_program_matches_source_record
#print axioms AASC.SMOriginalBoundaryProgram212.boundary_program_matches_source_record
#check AASC.SMOriginalBoundaryProgram212.boundaryProgramAuthority
#print axioms AASC.SMOriginalBoundaryProgram212.boundaryProgramAuthority
#check AASC.SMOriginalBoundaryProgram212.boundary_append_reflects_first_failure
#print axioms AASC.SMOriginalBoundaryProgram212.boundary_append_reflects_first_failure
#check AASC.SMOriginalBoundaryProgram212.boundary_program_exact_nonpositive_energy
#print axioms AASC.SMOriginalBoundaryProgram212.boundary_program_exact_nonpositive_energy
#check AASC.SMOriginalBoundaryProgram212.occupied_boundary_program_uses_original_authority
#print axioms AASC.SMOriginalBoundaryProgram212.occupied_boundary_program_uses_original_authority
