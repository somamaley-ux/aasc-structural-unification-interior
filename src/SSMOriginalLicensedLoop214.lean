import SSMOriginalNeutralField213

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalLicensedLoop214

open AASCKleinGordon.StructuralSM.GenerationPacket
open AASC.SMOriginalNetworkCoverage AASC.SMOriginalNeutralContextTransport
open AASC.SMOriginalNeutralMixedHistory AASC.SMOriginalNeutralReceipt
open AASC.SMOriginalNeutralSourceInputs AASC.SMOriginalNeutralComparison
open AASC.SMOriginalNeutralCanonicalCore AASC.SMA5

variable {I : Type} [Fintype I] [DecidableEq I]
variable (z : EdgePhases I) (p : OriginalFamilyParameters)

def loopProgram (r s t : CandN z p) : Program (sourceInventory z p) .family [] :=
  .call (.originalUse (loopQuestion z p r s t)) (fun i => Fin.elim0 i)
    (.done (.reference .here))

theorem loop_program_value (r s t : CandN z p) :
    evaluateProgram (sourceInventory z p) (out := SourceSort.family) (loopProgram z p r s t) () =
      .inr (.scalar (loopValue z p r s t)) := by
  classical
  let J := sourceInventory z p
  let call := SourceName.originalUse (loopQuestion z p r s t)
  let args : SourceArgs z p call :=
    fun i => readOperand (J := J) (Γ := []) (Fin.elim0 i) ()
  let value := FamilyValue.scalar (I := I) (loopValue z p r s t)
  have h : sourceResult z p call args = .ok value := loop_question_actual z p r s t
  have domain : J.Domain call args := ⟨value, h⟩
  have output : J.output call args domain = value :=
    Except.ok.inj ((resultValue_readback _ domain).symm.trans h)
  change (if dom : J.Domain call args then Sum.inr (J.output call args dom)
    else Sum.inl (0, ⟨call, J.diagnostic call args dom⟩) : ProgramResult J .family) = _
  rw [dif_pos domain, output]

variable {U : Type} {D : U} {y : OriginalYD U D} {owner : y.a1.Presentation y.target}
variable (entry : SourceEntry y owner) (formed : entry.CopyDomain I z p)

def issuedLoopCall (r s t : CandN z p) (rs : r ≠ s) (st : s ≠ t) (tr : t ≠ r) :
    NativeCall z p (permissions entry.inherited z p) :=
  .matrix (loopQuestion z p r s t) (entry.matrixFormation I z p formed (.triangle r s t rs st tr))

def issuedLoopAuthority (r s t : CandN z p) (rs : r ≠ s) (st : s ≠ t) (tr : t ≠ r) :
    programAuthority (sourceInventory z p)
      (sourcePermission z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p))
      (loopProgram z p r s t) () := by
  classical
  unfold loopProgram
  rw [programAuthority]
  refine ⟨entry.matrixFormation I z p formed (.triangle r s t rs st tr), ?_⟩
  split <;> exact ()

variable {E : ℝ}

theorem issued_loop_extends_exact_history (receipt : Receipt entry z p formed E)
    (r s t : CandN z p) (rs : r ≠ s) (st : s ≠ t) (tr : t ≠ r) :
    entries z p (permissions entry.inherited z p)
      (.append receipt.prior (issuedLoopCall z p entry formed r s t rs st tr)) =
      entries z p (permissions entry.inherited z p) receipt.prior ++
        [.matrix (loopQuestion z p r s t)
          (entry.matrixFormation I z p formed (.triangle r s t rs st tr))
          (.ok (.scalar (loopValue z p r s t)))] ∧
    firstFailureFrom z p (permissions entry.inherited z p) 0
      (entries z p (permissions entry.inherited z p)
        (.append receipt.prior (issuedLoopCall z p entry formed r s t rs st tr))) =
      firstFailureFrom z p (permissions entry.inherited z p) 0
        (entries z p (permissions entry.inherited z p) receipt.prior) := by
  let a := permissions entry.inherited z p
  let event : Event z p a := .matrix (loopQuestion z p r s t)
    (entry.matrixFormation I z p formed (.triangle r s t rs st tr))
    (.ok (.scalar (loopValue z p r s t)))
  let xs := entries z p a receipt.prior
  have appended : entries z p a
      (.append receipt.prior (issuedLoopCall z p entry formed r s t rs st tr)) = xs ++ [event] := by
    change xs ++ [Event.matrix (loopQuestion z p r s t)
      (entry.matrixFormation I z p formed (.triangle r s t rs st tr))
      (evalOriginalFamilyUse z p (loopQuestion z p r s t))] = _
    rw [loop_question_actual]
  refine ⟨appended, ?_⟩
  rw [appended]
  change firstFailureFrom z p a 0 (xs ++ [event]) = firstFailureFrom z p a 0 xs
  have preserves (priorEntries : List (Event z p a)) (n : Nat) :
      firstFailureFrom z p a n (priorEntries ++ [event]) = firstFailureFrom z p a n priorEntries := by
    induction priorEntries generalizing n with
    | nil => rfl
    | cons head tail ih =>
      cases h : eventFailure z p a head with
      | none => simpa only [List.cons_append, firstFailureFrom, h] using ih (n + 1)
      | some f => simp only [List.cons_append, firstFailureFrom, h]
  exact preserves xs 0

theorem occupied_live_loop_has_issued_program (receipt : Receipt entry z p formed E) :
    ∃ r s t : AASC.SMOriginalNeutralSourceInputs.OccN entry z p formed E,
      r.val ≠ s.val ∧ s.val ≠ t.val ∧ t.val ≠ r.val ∧
      Nonempty (programAuthority (sourceInventory z p)
        (sourcePermission z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p))
        (loopProgram z p r.val s.val t.val) ()) ∧
      evaluateProgram (sourceInventory z p) (out := SourceSort.family)
        (loopProgram z p r.val s.val t.val) () = .inr (.scalar (loopValue z p r.val s.val t.val)) ∧
      (loopValue z p r.val s.val t.val).im ≠ 0 := by
  obtain ⟨i, j, k, ij, jk, ki, live⟩ := receipt.compatible.circuit
  let eqv := canonicalCandidateEquiv z p
  let r := occupationEquiv entry z p receipt i
  let s := occupationEquiv entry z p receipt j
  let t := occupationEquiv entry z p receipt k
  have rs : r.val ≠ s.val := eqv.injective.ne ij
  have st : s.val ≠ t.val := eqv.injective.ne jk
  have tr : t.val ≠ r.val := eqv.injective.ne ki
  refine ⟨r, s, t, rs, st, tr, ⟨issuedLoopAuthority z p entry formed r.val s.val t.val rs st tr⟩,
    loop_program_value z p r.val s.val t.val, ?_⟩
  change (loopValue z p (eqv i) (eqv j) (eqv k)).im ≠ 0
  rw [loop_value_on_assignment]
  exact live

end AASC.SMOriginalLicensedLoop214

#check AASC.SMOriginalLicensedLoop214.loopProgram
#print axioms AASC.SMOriginalLicensedLoop214.loopProgram
#check AASC.SMOriginalLicensedLoop214.loop_program_value
#print axioms AASC.SMOriginalLicensedLoop214.loop_program_value
#check AASC.SMOriginalLicensedLoop214.issuedLoopCall
#print axioms AASC.SMOriginalLicensedLoop214.issuedLoopCall
#check AASC.SMOriginalLicensedLoop214.issuedLoopAuthority
#print axioms AASC.SMOriginalLicensedLoop214.issuedLoopAuthority
#check AASC.SMOriginalLicensedLoop214.issued_loop_extends_exact_history
#print axioms AASC.SMOriginalLicensedLoop214.issued_loop_extends_exact_history
#check AASC.SMOriginalLicensedLoop214.occupied_live_loop_has_issued_program
#print axioms AASC.SMOriginalLicensedLoop214.occupied_live_loop_has_issued_program
