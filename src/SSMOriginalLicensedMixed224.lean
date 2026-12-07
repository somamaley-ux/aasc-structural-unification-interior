import SSMOriginalCurrentQuotient223

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalLicensedMixed224

open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASC.SMOriginalNetworkCoverage AASC.SMOriginalNeutralContextTransport
open AASC.SMOriginalNeutralBoundaryUse AASC.SMOriginalNeutralBoundaryRecord
open AASC.SMOriginalNeutralCanonicalCore AASC.SMOriginalNeutralMixedHistory
open AASC.SMOriginalNeutralReceipt AASC.SMOriginalNeutralField
open AASC.SMOriginalNeutralSourceInputs AASC.SMA5
open AASC.SMOriginalNeutralInventory AASCKleinGordon.StructuralSM.GradedGauge

variable {I : Type} [Fintype I] [DecidableEq I]
variable (z : EdgePhases I) (p : OriginalFamilyParameters)

private theorem successfulStep {out : SourceSort} {Γ : List SourceSort} {g : SourceName I}
    (ports : (i : Fin (sourceInputs g).length) →
      Operand (sourceInventory z p) Γ ((sourceInputs g).get i))
    (next : Program (sourceInventory z p) out (sourceOutput g :: Γ))
    (env : Environment (sourceInventory z p) Γ)
    (value : SourceValue z p (sourceOutput g))
    (success : sourceResult z p g (fun i => readOperand (ports i) env) = .ok value) :
    evaluateProgram (sourceInventory z p) (.call g ports next) env =
      advanceFailure (evaluateProgram (sourceInventory z p) next (value, env)) := by
  classical
  let J := sourceInventory z p
  let args : SourceArgs z p g := fun i => readOperand (ports i) env
  have domain : J.Domain g args := ⟨value, success⟩
  have output : J.output g args domain = value :=
    Except.ok.inj ((resultValue_readback _ domain).symm.trans success)
  change (if dom : J.Domain g args then
    advanceFailure (evaluateProgram J next (J.output g args dom, env))
    else .inl (0, ⟨g, J.diagnostic g args dom⟩)) = _
  rw [dif_pos domain, output]

private def contractionPorts (q : ContractionInput z p)
    (i : Fin (sourceInputs (.contraction : SourceName I)).length) :
    Operand (sourceInventory z p) [] ((sourceInputs (.contraction : SourceName I)).get i) :=
  .fixed (chargedArguments z p q i)

private def boundaryPorts {Γ : List SourceSort} (q : BoundaryInput (canonicalSource z p))
    (i : Fin (sourceInputs (.boundaryRead : SourceName I)).length) :
    Operand (sourceInventory z p) Γ ((sourceInputs (.boundaryRead : SourceName I)).get i) :=
  .fixed (Fin.cases q (fun j => Fin.elim0 j) i)

/-- Execute two original algebraic calls before a boundary call on the same inventory. -/
def mixedProgram (charged : ContractionInput z p) (boundary : BoundaryInput (canonicalSource z p)) :
    Program (sourceInventory z p) .family [] :=
  .call .contraction (contractionPorts z p charged)
    (.call .neutralLaw (fun i => Fin.elim0 i)
      (.call .boundaryRead (boundaryPorts z p boundary) (.done (.reference .here))))

variable {U : Type} {D : U} {y : OriginalYD U D} {owner : y.a1.Presentation y.target}

def mixedProgramAuthority (entry : SourceEntry y owner) (formed : entry.CopyDomain I z p)
    (used : entry.ChargedDomain I z p) (boundary : BoundaryInput (canonicalSource z p))
    (issuedBoundary : entry.BoundaryDomain I z p formed boundary) :
    programAuthority (sourceInventory z p)
      (sourcePermission z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p))
      (mixedProgram z p (entry.chargedRequest I z p used) boundary) () := by
  classical
  unfold mixedProgram
  rw [programAuthority]
  constructor
  · let q := entry.chargedRequest I z p used
    change (permissions entry.inherited z p).charged
      ⟨q.higgs, (fieldCoordinates z p).symm (fieldCoordinates z p q.left),
        (fieldCoordinates z p).symm (fieldCoordinates z p q.right)⟩
    simpa only [LinearEquiv.symm_apply_apply] using entry.chargedFormation I z p formed used
  · split
    · rw [programAuthority]
      refine ⟨entry.fieldFormation I z p formed, ?_⟩
      split
      · rw [programAuthority]
        refine ⟨entry.boundaryLicence I z p formed boundary issuedBoundary, ?_⟩
        split <;> exact ()
      · exact ()
    · exact ()

theorem mixed_program_reads_exact_boundary_or_first_failure
    (charged : ContractionInput z p) (boundary : BoundaryInput (canonicalSource z p)) :
    evaluateProgram (sourceInventory z p) (out := SourceSort.family)
      (mixedProgram z p charged boundary) () =
    match evalOriginalFamilyUse z p (boundaryExpression boundary) with
    | .ok value => .inr value
    | .error failure => .inl (2, ⟨.boundaryRead, failure⟩) := by
  classical
  let J := sourceInventory z p
  let env : Environment J [.law, .scalar] :=
    (neutralField p, contractionValue z p charged, ())
  have chargedSuccess : sourceResult z p .contraction
      (fun i => readOperand (contractionPorts z p charged i) ()) =
      .ok (contractionValue z p charged) := required_charged_native_binding z p charged
  unfold mixedProgram
  erw [successfulStep z p (g := .contraction) (contractionPorts z p charged) _ () _
    chargedSuccess]
  have neutralStep := successfulStep z p (out := .family) (Γ := [.scalar]) (g := .neutralLaw)
    (fun i => Fin.elim0 i)
    (.call .boundaryRead (boundaryPorts z p boundary) (.done (.reference .here)))
    (contractionValue z p charged, ()) (neutralField p) rfl
  refine (congrArg advanceFailure neutralStep).trans ?_
  let args : SourceArgs z p .boundaryRead := fun i =>
    readOperand (boundaryPorts z p boundary i) env
  have raw : sourceResult z p .boundaryRead args =
      evalOriginalFamilyUse z p (boundaryExpression boundary) := rfl
  change advanceFailure (advanceFailure
    (if h : J.Domain .boundaryRead args then Sum.inr (J.output .boundaryRead args h)
    else .inl (0, ⟨.boundaryRead, J.diagnostic .boundaryRead args h⟩))) = _
  cases outcome : evalOriginalFamilyUse z p (boundaryExpression boundary) with
  | ok value =>
    have good : sourceResult z p .boundaryRead args = .ok value := raw.trans outcome
    have domain : J.Domain .boundaryRead args := ⟨value, good⟩
    have output : J.output .boundaryRead args domain = value :=
      Except.ok.inj ((resultValue_readback _ domain).symm.trans good)
    rw [dif_pos domain, output]
    rfl
  | error failure =>
    have bad : sourceResult z p .boundaryRead args = .error failure := raw.trans outcome
    have domain : ¬ J.Domain .boundaryRead args := by
      rintro ⟨value, found⟩
      change sourceResult z p .boundaryRead args = .ok value at found
      rw [bad] at found
      cases found
    have extract {V : Type} (r : Except FamilyFailure V) (h : ¬ ∃ v, r = .ok v)
        (eq : r = .error failure) : resultError r h = failure := by
      cases eq
      rfl
    have diagnostic : J.diagnostic .boundaryRead args domain = failure := extract _ domain bad
    rw [dif_neg domain, diagnostic]
    rfl

/-- The same formed copy supplies every licence and the original positive-energy boundary. -/
theorem formed_copy_mixed_program_realized (entry : SourceEntry y owner)
    (formed : entry.CopyDomain I z p) (E : ℝ) (positive : 0 < E) (i j : I) :
    ∃ used : entry.ChargedDomain I z p,
      let boundary := canonicalBoundaryInput z p i j (commonLength (I := I) p E positive) E
      let program := mixedProgram z p (entry.chargedRequest I z p used) boundary
      Nonempty (programAuthority (sourceInventory z p)
        (sourcePermission z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p))
        program ()) ∧
      evaluateProgram (sourceInventory z p) (out := SourceSort.family) program () =
        .inr (.scalar (fieldBoundaryTrace z p boundary)) := by
  obtain ⟨used⟩ := entry.chargedNonempty I z p formed
  refine ⟨used, ⟨mixedProgramAuthority z p entry formed used _
    (entry.boundaryFormation I z p formed E positive i j)⟩, ?_⟩
  dsimp only
  rw [mixed_program_reads_exact_boundary_or_first_failure, original_B_from_actual_field z p _ positive]

end AASC.SMOriginalLicensedMixed224




#check AASC.SMOriginalLicensedMixed224.mixedProgram
#print axioms AASC.SMOriginalLicensedMixed224.mixedProgram
#check AASC.SMOriginalLicensedMixed224.mixedProgramAuthority
#print axioms AASC.SMOriginalLicensedMixed224.mixedProgramAuthority
#check AASC.SMOriginalLicensedMixed224.mixed_program_reads_exact_boundary_or_first_failure
#print axioms AASC.SMOriginalLicensedMixed224.mixed_program_reads_exact_boundary_or_first_failure
#check AASC.SMOriginalLicensedMixed224.formed_copy_mixed_program_realized
#print axioms AASC.SMOriginalLicensedMixed224.formed_copy_mixed_program_realized
