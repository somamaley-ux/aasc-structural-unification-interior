import SSMOriginalPropagationTransport209

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalFamilyComposition210
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASC.SMOriginalNetworkCoverage AASC.SMOriginalNeutralContextTransport
open SSMOriginalCurrentLawSource

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem runCallSuccess (z : EdgePhases I) (p : OriginalFamilyParameters)
    {out : SourceSort} {Γ : List SourceSort} {g : SourceName I}
    (ports : (i : Fin (sourceInputs g).length) →
      Operand (sourceInventory z p) Γ ((sourceInputs g).get i))
    (next : Program (sourceInventory z p) out (sourceOutput g :: Γ))
    (env : Environment (sourceInventory z p) Γ)
    (v : SourceValue z p (sourceOutput g))
    (h : sourceResult z p g (fun i => readOperand (ports i) env) = .ok v) :
    evaluateProgram (sourceInventory z p) (.call g ports next) env =
      advanceFailure (evaluateProgram (sourceInventory z p) next (v, env)) := by
  classical
  let J := sourceInventory z p
  let args : SourceArgs z p g := fun i => readOperand (ports i) env
  have domain : J.Domain g args := ⟨v, h⟩
  have value : J.output g args domain = v :=
    Except.ok.inj ((resultValue_readback _ domain).symm.trans h)
  change (if dom : J.Domain g args then
    advanceFailure (evaluateProgram J next (J.output g args dom, env))
    else .inl (0, ⟨g, J.diagnostic g args dom⟩)) = _
  rw [dif_pos domain, value]

private theorem runCallFailure (z : EdgePhases I) (p : OriginalFamilyParameters)
    {out : SourceSort} {Γ : List SourceSort} {g : SourceName I}
    (ports : (i : Fin (sourceInputs g).length) →
      Operand (sourceInventory z p) Γ ((sourceInputs g).get i))
    (next : Program (sourceInventory z p) out (sourceOutput g :: Γ))
    (env : Environment (sourceInventory z p) Γ) (f : FamilyFailure)
    (h : sourceResult z p g (fun i => readOperand (ports i) env) = .error f) :
    evaluateProgram (sourceInventory z p) (.call g ports next) env =
      .inl (0, ⟨g, f⟩) := by
  classical
  let J := sourceInventory z p
  let args : SourceArgs z p g := fun i => readOperand (ports i) env
  have bad : ¬ J.Domain g args := by
    rintro ⟨v, ok⟩
    rw [h] at ok
    cases ok
  have errorValue {V : Type} (r : Except FamilyFailure V)
      (hbad : ¬ ∃ v, r = .ok v) (eq : r = .error f) : resultError r hbad = f := by
    cases eq
    rfl
  have diagnostic : J.diagnostic g args bad = f := errorValue _ bad h
  change (if dom : J.Domain g args then
    advanceFailure (evaluateProgram J next (J.output g args dom, env))
    else .inl (0, ⟨g, J.diagnostic g args dom⟩)) = _
  rw [dif_neg bad, diagnostic]

private def composePorts (z : EdgePhases I) (p : OriginalFamilyParameters) :
    (i : Fin (sourceInputs (.compose : SourceName I)).length) →
      Operand (sourceInventory z p) [.family, .family]
        ((sourceInputs (.compose : SourceName I)).get i) :=
  Fin.cases (.reference (.there .here))
    (fun i => Fin.cases (.reference .here) (fun j => Fin.elim0 j) i)

def compositionProgram (z : EdgePhases I) (p : OriginalFamilyParameters)
    (left right : OriginalFamilyUse I) :
    Program (sourceInventory z p) .family [] :=
  .call (.originalUse left) (fun i => Fin.elim0 i)
    (.call (.originalUse right) (fun i => Fin.elim0 i)
      (.call .compose (composePorts z p) (.done (.reference .here))))

theorem original_composition_program_contract (z : EdgePhases I) (p : OriginalFamilyParameters)
    (left right : OriginalFamilyUse I) :
    evaluateProgram (sourceInventory z p) (out := SourceSort.family)
        (compositionProgram z p left right) () =
      match evalOriginalFamilyUse z p left with
      | .error f => .inl (0, ⟨.originalUse left, f⟩)
      | .ok l => match evalOriginalFamilyUse z p right with
        | .error f => .inl (1, ⟨.originalUse right, f⟩)
        | .ok r => match composeFamilyValues l r with
          | .error f => .inl (2, ⟨.compose, f⟩)
          | .ok v => .inr v := by
  unfold compositionProgram
  cases hl : evalOriginalFamilyUse z p left with
  | error f =>
    exact runCallFailure z p (out := .family) (Γ := []) (g := .originalUse left) (fun i => Fin.elim0 i) _ () f hl
  | ok l =>
    erw [runCallSuccess z p (out := .family) (Γ := []) (g := .originalUse left) (fun i => Fin.elim0 i) _ () l hl]
    cases hr : evalOriginalFamilyUse z p right with
    | error f =>
      (erw [runCallFailure z p (out := .family) (Γ := [.family]) (g := .originalUse right) (fun i => Fin.elim0 i) _ (l, ()) f hr]; rfl)
    | ok r =>
      erw [runCallSuccess z p (out := .family) (Γ := [.family]) (g := .originalUse right) (fun i => Fin.elim0 i) _ (l, ()) r hr]
      cases hc : composeFamilyValues l r with
      | error f =>
        erw [runCallFailure z p (out := .family) (Γ := [.family, .family]) (g := .compose) (composePorts z p) _ (r, l, ()) f hc]
        (simp only [hc]; rfl)
      | ok v =>
        erw [runCallSuccess z p (out := .family) (Γ := [.family, .family]) (g := .compose) (composePorts z p) _ (r, l, ()) v hc]
        (simp only [hc]; rfl)

variable (a : Parameters) (s : ℝ) (U : Opens CoordinatePoint) (n : ℕ)

theorem registered_family_composition_reads_original_program
    (law : LocalLaw.LocalLawParameters) (h : History a s U n I)
    (left right : OriginalFamilyUse I) :
    SSMOriginalCurrentLawCanonical.actualAnswers a s U n I law h
      (.original (.old (.original (.family (.compose left right))))) =
      (run a s U n I h.program h.original).map (fun endpoint =>
        let x := endpoint.original
        let p := fixedFamilyParameters a s U n I law x
        match evaluateProgram (sourceInventory x.phases p) (out := SourceSort.family)
            (compositionProgram x.phases p left right) () with
        | .inl (_, ⟨_, f⟩) => .error f
        | .inr v => .ok (reexpressFamilyValue x.basis.familyBasis v)) := by
  change (run a s U n I h.program h.original).map (fun endpoint =>
    sourceFamilyUse a s U n I law endpoint.original (.compose left right)) = _
  cases run a s U n I h.program h.original with
  | none => rfl
  | some endpoint =>
    simp only [Option.map_some, original_composition_program_contract, sourceFamilyUse,
      original_family_coordinate_covariance]
    let x := endpoint.original
    let p := fixedFamilyParameters a s U n I law x
    have flatten :
        evalOriginalFamilyUse x.phases p (.compose left right) =
          (match evalOriginalFamilyUse x.phases p left with
          | .error f => .error f
          | .ok l => match evalOriginalFamilyUse x.phases p right with
            | .error f => .error f
            | .ok r => composeFamilyValues l r) := rfl
    change some (reexpressFamilyResult x.basis.familyBasis
      (evalOriginalFamilyUse x.phases p (.compose left right))) = _
    rw [flatten]
    cases evalOriginalFamilyUse x.phases p left with
    | error f => rfl
    | ok l =>
      cases evalOriginalFamilyUse x.phases p right with
      | error f => rfl
      | ok r => cases hc : composeFamilyValues l r <;> (simp only [hc, reexpressFamilyResult] <;> rfl)

end AASC.SMOriginalFamilyComposition210

#check AASC.SMOriginalFamilyComposition210.compositionProgram
#print axioms AASC.SMOriginalFamilyComposition210.compositionProgram
#check AASC.SMOriginalFamilyComposition210.original_composition_program_contract
#print axioms AASC.SMOriginalFamilyComposition210.original_composition_program_contract
#check AASC.SMOriginalFamilyComposition210.registered_family_composition_reads_original_program
#print axioms AASC.SMOriginalFamilyComposition210.registered_family_composition_reads_original_program
