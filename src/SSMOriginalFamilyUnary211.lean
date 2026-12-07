import SSMOriginalFamilyComposition210

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalFamilyUnary211

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASC.SMOriginalNetworkCoverage AASC.SMOriginalNeutralContextTransport
open AASC.SMOriginalCurrentLicense165
open SSMOriginalCurrentLawSource SSMOriginalReceivingNeutralBasisHistories

variable {I : Type} [Fintype I] [DecidableEq I]

inductive UnaryOperator where
  | adjoint | trace | inverse

def unaryName : UnaryOperator → SourceName I
  | .adjoint => .adjoint
  | .trace => .trace
  | .inverse => .inverse

def unaryExpression : UnaryOperator → OriginalFamilyUse I → OriginalFamilyUse I
  | .adjoint => .adjoint
  | .trace => .trace
  | .inverse => .inverse

def unaryValue (op : UnaryOperator) (x : FamilyValue I) : FamilyResult I :=
  match op with
  | .adjoint => .ok (adjointFamilyValue x)
  | .trace => traceFamilyValue x
  | .inverse => inverseFamilyValue x

private theorem evaluatedCall (z : EdgePhases I) (p : OriginalFamilyParameters)
    {out : SourceSort} {Γ : List SourceSort} {g : SourceName I}
    (ports : (i : Fin (sourceInputs g).length) →
      Operand (sourceInventory z p) Γ ((sourceInputs g).get i))
    (next : Program (sourceInventory z p) out (sourceOutput g :: Γ))
    (env : Environment (sourceInventory z p) Γ) :
    evaluateProgram (sourceInventory z p) (.call g ports next) env =
      match sourceResult z p g (fun i => readOperand (ports i) env) with
      | .error f => .inl (0, ⟨g, f⟩)
      | .ok v => advanceFailure (evaluateProgram (sourceInventory z p) next (v, env)) := by
  classical
  let J := sourceInventory z p
  let args : SourceArgs z p g := fun i => readOperand (ports i) env
  change (if dom : J.Domain g args then
    advanceFailure (evaluateProgram J next (J.output g args dom, env))
    else .inl (0, ⟨g, J.diagnostic g args dom⟩)) =
    (match sourceResult z p g args with
    | .error f => .inl (0, ⟨g, f⟩)
    | .ok v => advanceFailure (evaluateProgram J next (v, env)))
  cases h : sourceResult z p g args with
  | error f =>
    have bad : ¬ J.Domain g args := by
      rintro ⟨v, ok⟩
      change sourceResult z p g args = .ok v at ok
      rw [h] at ok
      cases ok
    have errorValue {V : Type} (r : Except FamilyFailure V)
        (hbad : ¬ ∃ v, r = .ok v) (eq : r = .error f) : resultError r hbad = f := by
      cases eq
      rfl
    have diagnostic : J.diagnostic g args bad = f := errorValue _ bad h
    rw [dif_neg bad, diagnostic]
  | ok v =>
    have domain : J.Domain g args := ⟨v, h⟩
    have value : J.output g args domain = v :=
      Except.ok.inj ((resultValue_readback _ domain).symm.trans h)
    rw [dif_pos domain, value]

private def unaryTail (z : EdgePhases I) (p : OriginalFamilyParameters) :
    UnaryOperator → Program (sourceInventory z p) .family [.family]
  | .adjoint => .call .adjoint (fun i => Fin.cases (.reference .here) (fun j => Fin.elim0 j) i)
      (.done (.reference .here))
  | .trace => .call .trace (fun i => Fin.cases (.reference .here) (fun j => Fin.elim0 j) i)
      (.done (.reference .here))
  | .inverse => .call .inverse (fun i => Fin.cases (.reference .here) (fun j => Fin.elim0 j) i)
      (.done (.reference .here))

def unaryProgram (z : EdgePhases I) (p : OriginalFamilyParameters)
    (op : UnaryOperator) (body : OriginalFamilyUse I) :
    Program (sourceInventory z p) .family [] :=
  .call (.originalUse body) (fun i => Fin.elim0 i) (unaryTail z p op)

private theorem unaryTailContract (z : EdgePhases I) (p : OriginalFamilyParameters)
    (op : UnaryOperator) (x : FamilyValue I) :
    evaluateProgram (sourceInventory z p) (out := SourceSort.family) (unaryTail z p op) (x, ()) =
      match unaryValue op x with
      | .error f => .inl (0, ⟨unaryName op, f⟩)
      | .ok v => .inr v := by
  cases op with
  | adjoint =>
    unfold unaryTail
    erw [evaluatedCall]
    rfl
  | trace =>
    unfold unaryTail
    erw [evaluatedCall]
    have reply : sourceResult z p .trace (fun i =>
        readOperand (J := sourceInventory z p) (Γ := [.family]) (Fin.cases (.reference .here) (fun j => Fin.elim0 j) i)
          (x, ())) = traceFamilyValue x := rfl
    erw [reply]
    simp only [unaryValue, unaryName]
    cases traceFamilyValue x <;> rfl
  | inverse =>
    unfold unaryTail
    erw [evaluatedCall]
    have reply : sourceResult z p .inverse (fun i =>
        readOperand (J := sourceInventory z p) (Γ := [.family]) (Fin.cases (.reference .here) (fun j => Fin.elim0 j) i)
          (x, ())) = inverseFamilyValue x := rfl
    erw [reply]
    simp only [unaryValue, unaryName]
    cases inverseFamilyValue x <;> rfl

theorem original_unary_program_contract (z : EdgePhases I) (p : OriginalFamilyParameters)
    (op : UnaryOperator) (body : OriginalFamilyUse I) :
    evaluateProgram (sourceInventory z p) (out := SourceSort.family)
        (unaryProgram z p op body) () =
      match evalOriginalFamilyUse z p body with
      | .error f => .inl (0, ⟨.originalUse body, f⟩)
      | .ok x => match unaryValue op x with
        | .error f => .inl (1, ⟨unaryName op, f⟩)
        | .ok v => .inr v := by
  unfold unaryProgram
  erw [evaluatedCall]
  simp only [sourceResult]
  cases evalOriginalFamilyUse z p body with
  | error f => rfl
  | ok x =>
    change advanceFailure (evaluateProgram (sourceInventory z p) (out := SourceSort.family)
      (unaryTail z p op) (x, ())) = _
    erw [unaryTailContract z p op x]
    cases hx : unaryValue op x <;> (simp only [hx]; rfl)

private theorem originalUnaryExpression (z : EdgePhases I) (p : OriginalFamilyParameters)
    (op : UnaryOperator) (body : OriginalFamilyUse I) :
    evalOriginalFamilyUse z p (unaryExpression op body) =
      (match evalOriginalFamilyUse z p body with
      | .error f => .error f
      | .ok x => unaryValue op x) := by
  cases op <;> rfl

variable (a : Parameters) (s : ℝ) (U : Opens CoordinatePoint) (n : ℕ)

abbrev UnaryResult (I : Type) [Fintype I] [DecidableEq I] :=
  (ℕ × (Σ _ : SourceName I, FamilyFailure)) ⊕ FamilyValue I

private def nativeUnaryOutcome (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s U n I) (op : UnaryOperator) (body : OriginalFamilyUse I) :
    UnaryResult I :=
  let p := fixedFamilyParameters a s U n I law x
  Sum.map id (reexpressFamilyValue x.basis.familyBasis)
    (evaluateProgram (sourceInventory x.phases p) (out := SourceSort.family)
      (unaryProgram x.phases p op body) ())

def unaryOutcome (law : LocalLaw.LocalLawParameters) (h : History a s U n I)
    (op : UnaryOperator) (body : OriginalFamilyUse I) : Option (UnaryResult I) :=
  (run a s U n I h.program h.original).map (fun endpoint =>
    nativeUnaryOutcome a s U n law endpoint.original op body)

theorem registered_unary_reads_original_program
    (law : LocalLaw.LocalLawParameters) (h : History a s U n I)
    (op : UnaryOperator) (body : OriginalFamilyUse I) :
    SSMOriginalCurrentLawCanonical.actualAnswers a s U n I law h
      (.original (.old (.original (.family (unaryExpression op body))))) =
      (unaryOutcome a s U n law h op body).map (fun result =>
        match result with
        | .inl (_, ⟨_, f⟩) => .error f
        | .inr v => .ok v) := by
  change (run a s U n I h.program h.original).map (fun endpoint =>
    sourceFamilyUse a s U n I law endpoint.original (unaryExpression op body)) = _
  unfold unaryOutcome
  cases run a s U n I h.program h.original with
  | none => rfl
  | some endpoint =>
    simp only [Option.map_some, nativeUnaryOutcome, original_unary_program_contract,
      sourceFamilyUse, original_family_coordinate_covariance, originalUnaryExpression]
    cases evalOriginalFamilyUse endpoint.original.phases
      (fixedFamilyParameters a s U n I law endpoint.original) body with
    | error f => rfl
    | ok x =>
      cases hx : unaryValue op x <;> (simp only [hx, reexpressFamilyResult]; rfl)

theorem original_unary_full_transport
    (law : LocalLaw.LocalLawParameters) (g : FiveUnitaryCoefficientGroup I)
    (h : History a s U n I) (op : UnaryOperator) (body : OriginalFamilyUse I) :
    unaryOutcome a s U n law (changeHistory a s U n I g h) op body =
      (unaryOutcome a s U n law h op body).map
        (Sum.map id (reexpressFamilyValue (actualFiveFamilyHom g))) ∧
    firstFailure a s U n I (changeHistory a s U n I g h).program
        (changeHistory a s U n I g h).original =
      firstFailure a s U n I h.program h.original := by
  constructor
  · unfold unaryOutcome
    change (run a s U n I h.program (changeSource a s U n I g h.original)).map _ = _
    rw [whole_run]
    cases run a s U n I h.program h.original with
    | none => rfl
    | some endpoint =>
      simp only [Option.map_some]
      let x := endpoint.original
      let p := fixedFamilyParameters a s U n I law x
      change some (Sum.map id (reexpressFamilyValue (actualFiveFamilyHom (g * basisFive I x.basis)))
        (evaluateProgram (sourceInventory x.phases p) (out := SourceSort.family)
          (unaryProgram x.phases p op body) ())) =
        some (Sum.map id (reexpressFamilyValue (actualFiveFamilyHom g))
          (Sum.map id (reexpressFamilyValue x.basis.familyBasis)
            (evaluateProgram (sourceInventory x.phases p) (out := SourceSort.family)
              (unaryProgram x.phases p op body) ())))
      cases evaluateProgram (sourceInventory x.phases p) (out := SourceSort.family)
          (unaryProgram x.phases p op body) () with
      | inl f => rfl
      | inr v =>
        have hvalue := reexpress_family_result_composition I g (basisFive I x.basis) (.ok v)
        rw [actual_five_hom_is_retained_basis] at hvalue
        exact congrArg (fun value => some (.inr value : UnaryResult I)) (Except.ok.inj hvalue)
  · change firstFailure a s U n I h.program (changeSource a s U n I g h.original) = _
    rw [actual_exact_original_first_failure,
      actual_exact_original_first_failure a s U n I h.program h.original]
    exact actual_changed_neutral_first_failure a s U n I g h.program h.original.original

end AASC.SMOriginalFamilyUnary211

#check AASC.SMOriginalFamilyUnary211.unaryProgram
#print axioms AASC.SMOriginalFamilyUnary211.unaryProgram
#check AASC.SMOriginalFamilyUnary211.original_unary_program_contract
#print axioms AASC.SMOriginalFamilyUnary211.original_unary_program_contract
#check AASC.SMOriginalFamilyUnary211.unaryOutcome
#print axioms AASC.SMOriginalFamilyUnary211.unaryOutcome
#check AASC.SMOriginalFamilyUnary211.registered_unary_reads_original_program
#print axioms AASC.SMOriginalFamilyUnary211.registered_unary_reads_original_program
#check AASC.SMOriginalFamilyUnary211.original_unary_full_transport
#print axioms AASC.SMOriginalFamilyUnary211.original_unary_full_transport
