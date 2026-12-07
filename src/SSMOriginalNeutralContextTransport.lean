import SSMOriginalNeutralMixedHistory
import SSMOriginalNetworkCoverage
import SSMCurrentMatterAlphabetLaws

/-! CSP-S section6.2/Lemma6.2: whole-source family reindexing is the
constructed all-leg pullback of the SAME original operations and domains.
The gauge/Higgs/vacuum source is fixed. P0 Proposition4.5 supplies the declared
typed repertoire; 626 supplies the finite shared-port program syntax.
The construction below derives its cross-source program law, not a new
evaluator or a supplied whole-context compatibility certificate.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace AASC.SMOriginalNeutralContextTransport

open AASC.SMOriginalTargetInventory AASC.SMOriginalNetworkCoverage
open AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.GradedGauge
open AASC.SMOriginalNeutralCanonicalCore
open AASC.SMOriginalNeutralBoundaryUse
open AASC.SMOriginalNeutralInventory
open AASC.SMOriginalNeutralField

/-- Original CSP source pullback. Error types and declaration identities stay
literal; only the actual typed value legs are re-expressed. -/
def pulledInventory (J : JointInventory) (W : J.CarrierSort → Type)
    (u : (a : J.CarrierSort) → J.Value a ≃ W a) : JointInventory where
  CarrierSort := J.CarrierSort
  Value := W
  Name := J.Name
  arity := J.arity
  input := J.input
  outputSort := J.outputSort
  Domain := fun g ys => J.Domain g (fun i => (u (J.input g i)).symm (ys i))
  output := fun g ys h => u (J.outputSort g)
    (J.output g (fun i => (u (J.input g i)).symm (ys i)) h)
  Error := J.Error
  diagnostic := fun g ys h => J.diagnostic g
    (fun i => (u (J.input g i)).symm (ys i)) h

section ProgramPullback
variable (J : JointInventory) (W : J.CarrierSort → Type)
  (u : (a : J.CarrierSort) → J.Value a ≃ W a)

def pulledVariable {Γ : List J.CarrierSort} {a : J.CarrierSort} :
    Variable J Γ a → Variable (pulledInventory J W u) Γ a
  | .here => .here
  | .there v => .there (pulledVariable v)

def pulledOperand {Γ : List J.CarrierSort} {a : J.CarrierSort} :
    Operand J Γ a → Operand (pulledInventory J W u) Γ a
  | .reference v => .reference (pulledVariable J W u v)
  | .fixed x => .fixed (u a x)

def pulledEnvironment : {Γ : List J.CarrierSort} →
    Environment J Γ → Environment (pulledInventory J W u) Γ
  | [], _ => ()
  | a :: _, e => (u a e.1, pulledEnvironment e.2)

theorem pulled_variable_read {Γ : List J.CarrierSort} {a : J.CarrierSort}
    (v : Variable J Γ a) : ∀ e : Environment J Γ,
    readVariable (pulledVariable J W u v) (pulledEnvironment J W u e) =
      u a (readVariable v e) := by
  induction v with
  | here => intro e; rfl
  | there v ih => intro e; exact ih e.2

theorem pulled_operand_read {Γ : List J.CarrierSort} {a : J.CarrierSort}
    (v : Operand J Γ a) (e : Environment J Γ) :
    readOperand (pulledOperand J W u v) (pulledEnvironment J W u e) =
      u a (readOperand v e) := by
  cases v with
  | reference v => exact pulled_variable_read J W u v e
  | fixed x => rfl

def pulledProgram {out : J.CarrierSort} : {Γ : List J.CarrierSort} →
    Program J out Γ → Program (pulledInventory J W u) out Γ
  | _, .done operand => .done (pulledOperand J W u operand)
  | _, .call g ports next => .call g
      (fun i => pulledOperand J W u (ports i)) (pulledProgram next)

def pulledResult {out : J.CarrierSort} : ProgramResult J out →
    ProgramResult (pulledInventory J W u) out
  | .inl failure => .inl failure
  | .inr value => .inr (u out value)

theorem pulled_advance {out : J.CarrierSort} (r : ProgramResult J out) :
    advanceFailure (pulledResult J W u r) =
      pulledResult J W u (advanceFailure r) := by
  cases r <;> rfl

/-- Actual source/result and first-undefined-vertex transport for EVERY
626 program, including shared references and native domain branches and full original domains. -/
theorem pulled_program_evaluation {out : J.CarrierSort} {Γ : List J.CarrierSort}
    (program : Program J out Γ) : ∀ e : Environment J Γ,
    evaluateProgram (pulledInventory J W u) (pulledProgram J W u program)
      (pulledEnvironment J W u e) =
        pulledResult J W u (evaluateProgram J program e) := by
  induction program with
  | done operand =>
    intro e
    exact congrArg Sum.inr (pulled_operand_read J W u operand e)
  | call g ports next ih =>
    intro e
    let args := fun i => readOperand (ports i) e
    have ha : (fun i => (u (J.input g i)).symm
        (readOperand (pulledOperand J W u (ports i)) (pulledEnvironment J W u e))) = args := by
      funext i
      rw [pulled_operand_read, Equiv.symm_apply_apply]
    change (if h : J.Domain g (fun i => (u (J.input g i)).symm
        (readOperand (pulledOperand J W u (ports i)) (pulledEnvironment J W u e))) then
      advanceFailure (evaluateProgram (pulledInventory J W u) (pulledProgram J W u next)
        (u (J.outputSort g) (J.output g _ h), pulledEnvironment J W u e))
      else .inl (0, ⟨g, J.diagnostic g _ h⟩)) =
      pulledResult J W u (if h : J.Domain g args then
        advanceFailure (evaluateProgram J next (J.output g args h, e))
        else .inl (0, ⟨g, J.diagnostic g args h⟩))
    rw [ha]
    by_cases h : J.Domain g args
    · rw [dif_pos h, dif_pos h]
      have hn := ih (J.output g args h, e)
      change evaluateProgram (pulledInventory J W u) (pulledProgram J W u next)
        (u (J.outputSort g) (J.output g args h), pulledEnvironment J W u e) = _ at hn
      rw [hn]
      exact pulled_advance J W u _
    · rw [dif_neg h, dif_neg h]
      rfl

theorem pulled_program_failure_exact {out : J.CarrierSort} {Γ : List J.CarrierSort}
    (program : Program J out Γ) (e : Environment J Γ) (failure : Failure J) :
    evaluateProgram (pulledInventory J W u) (pulledProgram J W u program)
      (pulledEnvironment J W u e) = .inl failure ↔
        evaluateProgram J program e = .inl failure := by
  rw [pulled_program_evaluation]
  cases h : evaluateProgram J program e <;> simp [pulledResult]

end ProgramPullback

/-- Actual permission receipts along the evaluated prefix. A licensed native
failure stops this prefix; missing permission is not assigned an error code. -/
def programAuthority (J : JointInventory)
    (Permit : (g : J.Name) → ((i : Fin (J.arity g)) → J.Value (J.input g i)) → Type)
    {out : J.CarrierSort} : {Γ : List J.CarrierSort} →
    Program J out Γ → Environment J Γ → Type
  | _, .done _, _ => Unit
  | _, .call g ports next, e =>
    let args := fun i => readOperand (ports i) e
    Permit g args × (if h : J.Domain g args then
      programAuthority J Permit next (J.output g args h, e) else Unit)

theorem generated_authority_transport (J : JointInventory) (W : J.CarrierSort → Type)
    (u : (a : J.CarrierSort) → J.Value a ≃ W a)
    (Permit : (g : J.Name) → ((i : Fin (J.arity g)) → J.Value (J.input g i)) → Type)
    {out : J.CarrierSort} {Γ : List J.CarrierSort} (program : Program J out Γ) :
    ∀ e : Environment J Γ,
    programAuthority (pulledInventory J W u)
      (fun g ys => Permit g (fun i => (u (J.input g i)).symm (ys i)))
      (pulledProgram J W u program) (pulledEnvironment J W u e) =
      programAuthority J Permit program e := by
  induction program with
  | done operand => intro e; rfl
  | call g ports next ih =>
    intro e
    let args := fun i => readOperand (ports i) e
    have ha : (fun i => (u (J.input g i)).symm
        (readOperand (pulledOperand J W u (ports i)) (pulledEnvironment J W u e))) = args := by
      funext i
      rw [pulled_operand_read, Equiv.symm_apply_apply]
    change (Permit g _ × (if h : J.Domain g _ then
      programAuthority (pulledInventory J W u)
        (fun k ys => Permit k (fun i => (u (J.input k i)).symm (ys i)))
        (pulledProgram J W u next)
        (u (J.outputSort g) (J.output g _ h), pulledEnvironment J W u e)
      else Unit)) = (Permit g args × (if h : J.Domain g args then
        programAuthority J Permit next (J.output g args h, e) else Unit))
    rw [ha]
    by_cases h : J.Domain g args
    · rw [dif_pos h, dif_pos h]
      exact congrArg (fun R : Type => Permit g args × R) (ih (J.output g args h, e))
    · rw [dif_neg h, dif_neg h]

-- Concrete original repertoire. This file is combined with the retained
-- cross-inventory proof before source review; no separate helper acceptance.
section NativeSource
open AASCKleinGordon.StructuralSM.InvariantTrilinears
open AASCKleinGordon.StructuralSM.ActualGauge
open AASCKleinGordon.StructuralSM.CurrentMatter

variable {I T : Type} [Fintype I] [DecidableEq I]

inductive SourceSort where
  | family | scalar | fields | higgs | law | odd | coefficient | background | mass | boundary

abbrev SourceValue (z : EdgePhases I) (p : OriginalFamilyParameters) : SourceSort → Type
  | .family => FamilyValue I
  | .scalar => ℂ
  | .fields => ActualFieldTuple I
  | .higgs => Doublet × WeakDual
  | .law => ChargedSM.LawAlgebra I
  | .odd => GradedGauge.OddIndex I →₀ ChargedSM.EvenPolynomial
  | .coefficient => ChargedSM.EvenPolynomial
  | .background => ExteriorAlgebra ℂ (GradedGauge.OddIndex I →₀ ℂ)
  | .mass => Matrix I I ℂ
  | .boundary => BoundaryInput (canonicalSource z p)

/-- Every name denotes the actual original operation below, never a supplied
callback. Parameters name the SAME source declaration, not a new T-packet. -/
inductive SourceName (I : Type) [Fintype I] [DecidableEq I] where
  | originalUse (e : OriginalFamilyUse I)
  | compose | adjoint | trace | inverse
  | traceScalar | scalarFamily | scalarInverse
  | fieldAction (g : SMGroup)
  | higgsAction (g : SMGroup)
  | contraction
  | chargedLaw | neutralLaw
  | lawAdd | lawMul | lawHc | lawProjection | lawAction (g : SMGroup)
  | oddInsertion | coefficientInsertion
  | backgroundEvaluation
  | massProbe (i j : I)
  | massFlow (length energy : ℝ)
  | massFamily (s t : FamilySpace)
  | boundaryRead
  | scalarMul | scalarAdd | scalarStar
  | complexCoefficient | lawSmul | fieldAdd | fieldSmul

abbrev sourceInputs : SourceName I → List SourceSort
  | .originalUse _ | .chargedLaw | .neutralLaw => []
  | .compose => [.family, .family]
  | .adjoint | .trace | .inverse | .traceScalar => [.family]
  | .scalarFamily | .scalarInverse | .complexCoefficient => [.scalar]
  | .fieldAction _ => [.fields]
  | .higgsAction _ => [.higgs]
  | .contraction => [.higgs, .fields, .fields]
  | .lawAdd | .lawMul => [.law, .law]
  | .lawHc | .lawProjection | .lawAction _ | .backgroundEvaluation => [.law]
  | .oddInsertion => [.odd]
  | .coefficientInsertion => [.coefficient]
  | .massProbe _ _ => [.background]
  | .massFlow _ _ | .massFamily _ _ => [.mass]
  | .boundaryRead => [.boundary]
  | .scalarMul | .scalarAdd => [.scalar, .scalar]
  | .scalarStar => [.scalar]
  | .lawSmul => [.scalar, .law]
  | .fieldAdd => [.fields, .fields]
  | .fieldSmul => [.scalar, .fields]

abbrev sourceOutput : SourceName I → SourceSort
  | .originalUse _ | .compose | .adjoint | .trace | .inverse
      | .massFamily _ _ | .boundaryRead | .scalarFamily => .family
  | .fieldAction _ | .fieldAdd | .fieldSmul => .fields
  | .higgsAction _ => .higgs
  | .contraction | .massProbe _ _ | .scalarMul | .scalarAdd | .scalarStar
      | .traceScalar | .scalarInverse => .scalar
  | .complexCoefficient => .coefficient
  | .backgroundEvaluation => .background
  | .massFlow _ _ => .mass
  | _ => .law

abbrev SourceArgs (z : EdgePhases I) (p : OriginalFamilyParameters) (g : SourceName I) :=
  (i : Fin (sourceInputs g).length) → SourceValue z p ((sourceInputs g).get i)

/-- Literal original functional results. No unavailable permission is fed to
this function, and no native error is disguised as a successful value. -/
def sourceResult (z : EdgePhases I) (p : OriginalFamilyParameters) :
    (g : SourceName I) → SourceArgs z p g → Except FamilyFailure (SourceValue z p (sourceOutput g))
  | .originalUse e, _ => evalOriginalFamilyUse z p e
  | .compose, a => composeFamilyValues (a 0) (a 1)
  | .adjoint, a => .ok (adjointFamilyValue (a 0))
  | .trace, a => traceFamilyValue (a 0)
  | .inverse, a => inverseFamilyValue (a 0)
  | .traceScalar, a => match a 0 with
    | .arrow s t M => if s = t then .ok M.trace else .error .expectedEndomorphism
    | .scalar _ => .error .expectedArrow
  | .scalarFamily, a => .ok (.scalar (a 0))
  | .scalarInverse, a => if (fun x : ℂ => IsUnit x) (a 0) then .ok ((fun x : ℂ => Ring.inverse x) (a 0))
      else .error .noninvertible
  | .fieldAction g, a => .ok (actualFieldRepresentation I g (a 0))
  | .higgsAction g, a => .ok (smHiggs g (a 0).1, actualConjugateHiggs g (a 0).2)
  | .contraction, a => .ok (fullFamilyContraction I (chargedParameters z) (a 0) (a 1) (a 2))
  | .chargedLaw, _ => .ok (ChargedSM.chargedOperation I (chargedParameters z))
  | .neutralLaw, _ => .ok (neutralField p)
  | .lawAdd, a => .ok ((fun x y : ChargedSM.LawAlgebra I => x + y) (a 0) (a 1))
  | .lawMul, a => .ok ((fun x y : ChargedSM.LawAlgebra I => x * y) (a 0) (a 1))
  | .lawHc, a => .ok (actualRetainedHc I (a 0))
  | .lawProjection, a => .ok (originalOddProjection I (a 0))
  | .lawAction g, a => .ok (actualRetainedLawAction I g (a 0))
  | .oddInsertion, a => .ok (ExteriorAlgebra.ι ChargedSM.EvenPolynomial (a 0))
  | .coefficientInsertion, a => .ok (algebraMap ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra I) (a 0))
  | .backgroundEvaluation, a => .ok (originalHiggsBackgroundEvaluation I p.vacuum (a 0))
  | .massProbe i j, a => .ok (neutralMassProbe I i j (a 0))
  | .massFlow L E, a => if 0 < E then .ok (neutralMassSourceFlow (a 0) L E)
      else .error .parameterDomain
  | .massFamily s t, a => .ok (.arrow s t (a 0))
  | .boundaryRead, a => evalOriginalFamilyUse z p (boundaryExpression (a 0))
  | .scalarMul, a => .ok ((fun x y : ℂ => x * y) (a 0) (a 1))
  | .scalarAdd, a => .ok ((fun x y : ℂ => x + y) (a 0) (a 1))
  | .scalarStar, a => .ok (star (a 0))
  | .complexCoefficient, a => .ok (algebraMap ℂ ChargedSM.EvenPolynomial (a 0))
  | .lawSmul, a => .ok ((fun (c : ℂ) (x : ChargedSM.LawAlgebra I) => c • x) (a 0) (a 1))
  | .fieldAdd, a => .ok ((fun x y : ActualFieldTuple I => x + y) (a 0) (a 1))
  | .fieldSmul, a => .ok ((fun (c : ℂ) (x : ActualFieldTuple I) => c • x) (a 0) (a 1))

def resultValue {A : Type} (r : Except FamilyFailure A) (h : ∃ x, r = .ok x) : A :=
  Classical.choose h

theorem resultValue_readback {A : Type} (r : Except FamilyFailure A)
    (h : ∃ x, r = .ok x) : r = .ok (resultValue r h) := Classical.choose_spec h

def resultError {A : Type} (r : Except FamilyFailure A) (h : ¬ ∃ x, r = .ok x) : FamilyFailure :=
  match r with
  | .error e => e
  | .ok x => False.elim (h ⟨x, rfl⟩)

def sourceInventory (z : EdgePhases I) (p : OriginalFamilyParameters) : JointInventory where
  CarrierSort := SourceSort
  Value := SourceValue z p
  Name := SourceName I
  arity g := (sourceInputs g).length
  input g := (sourceInputs g).get
  outputSort := sourceOutput
  Domain g a := ∃ x, sourceResult z p g a = .ok x
  output g a := resultValue (sourceResult z p g a)
  Error _ := FamilyFailure
  diagnostic g a := resultError (sourceResult z p g a)

/-- The scalar-valued trace is the checked original trace with its existing
native errors, not a new universal classifier for unavailable operations. -/
theorem trace_scalar_binding (z : EdgePhases I) (p : OriginalFamilyParameters)
    (value : FamilyValue I) :
    (sourceResult z p .traceScalar (Fin.cases value (fun i => Fin.elim0 i))).map FamilyValue.scalar =
      traceFamilyValue value := by
  cases value with
  | arrow s t M =>
    by_cases h : s = t <;> simp [sourceResult, traceFamilyValue, h, Except.map]
  | scalar c => rfl

def matrixMark (mark : T ≃ I) : Matrix I I ℂ ≃ Matrix T T ℂ where
  toFun M i j := M (mark i) (mark j)
  invFun M i j := M (mark.symm i) (mark.symm j)
  left_inv := by intro M; funext i j; simp
  right_inv := by intro M; funext i j; simp

def familyMark (mark : T ≃ I) : FamilyValue I ≃ FamilyValue T where
  toFun
    | .arrow s t M => .arrow s t (matrixMark mark M)
    | .scalar c => .scalar c
  invFun
    | .arrow s t M => .arrow s t ((matrixMark mark).symm M)
    | .scalar c => .scalar c
  left_inv := by intro x; cases x <;> simp
  right_inv := by intro x; cases x <;> simp

def fieldsMark (mark : T ≃ I) : ActualFieldTuple I ≃ ActualFieldTuple T where
  toFun a := (fun (i,s) => a.1 (mark i,s), fun (i,s) => a.2.1 (mark i,s),
    fun (i,s) => a.2.2.1 (mark i,s), fun (i,s) => a.2.2.2.1 (mark i,s),
    fun (i,s) => a.2.2.2.2 (mark i,s))
  invFun a := (fun (i,s) => a.1 (mark.symm i,s), fun (i,s) => a.2.1 (mark.symm i,s),
    fun (i,s) => a.2.2.1 (mark.symm i,s), fun (i,s) => a.2.2.2.1 (mark.symm i,s),
    fun (i,s) => a.2.2.2.2 (mark.symm i,s))
  left_inv := by intro a; simp
  right_inv := by intro a; simp

def backgroundMark (mark : T ≃ I) :
    ExteriorAlgebra ℂ (GradedGauge.OddIndex T →₀ ℂ) ≃ₐ[ℂ] ExteriorAlgebra ℂ (GradedGauge.OddIndex I →₀ ℂ) :=
  let e : (GradedGauge.OddIndex T →₀ ℂ) ≃ₗ[ℂ] (GradedGauge.OddIndex I →₀ ℂ) :=
    Finsupp.domLCongr (nativeOddAlphabetEquiv mark)
  AlgEquiv.ofAlgHom (ExteriorAlgebra.map e.toLinearMap)
    (ExteriorAlgebra.map e.symm.toLinearMap)
    (by apply ExteriorAlgebra.hom_ext; ext x; simp)
    (by apply ExteriorAlgebra.hom_ext; ext x; simp)

/-- q is the SAME physical request with all original source witnesses. It is
not regenerated on an arbitrary T-packet. Its computed matrix legs are mapped
by matrixMark/familyMark; source authority is not created by this definition. -/
abbrev markedValue (z : EdgePhases I) (p : OriginalFamilyParameters) : SourceSort → Type
  | .family => FamilyValue T
  | .scalar => ℂ
  | .fields => ActualFieldTuple T
  | .higgs => Doublet × WeakDual
  | .law => ChargedSM.LawAlgebra T
  | .odd => GradedGauge.OddIndex T →₀ ChargedSM.EvenPolynomial
  | .coefficient => ChargedSM.EvenPolynomial
  | .background => ExteriorAlgebra ℂ (GradedGauge.OddIndex T →₀ ℂ)
  | .mass => Matrix T T ℂ
  | .boundary => BoundaryInput (canonicalSource z p)

def sourceMark (z : EdgePhases I) (p : OriginalFamilyParameters) (mark : T ≃ I) :
    (a : SourceSort) → SourceValue z p a ≃ markedValue (T := T) z p a
  | .family => familyMark mark
  | .scalar => Equiv.refl _
  | .fields => fieldsMark mark
  | .higgs => Equiv.refl _
  | .law => (alphabetFieldEquiv mark).toEquiv.symm
  | .odd => (alphabetLinear mark).toEquiv.symm
  | .coefficient => Equiv.refl _
  | .background => (backgroundMark mark).toEquiv.symm
  | .mass => matrixMark mark
  | .boundary => Equiv.refl _

def markedInventory (z : EdgePhases I) (p : OriginalFamilyParameters) (mark : T ≃ I) :=
  pulledInventory (sourceInventory z p) (markedValue (T := T) z p) (sourceMark z p mark)

/-- The actual CSP all-leg native result. This computes sourceResult (with
its real partial operations) before reexpressing its successful value only. -/
def markedPrimitiveResult (z : EdgePhases I) (p : OriginalFamilyParameters) (mark : T ≃ I)
    (g : SourceName I) (xs : SourceArgs z p g) :
    Except FamilyFailure (markedValue (T := T) z p (sourceOutput g)) :=
  (sourceResult z p g xs).map (sourceMark z p mark (sourceOutput g))

theorem marked_primitive_domain_exact (z : EdgePhases I) (p : OriginalFamilyParameters)
    (mark : T ≃ I) (g : SourceName I) (xs : SourceArgs z p g) :
    (markedInventory z p mark).Domain g
      (fun i => sourceMark z p mark ((sourceInputs g).get i) (xs i)) ↔
        ∃ value, sourceResult z p g xs = .ok value := by
  change (∃ value, sourceResult z p g
    (fun i => (sourceMark z p mark ((sourceInputs g).get i)).symm (sourceMark z p mark ((sourceInputs g).get i) (xs i))) = .ok value) ↔ _
  simp only [Equiv.symm_apply_apply]

theorem marked_primitive_readback (z : EdgePhases I) (p : OriginalFamilyParameters)
    (mark : T ≃ I) (g : SourceName I) (xs : SourceArgs z p g)
    (h : ∃ value, sourceResult z p g xs = .ok value) :
    (sourceMark z p mark (sourceOutput g)).symm
      ((markedInventory z p mark).output g
        (fun i => sourceMark z p mark ((sourceInputs g).get i) (xs i))
        ((marked_primitive_domain_exact z p mark g xs).mpr h)) =
      resultValue (sourceResult z p g xs) h := by
  change (sourceMark z p mark (sourceOutput g)).symm (sourceMark z p mark (sourceOutput g)
    (resultValue (sourceResult z p g
      (fun i => (sourceMark z p mark ((sourceInputs g).get i)).symm (sourceMark z p mark ((sourceInputs g).get i) (xs i)))) _)) = _
  simp only [Equiv.symm_apply_apply]

theorem marked_primitive_diagnostic_exact (z : EdgePhases I) (p : OriginalFamilyParameters)
    (mark : T ≃ I) (g : SourceName I) (xs : SourceArgs z p g)
    (h : ¬ ∃ value, sourceResult z p g xs = .ok value) :
    (markedInventory z p mark).diagnostic g
      (fun i => sourceMark z p mark ((sourceInputs g).get i) (xs i))
      (fun d => h ((marked_primitive_domain_exact z p mark g xs).mp d)) =
      resultError (sourceResult z p g xs) h := by
  change resultError (sourceResult z p g
    (fun i => (sourceMark z p mark ((sourceInputs g).get i)).symm (sourceMark z p mark ((sourceInputs g).get i) (xs i)))) _ = _
  simp only [Equiv.symm_apply_apply]

theorem marked_primitive_result_exact (z : EdgePhases I) (p : OriginalFamilyParameters)
    (mark : T ≃ I) (g : SourceName I) (xs : SourceArgs z p g) :
    (if h : (markedInventory z p mark).Domain g
        (fun i => sourceMark z p mark ((sourceInputs g).get i) (xs i)) then
      .ok ((markedInventory z p mark).output g
        (fun i => sourceMark z p mark ((sourceInputs g).get i) (xs i)) h)
    else .error ((markedInventory z p mark).diagnostic g
        (fun i => sourceMark z p mark ((sourceInputs g).get i) (xs i)) h)) =
      markedPrimitiveResult z p mark g xs := by
  cases hr : sourceResult z p g xs with
  | error f =>
    have hn : ¬ ∃ value, sourceResult z p g xs = .ok value := by simp [hr]
    rw [dif_neg (fun h => hn ((marked_primitive_domain_exact z p mark g xs).mp h))]
    rw [marked_primitive_diagnostic_exact]
    have he : ∀ (r : Except FamilyFailure (SourceValue z p (sourceOutput g)))
        (h : ¬ ∃ value, r = .ok value), r = .error f → resultError r h = f := by
      intro r h eq
      cases r with
      | error k => cases Except.error.inj eq; rfl
      | ok value => exact False.elim (h ⟨value, rfl⟩)
    rw [he _ hn hr]
    simp only [markedPrimitiveResult, hr, Except.map]
  | ok value =>
    have hs : ∃ value, sourceResult z p g xs = .ok value := ⟨value, hr⟩
    rw [dif_pos ((marked_primitive_domain_exact z p mark g xs).mpr hs)]
    simp only [markedPrimitiveResult, hr, Except.map]
    apply congrArg Except.ok
    apply (sourceMark z p mark (sourceOutput g)).symm.injective
    rw [marked_primitive_readback z p mark g xs hs, Equiv.symm_apply_apply]
    exact Except.ok.inj ((resultValue_readback _ hs).symm.trans hr)

omit [DecidableEq I] in
theorem full_contraction_reindex [Fintype T] (mark : T ≃ I) (Y : ChargedSM.YukawaParameters I)
    (H : Doublet × WeakDual) (x y : ActualFieldTuple I) :
    fullFamilyContraction T (pullbackYukawa mark Y) H
      (fieldsMark mark x) (fieldsMark mark y) = fullFamilyContraction I Y H x y := by
  let f : I → I → ℂ := fun i j => ∑ s : Fin 2, ∑ t : Fin 2, ChargedSM.epsilon s t *
    (Y.up i j * fullUp H.1 (y.2.2.1 (j,t)) (x.1 (i,s)) +
     Y.down i j * fullDown H.2 (y.2.2.2.1 (j,t)) (x.1 (i,s)) +
     Y.chargedLepton i j * (H.2 (x.2.1 (i,s)) * y.2.2.2.2 (j,t)))
  change (∑ i : T, ∑ j : T, f (mark i) (mark j)) = ∑ i : I, ∑ j : I, f i j
  calc
    _ = ∑ i : T, ∑ j : I, f (mark i) j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp mark (fun j : I => f (mark i) j)
    _ = _ := Equiv.sum_comp mark (fun i : I => ∑ j : I, f i j)

omit [Fintype I] [DecidableEq I] in
theorem actual_field_gauge_reindex (mark : T ≃ I) (g : SMGroup) (x : ActualFieldTuple I) :
    fieldsMark mark (actualFieldRepresentation I g x) =
      actualFieldRepresentation T g (fieldsMark mark x) := rfl

omit [Fintype I] [DecidableEq I] in
theorem actual_hc_reindex (mark : T ≃ I) (x : ChargedSM.LawAlgebra I) :
    (alphabetFieldEquiv mark).symm (actualRetainedHc I x) =
      actualRetainedHc T ((alphabetFieldEquiv mark).symm x) := by
  apply (alphabetFieldEquiv mark).injective
  rw [AlgEquiv.apply_symm_apply, actual_alphabet_hc_square, AlgEquiv.apply_symm_apply]

/-- The mass port is the WHOLE matrix recovered by every original detector,
not a freely chosen new physical mass. It is an actual fixed original operand
for massFlow and massFamily, under the same source permission as670. -/
def originalMassOperand (z : EdgePhases I) (p : OriginalFamilyParameters)
    {Γ : List SourceSort} : Operand (sourceInventory z p) Γ .mass :=
  .fixed (recoveredMass z p)

theorem marked_mass_port_detector_readback (z : EdgePhases I) (p : OriginalFamilyParameters)
    (mark : T ≃ I) (i j : T) :
    sourceMark z p mark .mass (recoveredMass z p) i j =
      neutralMassProbe I (mark i) (mark j) (fieldBackground p) := by
  change recoveredMass z p (mark i) (mark j) = _
  rw [entire_mass_recovered, actual_background_mass]
  exact (neutral_majorana_symmetric_mass_probe I _
    (generated_neutral_mass_symmetric I p.massScale) (mark i) (mark j)).symm

theorem actual_mass_flow_and_B_readback (z : EdgePhases I) (p : OriginalFamilyParameters)
    (q : BoundaryInput (canonicalSource z p)) (hE : 0 < q.energy) :
    neutralMassSourceFlow (recoveredMass z p) q.length q.energy =
      neutralFlow (boundaryTime p.massScale q.length q.energy) ∧
    evalOriginalFamilyUse z p (boundaryExpression q) = .ok (.scalar
      ((q.detectionEndpoint.projector *
        neutralMassSourceFlow (recoveredMass z p) q.length q.energy *
        q.preparationEndpoint.projector *
        star (neutralMassSourceFlow (recoveredMass z p) q.length q.energy)).trace)) :=
  ⟨detector_generated_flow z p q.length q.energy, original_B_from_actual_field z p q hE⟩

/-- Full finite typed-source contexts over the concrete mixed repertoire.
All literal failures retain both the exact declaration and first-failure index. -/
theorem concrete_generated_context_transport (z : EdgePhases I) (p : OriginalFamilyParameters)
    (mark : T ≃ I) {out : SourceSort} {Γ : List SourceSort}
    (program : Program (sourceInventory z p) out Γ) (e : Environment (sourceInventory z p) Γ) :
    evaluateProgram (markedInventory z p mark)
      (pulledProgram (sourceInventory z p) _ (sourceMark z p mark) program)
      (pulledEnvironment (sourceInventory z p) _ (sourceMark z p mark) e) =
      pulledResult (sourceInventory z p) _ (sourceMark z p mark)
        (evaluateProgram (sourceInventory z p) program e) :=
  pulled_program_evaluation (sourceInventory z p) _ (sourceMark z p mark) program e

theorem concrete_generated_failure_exact (z : EdgePhases I) (p : OriginalFamilyParameters)
    (mark : T ≃ I) {out : SourceSort} {Γ : List SourceSort}
    (program : Program (sourceInventory z p) out Γ) (e : Environment (sourceInventory z p) Γ)
    (failure : Failure (sourceInventory z p)) :
    evaluateProgram (markedInventory z p mark)
      (pulledProgram (sourceInventory z p) _ (sourceMark z p mark) program)
      (pulledEnvironment (sourceInventory z p) _ (sourceMark z p mark) e) = .inl failure ↔
      evaluateProgram (sourceInventory z p) program e = .inl failure :=
  pulled_program_failure_exact (sourceInventory z p) _ (sourceMark z p mark) program e failure

/-- The original permission to attempt a particular primitive. This is NOT
its computational domain, success, or a source-authority existence theorem. -/
def markedPermission (z : EdgePhases I) (p : OriginalFamilyParameters) (mark : T ≃ I)
    (Permit : (g : SourceName I) → SourceArgs z p g → Type)
    (g : SourceName I)
    (ys : (i : Fin (sourceInputs g).length) → markedValue (T := T) z p ((sourceInputs g).get i)) : Type :=
  Permit g (fun i => (sourceMark z p mark ((sourceInputs g).get i)).symm (ys i))

theorem actual_primitive_permission_transport (z : EdgePhases I) (p : OriginalFamilyParameters)
    (mark : T ≃ I) (Permit : (g : SourceName I) → SourceArgs z p g → Type)
    (g : SourceName I) (xs : SourceArgs z p g) :
    markedPermission z p mark Permit g
      (fun i => sourceMark z p mark ((sourceInputs g).get i) (xs i)) = Permit g xs := by
  unfold markedPermission
  congr 1
  funext i
  exact Equiv.symm_apply_apply _ _

theorem concrete_generated_authority_transport (z : EdgePhases I)
    (p : OriginalFamilyParameters) (mark : T ≃ I)
    (Permit : (g : SourceName I) → SourceArgs z p g → Type)
    {out : SourceSort} {Γ : List SourceSort} (program : Program (sourceInventory z p) out Γ)
    (e : Environment (sourceInventory z p) Γ) :
    programAuthority (markedInventory z p mark) (markedPermission z p mark Permit)
      (pulledProgram (sourceInventory z p) _ (sourceMark z p mark) program)
      (pulledEnvironment (sourceInventory z p) _ (sourceMark z p mark) e) =
      programAuthority (sourceInventory z p) Permit program e :=
  generated_authority_transport (sourceInventory z p) _ (sourceMark z p mark) Permit program e

open AASC.SMOriginalNeutralMixedHistory AASC.SMOriginalNeutralBoundaryRecord

def markedFamilyResult (mark : T ≃ I) : FamilyResult I → FamilyResult T
  | .error f => .error f
  | .ok value => .ok (familyMark mark value)

/-- A readout view, not a replacement source or a new physical licence. The
source event remains paired with it below, preserving all original witnesses. -/
inductive EventReadout (T : Type) where
  | matrix (result : FamilyResult T)
  | charged (value : ℂ)
  | field (law : ChargedSM.LawAlgebra T) (mass : Matrix T T ℂ)

def markedEventReadout (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p) (mark : T ≃ I) : Event z p a → EventReadout T
  | .legacy e => .matrix (markedFamilyResult mark e.outcome)
  | .matrix _ _ outcome => .matrix (markedFamilyResult mark outcome)
  | .charged e => .charged e.value
  | .field e => .field ((alphabetFieldEquiv mark).symm e.law) (matrixMark mark e.mass)
  | .boundary _ record => .matrix (markedFamilyResult mark record.status)

def markedEntries (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p) (mark : T ≃ I) (history : History z p a) :=
  (entries z p a history).map (fun e => (e, markedEventReadout z p a mark e))

/-- Reevaluate the same primitive request before mapping its result. The
receipt keeps the whole original q/Auth and prefix, including failed standing. -/
def markedCall (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p) (mark : T ≃ I)
    (before : OriginalFamilyHistory z p) (call : NativeCall z p a) :
    Event z p a × EventReadout T :=
  match call with
  | .matrix e permission =>
    (.matrix e permission (evalOriginalFamilyUse z p e),
      .matrix (markedFamilyResult mark (evalOriginalFamilyUse z p e)))
  | .charged q permission =>
    (.charged (evaluateContraction z p q permission), .charged (contractionValue z p q))
  | .field permission =>
    (.field (evaluateField z p permission),
      .field ((alphabetFieldEquiv mark).symm (neutralField p))
        (matrixMark mark (recoveredMass z p)))
  | .boundary q permission =>
    (.boundary q (nativeRecord z p before q permission),
      .matrix (markedFamilyResult mark (evalOriginalFamilyUse z p (boundaryExpression q))))

theorem marked_call_receipt_exact (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p) (mark : T ≃ I)
    (before : OriginalFamilyHistory z p) (call : NativeCall z p a) :
    markedCall z p a mark before call =
      (evaluateCall z p a before call,
        markedEventReadout z p a mark (evaluateCall z p a before call)) := by
  cases call <;> rfl

/-- These views are the results of the SAME concrete mixed-inventory calls.
No physical source operation or claimed matching equation is received here. -/
theorem marked_receipt_primitive_binding (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p) (mark : T ≃ I)
    (before : OriginalFamilyHistory z p) (call : NativeCall z p a) :
    match call with
    | .matrix e _ => (markedCall z p a mark before call).2 = .matrix
        (markedPrimitiveResult z p mark (.originalUse e) (fun i => Fin.elim0 i))
    | .charged q _ => markedPrimitiveResult z p mark .contraction
        (Fin.cases q.higgs (Fin.cases (fieldCoordinates z p q.left)
          (Fin.cases (fieldCoordinates z p q.right) (fun i => Fin.elim0 i)))) =
          .ok (contractionValue z p q)
    | .field _ => markedPrimitiveResult z p mark .neutralLaw (fun i => Fin.elim0 i) =
        .ok ((alphabetFieldEquiv mark).symm (neutralField p)) ∧
        sourceMark z p mark .mass (recoveredMass z p) =
          matrixMark mark (neutralMajoranaMass p.massScale)
    | .boundary q _ => (markedCall z p a mark before call).2 = .matrix
        (markedPrimitiveResult z p mark .boundaryRead (Fin.cases q (fun i => Fin.elim0 i))) := by
  cases call with
  | matrix e permission =>
    cases h : evalOriginalFamilyUse z p e <;>
      simp [markedCall, markedPrimitiveResult, sourceResult, markedFamilyResult, h, sourceMark, Except.map]
  | charged q permission => rfl
  | field permission => exact ⟨rfl, congrArg (matrixMark mark) (entire_mass_recovered z p)⟩
  | boundary q permission =>
    cases h : evalOriginalFamilyUse z p (boundaryExpression q) <;>
      simp [markedCall, markedPrimitiveResult, sourceResult, markedFamilyResult, h, sourceMark, Except.map]

theorem marked_history_append_exact (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p) (mark : T ≃ I)
    (history : History z p a) (call : NativeCall z p a) :
    markedEntries z p a mark (.append history call) = markedEntries z p a mark history ++
      [markedCall z p a mark (matrixProjection z p a history) call] := by
  rw [marked_call_receipt_exact]
  simp only [markedEntries, entries, List.map_append, List.map_cons, List.map_nil]

theorem marked_history_retains_full_source (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p) (mark : T ≃ I) (history : History z p a) :
    (markedEntries z p a mark history).map Prod.fst = entries z p a history := by
  simp [markedEntries, List.map_map, Function.comp_def]

def readoutFailure : EventReadout T → Option FamilyFailure
  | .matrix (.error f) => some f
  | _ => none

theorem marked_failure_diagnostic_exact (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p) (mark : T ≃ I) (event : Event z p a) :
    readoutFailure (markedEventReadout z p a mark event) = eventFailure z p a event := by
  cases event with
  | legacy e =>
    cases h : e.outcome <;>
      simp [markedEventReadout, readoutFailure, eventFailure, resultFailure, markedFamilyResult, h]
  | matrix e permission outcome => cases outcome <;> rfl
  | charged e => rfl
  | field e => rfl
  | boundary q record =>
    cases h : record.status <;>
      simp [markedEventReadout, readoutFailure, eventFailure, resultFailure, markedFamilyResult, h]

def markedFirstFailureFrom {z : EdgePhases I} {p : OriginalFamilyParameters}
    {a : Permissions.{0,0,0,0,0} z p} (position : Nat) : List (Event z p a × EventReadout T) →
    Option (Nat × FamilyFailure)
  | [] => none
  | e :: es => match readoutFailure e.2 with
    | some f => some (position, f)
    | none => markedFirstFailureFrom (position + 1) es

theorem marked_first_failure_exact (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p) (mark : T ≃ I) (xs : List (Event z p a)) :
    ∀ position, markedFirstFailureFrom position
      (xs.map (fun e => (e, markedEventReadout z p a mark e))) = firstFailureFrom z p a position xs := by
  induction xs with
  | nil => intro position; rfl
  | cons e es ih =>
    intro position
    simp only [List.map_cons, markedFirstFailureFrom, marked_failure_diagnostic_exact, firstFailureFrom]
    cases h : eventFailure z p a e with
    | none => exact ih (position + 1)
    | some f => rfl

theorem marked_history_failure_exact (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p) (mark : T ≃ I) (history : History z p a) :
    markedFirstFailureFrom 0 (markedEntries z p a mark history) =
      firstFailureFrom z p a 0 (entries z p a history) :=
  marked_first_failure_exact z p a mark _ 0

theorem marked_old_matrix_projection (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p) (mark : T ≃ I) (history : History z p a) :
    ((entries z p a history).filterMap (eventMatrix z p a)).map
      (fun e => (e.expression, markedFamilyResult mark e.outcome)) =
    (originalFamilyEntries z p (matrixProjection z p a history)).map
      (fun e => (e.expression, markedFamilyResult mark e.outcome)) := by
  rw [exact_old_matrix_projection]

/-- Literal coefficient specialization, proved by the accepted full alphabet
construction; it does not rebuild a new canonical packet in T's enumeration. -/
theorem marked_charged_law_readback [Fintype T] (z : EdgePhases I) (mark : T ≃ I) :
    (alphabetFieldEquiv mark).symm (ChargedSM.chargedOperation I (chargedParameters z)) =
      ChargedSM.chargedOperation T (pullbackYukawa mark (chargedParameters z)) :=
  (alphabetFieldEquiv mark).injective (by
    rw [AlgEquiv.apply_symm_apply, actual_alphabet_charged_operation])

theorem marked_neutral_law_readback [Fintype T] (p : OriginalFamilyParameters) (mark : T ≃ I) :
    (alphabetFieldEquiv mark).symm (neutralField (I := I) p) =
      realNeutralWeinbergOperation T
        (pullbackWeinberg mark (neutralWeinbergTensor p.massScale p.vacuum)) :=
  (alphabetFieldEquiv mark).injective (by
    rw [AlgEquiv.apply_symm_apply, actual_alphabet_real_neutral_law]; rfl)

end NativeSource

end AASC.SMOriginalNeutralContextTransport
