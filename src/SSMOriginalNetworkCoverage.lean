import SSMOriginalTargetInventory
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-! CSP-S Def2.4/Th2.5/Th4.1, CSP-R Lem2.3/3.3. Simultaneous
finite-port replacement is DERIVED from625's pointed kernel with the WHOLE
original domain. Ordered typed let-programs store each intermediate once and
reuse its literal variable; there is no free context-preservation field.
The failure index is the same declared program's first undefined source vertex,
with its original Name/diagnostic; no reordering theorem or physical standing
repair is asserted. Negative/inactive/NotReady source values are not undefined.
Original primitive/probe interpretation and licensing remain conditional inputs.
This does not itself attach every original source family, classify SR4/Mraw,
prove physical authority, or close Stage5A. Classical totalization is mathematical
and noncomputable, not a runtime decision algorithm for source domains. -/
namespace AASC.SMOriginalNetworkCoverage
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMOperationDiagnostics
  AASC.SMOriginalSequentialContext AASC.SMOriginalMixedPort
  AASC.SMOriginalTargetInventory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

section OriginalGraphs
variable (J : JointInventory) (P : J.CarrierSort → Type)
  (Ans : {a : J.CarrierSort} → P a → Type)
  (read : {a : J.CarrierSort} → (p : P a) → J.Value a → Ans p)

abbrev OriginalInventory := pointedInventory J P (@Ans) (@read)

noncomputable def fullStep (g : J.Name)
    (xs : (i : Fin (J.arity g)) → J.Value (J.input g i)) :
    Sum (J.Error g) (Quotient (observationalSetoid (OriginalInventory J P (@Ans) (@read)) (J.outputSort g))) :=
  if h : J.Domain g xs then .inr (Quotient.mk _ (J.output g xs h))
  else .inl (J.diagnostic g xs h)

theorem fillPort_self (g : J.Name)
    (xs : (i : Fin (J.arity g)) → J.Value (J.input g i)) (i : Fin (J.arity g)) :
    fillPort J g xs i (xs i) = xs := by
  funext j
  by_cases h : i = j
  · subst j; simp [fillPort]
  · simp [fillPort, h]

theorem single_port_step (g : J.Name)
    (xs : (i : Fin (J.arity g)) → J.Value (J.input g i))
    (i : Fin (J.arity g)) (y : J.Value (J.input g i))
    (h : Equivalent (OriginalInventory J P (@Ans) (@read)) (xs i) y) :
    fullStep J P (@Ans) (@read) g xs =
      fullStep J P (@Ans) (@read) g (fillPort J g xs i y) := by
  have e := quotientStep_congruent (OriginalInventory J P (@Ans) (@read)) (.at g i xs) h
  change fullStep J P (@Ans) (@read) g (fillPort J g xs i (xs i)) =
    fullStep J P (@Ans) (@read) g (fillPort J g xs i y) at e
  rw [fillPort_self] at e
  exact e

def hybrid (g : J.Name)
    (xs ys : (i : Fin (J.arity g)) → J.Value (J.input g i))
    (s : Finset (Fin (J.arity g))) (i : Fin (J.arity g)) : J.Value (J.input g i) :=
  if i ∈ s then ys i else xs i

theorem hybrid_empty (g : J.Name)
    (xs ys : (i : Fin (J.arity g)) → J.Value (J.input g i)) : hybrid J g xs ys ∅ = xs := by
  funext i; simp [hybrid]

theorem hybrid_univ (g : J.Name)
    (xs ys : (i : Fin (J.arity g)) → J.Value (J.input g i)) : hybrid J g xs ys Finset.univ = ys := by
  funext i; simp [hybrid]

theorem hybrid_insert (g : J.Name)
    (xs ys : (i : Fin (J.arity g)) → J.Value (J.input g i))
    (s : Finset (Fin (J.arity g))) (i : Fin (J.arity g)) :
    hybrid J g xs ys (insert i s) = fillPort J g (hybrid J g xs ys s) i (ys i) := by
  funext j
  by_cases h : i = j
  · subst j; simp [hybrid, fillPort]
  · have hj : j ≠ i := fun e => h e.symm
    simp only [hybrid, Finset.mem_insert, hj, false_or, fillPort, dif_neg h]

/-- All intermediate admissions follow from the original pointed tests; no
all-hybrids-admitted, marginal-gluing or desired output equation is an input. -/
theorem nary_step_congruent (g : J.Name)
    (xs ys : (i : Fin (J.arity g)) → J.Value (J.input g i))
    (h : ∀ i, Equivalent (OriginalInventory J P (@Ans) (@read)) (xs i) (ys i)) :
    fullStep J P (@Ans) (@read) g xs = fullStep J P (@Ans) (@read) g ys := by
  have all : ∀ s : Finset (Fin (J.arity g)),
      fullStep J P (@Ans) (@read) g (hybrid J g xs ys s) = fullStep J P (@Ans) (@read) g xs := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [hybrid_empty]
    | @insert i s _hi ih =>
      have hr : Equivalent (OriginalInventory J P (@Ans) (@read)) (hybrid J g xs ys s i) (ys i) := by
        by_cases hs : i ∈ s
        · simp only [hybrid, if_pos hs]
          exact fun _ => rfl
        · simpa only [hybrid, if_neg hs] using h i
      rw [hybrid_insert]
      exact (single_port_step J P (@Ans) (@read) g (hybrid J g xs ys s) i (ys i) hr).symm.trans ih
  have e := all Finset.univ
  rw [hybrid_univ] at e
  exact e.symm

theorem nary_domain_reflection (g : J.Name)
    (xs ys : (i : Fin (J.arity g)) → J.Value (J.input g i))
    (h : ∀ i, Equivalent (OriginalInventory J P (@Ans) (@read)) (xs i) (ys i)) :
    J.Domain g xs ↔ J.Domain g ys := by
  have e := nary_step_congruent J P (@Ans) (@read) g xs ys h
  constructor
  · intro hx
    by_contra hy
    simp [fullStep, hx, hy] at e
  · intro hy
    by_contra hx
    simp [fullStep, hx, hy] at e

theorem nary_diagnostic_preservation (g : J.Name)
    (xs ys : (i : Fin (J.arity g)) → J.Value (J.input g i))
    (h : ∀ i, Equivalent (OriginalInventory J P (@Ans) (@read)) (xs i) (ys i))
    (hx : ¬ J.Domain g xs) (hy : ¬ J.Domain g ys) :
    J.diagnostic g xs hx = J.diagnostic g ys hy := by
  have e := nary_step_congruent J P (@Ans) (@read) g xs ys h
  exact Sum.inl.inj (by simpa only [fullStep, dif_neg hx, dif_neg hy] using e)

theorem nary_output_congruence (g : J.Name)
    (xs ys : (i : Fin (J.arity g)) → J.Value (J.input g i))
    (h : ∀ i, Equivalent (OriginalInventory J P (@Ans) (@read)) (xs i) (ys i))
    (hx : J.Domain g xs) (hy : J.Domain g ys) :
    Equivalent (OriginalInventory J P (@Ans) (@read)) (J.output g xs hx) (J.output g ys hy) := by
  have e := nary_step_congruent J P (@Ans) (@read) g xs ys h
  exact Quotient.exact (Sum.inr.inj (by simpa only [fullStep, dif_pos hx, dif_pos hy] using e))
end OriginalGraphs

/-- Typed references name a literal stored source value. Repeated references
never independently choose an intermediate or a relational output. -/
inductive Variable (J : JointInventory) : List J.CarrierSort → J.CarrierSort → Type where
  | here {Γ : List J.CarrierSort} {a : J.CarrierSort} : Variable J (a :: Γ) a
  | there {Γ : List J.CarrierSort} {a b : J.CarrierSort} : Variable J Γ a → Variable J (b :: Γ) a

def Environment (J : JointInventory) : List J.CarrierSort → Type
  | [] => Unit
  | a :: Γ => J.Value a × Environment J Γ

def readVariable {J : JointInventory} {Γ : List J.CarrierSort} {a : J.CarrierSort} :
    Variable J Γ a → Environment J Γ → J.Value a
  | .here, e => e.1
  | .there v, e => readVariable v e.2

inductive Operand (J : JointInventory) (Γ : List J.CarrierSort) (a : J.CarrierSort) where
  | reference : Variable J Γ a → Operand J Γ a
  | fixed : J.Value a → Operand J Γ a

def readOperand {J : JointInventory} {Γ : List J.CarrierSort} {a : J.CarrierSort} :
    Operand J Γ a → Environment J Γ → J.Value a
  | .reference v, e => readVariable v e
  | .fixed x, _ => x

/-- Every call uses an original Name with its entire source-defined domain.
Source restriction/comparison/continuation graphs may be original Names; no
new physical operator is acquired just by making a formal expression. -/
inductive Program (J : JointInventory) (out : J.CarrierSort) : List J.CarrierSort → Type 1 where
  | done {Γ : List J.CarrierSort} (result : Operand J Γ out) : Program J out Γ
  | call {Γ : List J.CarrierSort} (g : J.Name)
      (ports : (i : Fin (J.arity g)) → Operand J Γ (J.input g i))
      (next : Program J out (J.outputSort g :: Γ)) : Program J out Γ

abbrev Failure (J : JointInventory) := Nat × Sigma J.Error
abbrev ProgramResult (J : JointInventory) (out : J.CarrierSort) := Sum (Failure J) (J.Value out)

def advanceFailure {J : JointInventory} {out : J.CarrierSort} : ProgramResult J out → ProgramResult J out
  | .inl (n, e) => .inl (n + 1, e)
  | .inr value => .inr value

noncomputable def evaluateProgram (J : JointInventory) {out : J.CarrierSort} :
    {Γ : List J.CarrierSort} → Program J out Γ → Environment J Γ → ProgramResult J out
  | _, .done operand, e => .inr (readOperand operand e)
  | _, .call g ports next, e =>
      let args := fun i => readOperand (ports i) e
      if h : J.Domain g args then
        let value := J.output g args h
        advanceFailure (evaluateProgram J next (value, e))
      else .inl (0, ⟨g, J.diagnostic g args h⟩)

section NetworkCongruence
variable (J : JointInventory) (P : J.CarrierSort → Type)
  (Ans : {a : J.CarrierSort} → P a → Type)
  (read : {a : J.CarrierSort} → (p : P a) → J.Value a → Ans p)

def EnvironmentRelated : {Γ : List J.CarrierSort} → Environment J Γ → Environment J Γ → Prop
  | [], _, _ => True
  | _ :: _, e, f => Equivalent (OriginalInventory J P (@Ans) (@read)) e.1 f.1 ∧
      EnvironmentRelated e.2 f.2

def ResultRelated {out : J.CarrierSort} : ProgramResult J out → ProgramResult J out → Prop
  | .inl e, .inl f => e = f
  | .inr x, .inr y => Equivalent (OriginalInventory J P (@Ans) (@read)) x y
  | _, _ => False

theorem variable_read_congruent {Γ : List J.CarrierSort} {a : J.CarrierSort}
    (v : Variable J Γ a) : ∀ {e f : Environment J Γ},
    EnvironmentRelated J P (@Ans) (@read) e f →
    Equivalent (OriginalInventory J P (@Ans) (@read)) (readVariable v e) (readVariable v f) := by
  induction v with
  | here => intro e f h; exact h.1
  | there v ih => intro e f h; exact ih h.2

theorem operand_read_congruent {Γ : List J.CarrierSort} {a : J.CarrierSort}
    (v : Operand J Γ a) {e f : Environment J Γ}
    (h : EnvironmentRelated J P (@Ans) (@read) e f) :
    Equivalent (OriginalInventory J P (@Ans) (@read)) (readOperand v e) (readOperand v f) := by
  cases v with
  | reference v => exact variable_read_congruent J P (@Ans) (@read) v h
  | fixed x => exact fun _ => rfl

theorem advance_preserves_relation {out : J.CarrierSort} {e f : ProgramResult J out}
    (h : ResultRelated J P (@Ans) (@read) e f) :
    ResultRelated J P (@Ans) (@read) (advanceFailure e) (advanceFailure f) := by
  cases e <;> cases f <;> simp_all [ResultRelated, advanceFailure]

/-- True induction over the source program: successful outputs are compared
only up to the derived source kernel, while first failures remain exact. -/
theorem program_congruence {out : J.CarrierSort} {Γ : List J.CarrierSort}
    (program : Program J out Γ) : ∀ {e f : Environment J Γ},
    EnvironmentRelated J P (@Ans) (@read) e f →
    ResultRelated J P (@Ans) (@read) (evaluateProgram J program e) (evaluateProgram J program f) := by
  induction program with
  | done operand =>
    intro e f h
    exact operand_read_congruent J P (@Ans) (@read) operand h
  | call g ports next ih =>
    intro e f h
    let xs := fun i => readOperand (ports i) e
    let ys := fun i => readOperand (ports i) f
    have hr : ∀ i, Equivalent (OriginalInventory J P (@Ans) (@read)) (xs i) (ys i) :=
      fun i => operand_read_congruent J P (@Ans) (@read) (ports i) h
    change ResultRelated J P (@Ans) (@read)
      (if d : J.Domain g xs then advanceFailure (evaluateProgram J next (J.output g xs d, e))
        else .inl (0, ⟨g, J.diagnostic g xs d⟩))
      (if d : J.Domain g ys then advanceFailure (evaluateProgram J next (J.output g ys d, f))
        else .inl (0, ⟨g, J.diagnostic g ys d⟩))
    by_cases hx : J.Domain g xs
    · have hy := (nary_domain_reflection J P (@Ans) (@read) g xs ys hr).mp hx
      rw [dif_pos hx, dif_pos hy]
      apply advance_preserves_relation J P (@Ans) (@read)
      exact ih ⟨nary_output_congruence J P (@Ans) (@read) g xs ys hr hx hy, h⟩
    · have hy : ¬ J.Domain g ys := fun hy => hx ((nary_domain_reflection J P (@Ans) (@read) g xs ys hr).mpr hy)
      rw [dif_neg hx, dif_neg hy]
      change ((0, ⟨g, J.diagnostic g xs hx⟩) : Failure J) = (0, ⟨g, J.diagnostic g ys hy⟩)
      exact congrArg (fun d : J.Error g => ((0, ⟨g, d⟩) : Failure J))
        (nary_diagnostic_preservation J P (@Ans) (@read) g xs ys hr hx hy)

noncomputable def observeProgram {out : J.CarrierSort} {Γ : List J.CarrierSort}
    (program : Program J out Γ) (test : Test (OriginalInventory J P (@Ans) (@read)) out)
    (e : Environment J Γ) : Sum (Failure J) (Answer (OriginalInventory J P (@Ans) (@read)) test) :=
  Sum.map id (evaluate (OriginalInventory J P (@Ans) (@read)) test) (evaluateProgram J program e)

theorem program_observation_congruence {out : J.CarrierSort} {Γ : List J.CarrierSort}
    (program : Program J out Γ) (test : Test (OriginalInventory J P (@Ans) (@read)) out)
    {e f : Environment J Γ} (h : EnvironmentRelated J P (@Ans) (@read) e f) :
    observeProgram J P (@Ans) (@read) program test e = observeProgram J P (@Ans) (@read) program test f := by
  have hr := program_congruence J P (@Ans) (@read) program h
  unfold observeProgram
  cases he : evaluateProgram J program e with
  | inl a =>
    cases hf : evaluateProgram J program f with
    | inl b =>
      have hab : a = b := by simpa only [he, hf, ResultRelated] using hr
      simp only [Sum.map]
      exact congrArg Sum.inl hab
    | inr y =>
      simp only [he, hf, ResultRelated] at hr
  | inr x =>
    cases hf : evaluateProgram J program f with
    | inl b =>
      simp only [he, hf, ResultRelated] at hr
    | inr y =>
      have hxy : Equivalent (OriginalInventory J P (@Ans) (@read)) x y := by
        simpa only [he, hf, ResultRelated] using hr
      simp only [Sum.map]
      exact congrArg Sum.inr (hxy test)

/-- Independently computed whole finite-program observation equality; no
pointed-Equivalent conjunct or full-program compatibility premise is included. -/
def FullProgramEquivalent {a : J.CarrierSort} (x y : J.Value a) : Prop :=
  ∀ {out : J.CarrierSort} (program : Program J out [a])
    (test : Test (OriginalInventory J P (@Ans) (@read)) out),
    observeProgram J P (@Ans) (@read) program test (x, ()) =
      observeProgram J P (@Ans) (@read) program test (y, ())

theorem pointed_kernel_preserves_full_programs {a : J.CarrierSort} {x y : J.Value a}
    (h : Equivalent (OriginalInventory J P (@Ans) (@read)) x y) :
    FullProgramEquivalent J P (@Ans) (@read) x y := by
  intro out program test
  exact program_observation_congruence J P (@Ans) (@read) program test ⟨h, trivial⟩

theorem full_program_kernel_reflects_pointed {a : J.CarrierSort} {x y : J.Value a}
    (h : FullProgramEquivalent J P (@Ans) (@read) x y) :
    Equivalent (OriginalInventory J P (@Ans) (@read)) x y := by
  intro test
  have e := h (Program.done (Operand.reference Variable.here)) test
  exact Sum.inr.inj (by simpa only [observeProgram, evaluateProgram, readOperand, readVariable, Sum.map] using e)

theorem full_program_kernel_equals_pointed {a : J.CarrierSort} (x y : J.Value a) :
    FullProgramEquivalent J P (@Ans) (@read) x y ↔ Equivalent (OriginalInventory J P (@Ans) (@read)) x y :=
  ⟨full_program_kernel_reflects_pointed J P (@Ans) (@read), pointed_kernel_preserves_full_programs J P (@Ans) (@read)⟩
/-- Greatestness for the derived finite-program kernel, against primitive
congruences. The competing R does NOT supply full-program compatibility. -/
theorem greatest_full_program_kernel (R : PrimitiveCongruence (OriginalInventory J P (@Ans) (@read)))
    {a : J.CarrierSort} {x y : J.Value a} (h : (R.relation a).r x y) :
    FullProgramEquivalent J P (@Ans) (@read) x y :=
  pointed_kernel_preserves_full_programs J P (@Ans) (@read)
    (greatest (OriginalInventory J P (@Ans) (@read)) R h)

/-- Actual observation factor, constructed from independent evaluation and the
derived congruence. No inverse/raw representative or matching equation is input. -/
noncomputable def descendedProgramObservation {a out : J.CarrierSort}
    (program : Program J out [a]) (test : Test (OriginalInventory J P (@Ans) (@read)) out) :
    Quotient (observationalSetoid (OriginalInventory J P (@Ans) (@read)) a) →
      Sum (Failure J) (Answer (OriginalInventory J P (@Ans) (@read)) test) :=
  Quotient.lift (fun x => observeProgram J P (@Ans) (@read) program test (x, ()))
    (fun _ _ h => pointed_kernel_preserves_full_programs J P (@Ans) (@read) h program test)

theorem program_descent_readback {a out : J.CarrierSort}
    (program : Program J out [a]) (test : Test (OriginalInventory J P (@Ans) (@read)) out) (x : J.Value a) :
    descendedProgramObservation J P (@Ans) (@read) program test (Quotient.mk _ x) =
      observeProgram J P (@Ans) (@read) program test (x, ()) := rfl

theorem program_descent_unique {a out : J.CarrierSort}
    (program : Program J out [a]) (test : Test (OriginalInventory J P (@Ans) (@read)) out)
    (f : Quotient (observationalSetoid (OriginalInventory J P (@Ans) (@read)) a) →
      Sum (Failure J) (Answer (OriginalInventory J P (@Ans) (@read)) test))
    (h : ∀ x, f (Quotient.mk _ x) = observeProgram J P (@Ans) (@read) program test (x, ())) :
    f = descendedProgramObservation J P (@Ans) (@read) program test := by
  funext q
  induction q using Quotient.inductionOn with
  | _ x => exact h x

end NetworkCongruence

/-- Concrete original native observation instance. These nodes READ the actual
retained source records; pairing the two readouts is a conservative record of
observations, not a new physical coupling or a supplied Joint certificate. -/
inductive NativeSort where
  | receipt | frame | reply | diagnostic | observationPair

inductive NativeName where
  | emitFrame | readReply | readDiagnostic | pairRecord

abbrev nativeArity : NativeName → Nat
  | .pairRecord => 2
  | _ => 1

def nativeInput : (g : NativeName) → Fin (nativeArity g) → NativeSort
  | .emitFrame, _ => .receipt
  | .readReply, _ => .frame
  | .readDiagnostic, _ => .frame
  | .pairRecord, i => Fin.cases .reply (fun _ => .diagnostic) i

def nativeOutput : NativeName → NativeSort
  | .emitFrame => .frame
  | .readReply => .reply
  | .readDiagnostic => .diagnostic
  | .pairRecord => .observationPair

section NativeInstance
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R) (request : Request p)
  (r₁ : LedgerRole) (q₁ : p.AD r₁) (r₂ : LedgerRole) (q₂ : p.AD r₂)

def NativeValue : NativeSort → Type
  | .receipt => MechanismUse (nativeMechanism p request)
  | .frame => SourceFrame R
  | .reply => Reply p r₁ q₁
  | .diagnostic => DiagnosticReply p r₂ q₂
  | .observationPair => Reply p r₁ q₁ × DiagnosticReply p r₂ q₂

def nativeInventory : JointInventory where
  CarrierSort := NativeSort
  Value := NativeValue p request r₁ q₁ r₂ q₂
  Name := NativeName
  arity := nativeArity
  input := nativeInput
  outputSort := nativeOutput
  Domain := fun _ _ => True
  output := fun g xs _ => match g with
    | .emitFrame => (nativeMechanism p request).output (xs 0).1 (xs 0).2
    | .readReply => AASC.SMWholeSourceReader.read p (xs 0) r₁ q₁
    | .readDiagnostic => diagnosticRead p (xs 0) r₂ q₂
    | .pairRecord => (xs 0, xs 1)
  Error := fun _ => Empty
  diagnostic := fun _ _ h => False.elim (h trivial)

/-- Actual output-frame computation is one node. Both heterogeneous queries
refer to that SAME stored frame, at different de Bruijn positions after the
first reply has been stored. No action at the output frame is selected. -/
def nativeSharedProgram : Program (nativeInventory p request r₁ q₁ r₂ q₂) .observationPair [.receipt] :=
  .call .emitFrame (fun _ => .reference .here)
    (.call .readReply (fun _ => .reference .here)
      (.call .readDiagnostic (fun _ => .reference (.there .here))
        (.call .pairRecord
          (fun i => Fin.cases (.reference (.there .here)) (fun _ => .reference .here) i)
          (.done (.reference .here)))))

theorem native_shared_source_readback (s : SourceFrame R)
    (entry : Application p s request.1 request.2) :
    evaluateProgram (nativeInventory p request r₁ q₁ r₂ q₂)
      (nativeSharedProgram p request r₁ q₁ r₂ q₂) (⟨s, entry⟩, ()) =
      .inr (AASC.SMWholeSourceReader.read p (nextFrame p entry) r₁ q₁,
        diagnosticRead p (nextFrame p entry) r₂ q₂) := by
  simp [nativeSharedProgram, evaluateProgram, nativeInventory,
    readOperand, readVariable, advanceFailure, nativeMechanism]
  rfl

/-- The diagnostic's availability component stays the original p.Domain support,
not success, standing, a new failure classifier or inferred source authority. -/
theorem native_diagnostic_preserves_original_availability (s : SourceFrame R)
    (entry : Application p s request.1 request.2) :
    (diagnosticRead p (nextFrame p entry) r₂ q₂).admittedRequest ↔
      Nonempty (p.Domain (nextFrame p entry) r₂ q₂) := Iff.rfl
end NativeInstance

end AASC.SMOriginalNetworkCoverage
