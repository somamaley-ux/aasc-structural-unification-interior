import SSMOriginalContextNetwork

/-! Fixed original pointed source-operation inventory. CSP-S Th4.1 and CSP-R
Lem2.3: tests are GENERATED from original probes, original domain/diagnostic
readers, and lawful pointed operation frames. Their kernel is constructed and
proved greatest; complete-context invariance is not an input. Original finite
arity port/frame inventory and its physical authority remain source inputs.
This bounded unit does not claim coverage by this inventory of the full original
mixed/shared diagrams, SR4 equivalence, RedRep, Mraw or Stage5A. Relational
mechanisms enter by their witnessed graph sort, never an output selector.
Evaluation is mathematical/noncomputable; no runtime decision algorithm for an
arbitrary source domain is claimed. -/
namespace AASC.SMOriginalTargetInventory
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMOperationDiagnostics
  AASC.SMOriginalSequentialContext AASC.SMOriginalMixedPort AASC.SMOriginalContextNetwork
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Inventory where
  CarrierSort : Type
  Value : CarrierSort → Type
  Op : CarrierSort → CarrierSort → Type
  Domain : {a b : CarrierSort} → Op a b → Value a → Prop
  output : {a b : CarrierSort} → (g : Op a b) → (x : Value a) → Domain g x → Value b
  Error : {a b : CarrierSort} → Op a b → Type
  diagnostic : {a b : CarrierSort} → (g : Op a b) → (x : Value a) → ¬ Domain g x → Error g
  Probe : CarrierSort → Type
  Answer : {a : CarrierSort} → Probe a → Type
  observe : {a : CarrierSort} → (p : Probe a) → Value a → Answer p

/-- Original whole finite-arity source graphs. Domain includes the original
joint/interface restrictions; the family is fixed before generating tests. -/
structure JointInventory where
  CarrierSort : Type
  Value : CarrierSort → Type
  Name : Type
  arity : Name → Nat
  input : (g : Name) → Fin (arity g) → CarrierSort
  outputSort : Name → CarrierSort
  Domain : (g : Name) → ((i : Fin (arity g)) → Value (input g i)) → Prop
  output : (g : Name) → (xs : (i : Fin (arity g)) → Value (input g i)) →
    Domain g xs → Value (outputSort g)
  Error : Name → Type
  diagnostic : (g : Name) → (xs : (i : Fin (arity g)) → Value (input g i)) →
    ¬ Domain g xs → Error g

/-- Replace exactly one typed port, keeping every intrinsic sibling literal. -/
def fillPort (J : JointInventory) (g : J.Name)
    (fixed : (j : Fin (J.arity g)) → J.Value (J.input g j))
    (i : Fin (J.arity g)) (x : J.Value (J.input g i))
    (j : Fin (J.arity g)) : J.Value (J.input g j) :=
  if h : i = j then (congrArg (fun k => J.Value (J.input g k)) h) ▸ x else fixed j

inductive PointedFrame (J : JointInventory) : J.CarrierSort → J.CarrierSort → Type where
  | at (g : J.Name) (i : Fin (J.arity g))
      (fixed : (j : Fin (J.arity g)) → J.Value (J.input g j)) :
      PointedFrame J (J.input g i) (J.outputSort g)

def pointedInventory (J : JointInventory) (P : J.CarrierSort → Type)
    (Ans : {a : J.CarrierSort} → P a → Type)
    (read : {a : J.CarrierSort} → (p : P a) → J.Value a → Ans p) : Inventory where
  CarrierSort := J.CarrierSort
  Value := J.Value
  Op := PointedFrame J
  Domain := fun frame x => match frame with
    | .at g i fixed => J.Domain g (fillPort J g fixed i x)
  output := fun frame x d => match frame with
    | .at g i fixed => J.output g (fillPort J g fixed i x) d
  Error := fun frame => match frame with
    | .at g _ _ => J.Error g
  diagnostic := fun frame x d => match frame with
    | .at g i fixed => J.diagnostic g (fillPort J g fixed i x) d
  Probe := P
  Answer := Ans
  observe := read

theorem pointed_domain_is_whole_source_domain (J : JointInventory) (P : J.CarrierSort → Type)
    (Ans : {a : J.CarrierSort} → P a → Type)
    (read : {a : J.CarrierSort} → (p : P a) → J.Value a → Ans p)
    (g : J.Name) (i : Fin (J.arity g))
    (fixed : (j : Fin (J.arity g)) → J.Value (J.input g j)) (x : J.Value (J.input g i)) :
    (pointedInventory J P (@Ans) (@read)).Domain (.at g i fixed) x ↔
      J.Domain g (fillPort J g fixed i x) := Iff.rfl

inductive Test (I : Inventory) : I.CarrierSort → Type 1 where
  | probe {a : I.CarrierSort} (p : I.Probe a) : Test I a
  | domain {a b : I.CarrierSort} (g : I.Op a b) : Test I a
  | pull {a b : I.CarrierSort} (g : I.Op a b) (next : Test I b) : Test I a

def Answer (I : Inventory) : {a : I.CarrierSort} → Test I a → Type
  | _, .probe p => I.Answer p
  | _, .domain g => Option (I.Error g)
  | _, .pull g next => Sum (I.Error g) (Answer I next)

noncomputable def evaluate (I : Inventory) : {a : I.CarrierSort} → (t : Test I a) → I.Value a → Answer I t
  | _, .probe p, x => I.observe p x
  | _, .domain g, x => if h : I.Domain g x then none else some (I.diagnostic g x h)
  | _, .pull g next, x => if h : I.Domain g x then .inr (evaluate I next (I.output g x h))
      else .inl (I.diagnostic g x h)

/-- Exact kernel of all generated original source tests. -/
def Equivalent (I : Inventory) {a : I.CarrierSort} (x y : I.Value a) : Prop :=
  ∀ t : Test I a, evaluate I t x = evaluate I t y

def observationalSetoid (I : Inventory) (a : I.CarrierSort) : Setoid (I.Value a) where
  r := Equivalent I
  iseqv := ⟨fun _ _ => rfl, fun h t => (h t).symm, fun h k t => (h t).trans (k t)⟩

/-- Candidate primitive congruences retain the original source observations,
domains, diagnostics and output relation. No all-context law is assumed. -/
structure PrimitiveCongruence (I : Inventory) where
  relation : (a : I.CarrierSort) → Setoid (I.Value a)
  observations : {a : I.CarrierSort} → (p : I.Probe a) → {x y : I.Value a} →
    (relation a).r x y → I.observe p x = I.observe p y
  domains : {a b : I.CarrierSort} → (g : I.Op a b) → {x y : I.Value a} →
    (relation a).r x y → (I.Domain g x ↔ I.Domain g y)
  diagnostics : {a b : I.CarrierSort} → (g : I.Op a b) → {x y : I.Value a} →
    (relation a).r x y → (hx : ¬ I.Domain g x) → (hy : ¬ I.Domain g y) →
    I.diagnostic g x hx = I.diagnostic g y hy
  outputs : {a b : I.CarrierSort} → (g : I.Op a b) → {x y : I.Value a} →
    (relation a).r x y → (hx : I.Domain g x) → (hy : I.Domain g y) →
    (relation b).r (I.output g x hx) (I.output g y hy)

theorem domain_reflection (I : Inventory) {a b : I.CarrierSort} (g : I.Op a b)
    {x y : I.Value a} (h : Equivalent I x y) : I.Domain g x ↔ I.Domain g y := by
  classical
  have e := h (.domain g)
  constructor
  · intro hx
    by_contra hy
    simp [evaluate, hx, hy] at e
  · intro hy
    by_contra hx
    simp [evaluate, hx, hy] at e

theorem diagnostic_preservation (I : Inventory) {a b : I.CarrierSort} (g : I.Op a b)
    {x y : I.Value a} (h : Equivalent I x y) (hx : ¬ I.Domain g x) (hy : ¬ I.Domain g y) :
    I.diagnostic g x hx = I.diagnostic g y hy := by
  have e := h (.domain g)
  exact Option.some.inj (by simpa only [evaluate, dif_neg hx, dif_neg hy] using e)

theorem output_congruence (I : Inventory) {a b : I.CarrierSort} (g : I.Op a b)
    {x y : I.Value a} (h : Equivalent I x y) (hx : I.Domain g x) (hy : I.Domain g y) :
    Equivalent I (I.output g x hx) (I.output g y hy) := by
  intro t
  have e := h (.pull g t)
  exact Sum.inr.inj (by simpa only [evaluate, dif_pos hx, dif_pos hy] using e)

def greatestCongruence (I : Inventory) : PrimitiveCongruence I where
  relation := observationalSetoid I
  observations := by
    intro a p x y h
    exact h (.probe p)
  domains := domain_reflection I
  diagnostics := diagnostic_preservation I
  outputs := output_congruence I

theorem test_induction (I : Inventory) (R : PrimitiveCongruence I) {a : I.CarrierSort}
    (t : Test I a) {x y : I.Value a} (h : (R.relation a).r x y) :
    evaluate I t x = evaluate I t y := by
  classical
  induction t with
  | probe p => exact R.observations p h
  | domain g =>
    by_cases hx : I.Domain g x
    · have hy := (R.domains g h).mp hx
      simp [evaluate, hx, hy]
    · have hy : ¬ I.Domain g y := fun hy => hx ((R.domains g h).mpr hy)
      simp only [evaluate, dif_neg hx, dif_neg hy]
      exact congrArg some (R.diagnostics g h hx hy)
  | pull g next ih =>
    by_cases hx : I.Domain g x
    · have hy := (R.domains g h).mp hx
      simp only [evaluate, dif_pos hx, dif_pos hy]
      exact congrArg Sum.inr (ih (R.outputs g h hx hy))
    · have hy : ¬ I.Domain g y := fun hy => hx ((R.domains g h).mpr hy)
      simp only [evaluate, dif_neg hx, dif_neg hy]
      exact congrArg Sum.inl (R.diagnostics g h hx hy)

theorem greatest (I : Inventory) (R : PrimitiveCongruence I) {a : I.CarrierSort}
    {x y : I.Value a} (h : (R.relation a).r x y) : Equivalent I x y :=
  fun t => test_induction I R t h

noncomputable def quotientStep (I : Inventory) {a b : I.CarrierSort} (g : I.Op a b)
    (x : I.Value a) : Sum (I.Error g) (Quotient (observationalSetoid I b)) :=
  if h : I.Domain g x then .inr (Quotient.mk _ (I.output g x h))
  else .inl (I.diagnostic g x h)

theorem quotientStep_congruent (I : Inventory) {a b : I.CarrierSort} (g : I.Op a b)
    {x y : I.Value a} (h : Equivalent I x y) : quotientStep I g x = quotientStep I g y := by
  classical
  by_cases hx : I.Domain g x
  · have hy := (domain_reflection I g h).mp hx
    simp only [quotientStep, dif_pos hx, dif_pos hy]
    exact congrArg Sum.inr (Quotient.sound (output_congruence I g h hx hy))
  · have hy : ¬ I.Domain g y := fun hy => hx ((domain_reflection I g h).mpr hy)
    simp only [quotientStep, dif_neg hx, dif_neg hy]
    exact congrArg Sum.inl (diagnostic_preservation I g h hx hy)

noncomputable def descendedStep (I : Inventory) {a b : I.CarrierSort} (g : I.Op a b) :
    Quotient (observationalSetoid I a) → Sum (I.Error g) (Quotient (observationalSetoid I b)) :=
  Quotient.lift (quotientStep I g) (fun _ _ h => quotientStep_congruent I g h)

theorem descent_readback (I : Inventory) {a b : I.CarrierSort} (g : I.Op a b) (x : I.Value a) :
    descendedStep I g (Quotient.mk _ x) = quotientStep I g x := rfl

theorem descent_unique (I : Inventory) {a b : I.CarrierSort} (g : I.Op a b)
    (f : Quotient (observationalSetoid I a) → Sum (I.Error g) (Quotient (observationalSetoid I b)))
    (h : ∀ x, f (Quotient.mk _ x) = quotientStep I g x) : f = descendedStep I g := by
  funext q
  induction q using Quotient.inductionOn with
  | _ x => exact h x

/-- No choice of an output at an unselected relational input: both endpoint
readers are on the original witnessed graph, retaining its Type-valued receipt. -/
inductive GraphSort where
  | input | output | use

def GraphValue {A B : Type} (f : PartialMechanism A B) : GraphSort → Type
  | .input => A
  | .output => B
  | .use => MechanismUse f

inductive GraphOp {A B : Type} (f : PartialMechanism A B) : GraphSort → GraphSort → Type where
  | inputReader : GraphOp f .use .input
  | outputReader : GraphOp f .use .output

def graphInventory {A B : Type} (f : PartialMechanism A B)
    (P : GraphSort → Type) (Ans : {s : GraphSort} → P s → Type)
    (read : {s : GraphSort} → (p : P s) → GraphValue f s → Ans p) : Inventory where
  CarrierSort := GraphSort
  Value := GraphValue f
  Op := GraphOp f
  Domain := fun _ _ => True
  output := fun g x _ => match g with
    | .inputReader => x.1
    | .outputReader => f.output x.1 x.2
  Error := fun _ => Empty
  diagnostic := fun _ _ h => False.elim (h trivial)
  Probe := P
  Answer := Ans
  observe := read

theorem witnessed_output_reader {A B : Type} (f : PartialMechanism A B)
    (P : GraphSort → Type) (Ans : {s : GraphSort} → P s → Type)
    (read : {s : GraphSort} → (p : P s) → GraphValue f s → Ans p) (w : MechanismUse f) :
    (graphInventory f P (@Ans) (@read)).output (.outputReader) w trivial = f.output w.1 w.2 := rfl

/-- Source-specific graph-sort specialization: the output reader is the exact
original native result frame, including its original context and response.
The application receipt is retained; no call is selected from Nonempty. -/
theorem native_graph_output {I : Type} {D : I} {y : OriginalYD I D}
    {k : OriginalParticleInputs y} {R : ResponseGraphs k} (p : Protocol R)
    (q : Request p) (s : SourceFrame R) (entry : Application p s q.1 q.2)
    (P : GraphSort → Type) (Ans : {a : GraphSort} → P a → Type)
    (read : {a : GraphSort} → (probe : P a) → GraphValue (nativeMechanism p q) a → Ans probe) :
    (graphInventory (nativeMechanism p q) P (@Ans) (@read)).output
      (.outputReader) ⟨s,entry⟩ trivial = nextFrame p entry := rfl

/-- The generated test kernel/greatestness construction applies to this exact
native witnessed graph, while its original probe inventory remains explicit. -/
def nativeGraphCongruence {I : Type} {D : I} {y : OriginalYD I D}
    {k : OriginalParticleInputs y} {R : ResponseGraphs k} (p : Protocol R)
    (q : Request p) (P : GraphSort → Type) (Ans : {a : GraphSort} → P a → Type)
    (read : {a : GraphSort} → (probe : P a) → GraphValue (nativeMechanism p q) a → Ans probe) :
    PrimitiveCongruence (graphInventory (nativeMechanism p q) P (@Ans) (@read)) :=
  greatestCongruence (graphInventory (nativeMechanism p q) P (@Ans) (@read))

end AASC.SMOriginalTargetInventory
