import SSMOriginalNeutralField

/-! Original P0 Proposition4.5, primitive-standing reference edition PDF17.
Actual charged and graded-field uses now occur in the same append-only evaluated
history as the original matrix and boundary calls. Every new event computes its
output using the accepted source operation; requests and original permissions
are retained. Existing matrix failures are recorded, never replaced or repaired.
This is the literal atomic-history connection, not a claim of complete generated
typed composition, lawful transport, physical authority, JCN/CN/OccN or N2.
-/
noncomputable section
set_option autoImplicit false
namespace AASC.SMOriginalNeutralMixedHistory

open AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASC.SMOriginalNeutralCanonicalCore
open AASC.SMOriginalNeutralBoundaryUse
open AASC.SMOriginalNeutralBoundaryRecord
open AASC.SMOriginalNeutralInventory
open AASC.SMOriginalNeutralField

universe u v w x y
variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Exactly the original received pre-evaluation permissions. No value,
domain/readout equality, clean history or finished joint receipt is supplied. -/
structure Permissions (z : EdgePhases I) (p : OriginalFamilyParameters) where
  matrix : OriginalFamilyUse I → Type v
  charged : ContractionInput z p → Type w
  field : (p : OriginalFamilyParameters) → ChargedSM.LawAlgebra I → Type x
  boundary : BoundaryInput (canonicalSource z p) → Type y

inductive NativeCall (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions z p) where
  | matrix (e : OriginalFamilyUse I) (permission : a.matrix e)
  | charged (q : ContractionInput z p) (permission : a.charged q)
  | field (permission : a.field p (neutralField p))
  | boundary (q : BoundaryInput (canonicalSource z p)) (permission : a.boundary q)

/-- Arbitrary Event values are not certified by this type. The entries
constructor below creates the actual computed records. Legacy events retain
the original given native prefix without inventing fresh source permissions. -/
inductive Event (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions z p) where
  | legacy (event : OriginalFamilyEvent I)
  | matrix (e : OriginalFamilyUse I) (permission : a.matrix e) (outcome : FamilyResult I)
  | charged (event : ContractionEvent z p a.charged)
  | field (event : FieldEvent p a.field)
  | boundary (q : BoundaryInput (canonicalSource z p))
      (record : SourceRecord (nativeRecords z p a.boundary) q)

def evaluateCall (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions z p) (before : OriginalFamilyHistory z p) :
    NativeCall z p a → Event z p a
  | .matrix e permission => .matrix e permission (evalOriginalFamilyUse z p e)
  | .charged q permission => .charged (evaluateContraction z p q permission)
  | .field permission => .field (evaluateField z p permission)
  | .boundary q permission => .boundary q (nativeRecord z p before q permission)

inductive History (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions z p) where
  | base (before : OriginalFamilyHistory z p)
  | append (previous : History z p a) (call : NativeCall z p a)

/-- Forget only the two new nonmatrix events. The mixed entries below retain
them completely. This projection changes no old expression or outcome. -/
def matrixProjection (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions z p) : History z p a → OriginalFamilyHistory z p
  | .base before => before
  | .append previous (.matrix e _) => .append (matrixProjection z p a previous) e
  | .append previous (.charged _ _) => matrixProjection z p a previous
  | .append previous (.field _) => matrixProjection z p a previous
  | .append previous (.boundary q _) =>
      .append (matrixProjection z p a previous) (boundaryExpression q)

def entries (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions z p) : History z p a → List (Event z p a)
  | .base before => (originalFamilyEntries z p before).map Event.legacy
  | .append previous call => entries z p a previous ++
      [evaluateCall z p a (matrixProjection z p a previous) call]

def eventMatrix (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions z p) : Event z p a → Option (OriginalFamilyEvent I)
  | .legacy e => some e
  | .matrix e _ outcome => some ⟨e, outcome⟩
  | .boundary q record => some ⟨boundaryExpression q, record.status⟩
  | .charged _ => none
  | .field _ => none

theorem exact_old_matrix_projection (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions z p) (history : History z p a) :
    (entries z p a history).filterMap (eventMatrix z p a) =
      originalFamilyEntries z p (matrixProjection z p a history) := by
  induction history with
  | base before =>
    change ((originalFamilyEntries z p before).map Event.legacy).filterMap
      (eventMatrix z p a) = originalFamilyEntries z p before
    have h : ∀ es : List (OriginalFamilyEvent I),
        (es.map (Event.legacy (a := a))).filterMap (eventMatrix z p a) = es := by
      intro es
      induction es with
      | nil => rfl
      | cons e es ih =>
        change e :: (es.map (Event.legacy (a := a))).filterMap (eventMatrix z p a) = e :: es
        exact congrArg (List.cons e) ih
    exact h _
  | append previous call ih =>
    rw [entries, List.filterMap_append, ih]
    cases call with
    | matrix e permission => rfl
    | charged q permission => exact List.append_nil _
    | field permission => exact List.append_nil _
    | boundary q permission => rfl

theorem append_retains_entire_prefix (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions z p) (history : History z p a) (call : NativeCall z p a) :
    (entries z p a history).IsPrefix (entries z p a (.append history call)) :=
  ⟨[evaluateCall z p a (matrixProjection z p a history) call], rfl⟩

/-- Extract only a failure ALREADY returned by the actual old interpreter.
Missing source permission is not an Event and is never classified here. -/
def resultFailure : FamilyResult I → Option FamilyFailure
  | .ok _ => none
  | .error failure => some failure

def eventFailure (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions z p) : Event z p a → Option FamilyFailure
  | .legacy e => resultFailure e.outcome
  | .matrix _ _ outcome => resultFailure outcome
  | .boundary _ record => resultFailure record.status
  | .charged _ => none
  | .field _ => none

theorem matrix_failure_exact (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions z p) (before : OriginalFamilyHistory z p)
    (e : OriginalFamilyUse I) (permission : a.matrix e) (failure : FamilyFailure) :
    eventFailure z p a (evaluateCall z p a before (.matrix e permission)) = some failure ↔
      evalOriginalFamilyUse z p e = .error failure := by
  change resultFailure (evalOriginalFamilyUse z p e) = some failure ↔ _
  cases h : evalOriginalFamilyUse z p e <;> simp [resultFailure]

theorem boundary_failure_exact (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions z p) (before : OriginalFamilyHistory z p)
    (q : BoundaryInput (canonicalSource z p)) (permission : a.boundary q)
    (failure : FamilyFailure) :
    eventFailure z p a (evaluateCall z p a before (.boundary q permission)) = some failure ↔
      evalOriginalFamilyUse z p (boundaryExpression q) = .error failure := by
  change resultFailure (evalOriginalFamilyUse z p (boundaryExpression q)) = some failure ↔ _
  cases h : evalOriginalFamilyUse z p (boundaryExpression q) <;> simp [resultFailure]

def firstFailureFrom (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions z p) (position : Nat) :
    List (Event z p a) → Option (Nat × FamilyFailure)
  | [] => none
  | e :: es => match eventFailure z p a e with
    | some failure => some (position, failure)
    | none => firstFailureFrom z p a (position + 1) es

theorem earlier_failure_never_replaced (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions z p) (xs ys : List (Event z p a)) (position : Nat)
    (failure : Nat × FamilyFailure)
    (h : firstFailureFrom z p a position xs = some failure) :
    firstFailureFrom z p a position (xs ++ ys) = some failure := by
  induction xs generalizing position with
  | nil => simp [firstFailureFrom] at h
  | cons e es ih =>
    change firstFailureFrom z p a position (e :: (es ++ ys)) = some failure
    cases he : eventFailure z p a e with
    | none =>
      rw [firstFailureFrom, he]
      have h' : firstFailureFrom z p a (position + 1) es = some failure := by
        simpa only [firstFailureFrom, he] using h
      exact ih (position + 1) h'
    | some f =>
      rw [firstFailureFrom, he]
      simpa only [firstFailureFrom, he] using h

theorem appended_history_preserves_first_failure (z : EdgePhases I)
    (p : OriginalFamilyParameters) (a : Permissions z p)
    (history : History z p a) (call : NativeCall z p a) (failure : Nat × FamilyFailure)
    (h : firstFailureFrom z p a 0 (entries z p a history) = some failure) :
    firstFailureFrom z p a 0 (entries z p a (.append history call)) = some failure :=
  earlier_failure_never_replaced z p a _ _ 0 failure h

/-- Concrete mixed declared order; this is an attempt history, not a proof
that a failed native operation or physical standing has been repaired. -/
def interleaved (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions z p) (q : ContractionInput z p) (permission : a.charged q)
    (e : OriginalFamilyUse I) (matrixPermission : a.matrix e)
    (fieldPermission : a.field p (neutralField p))
    (b : BoundaryInput (canonicalSource z p)) (boundaryPermission : a.boundary b) :
    History z p a :=
  .append (.append (.append (.append (.base .empty)
    (.charged q permission)) (.matrix e matrixPermission))
    (.field fieldPermission)) (.boundary b boundaryPermission)

theorem actual_interleaved_entries (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions z p) (q : ContractionInput z p) (permission : a.charged q)
    (e : OriginalFamilyUse I) (matrixPermission : a.matrix e)
    (fieldPermission : a.field p (neutralField p))
    (b : BoundaryInput (canonicalSource z p)) (boundaryPermission : a.boundary b) :
    entries z p a (interleaved z p a q permission e matrixPermission
      fieldPermission b boundaryPermission) =
      [.charged (evaluateContraction z p q permission),
       .matrix e matrixPermission (evalOriginalFamilyUse z p e),
       .field (evaluateField z p fieldPermission),
       .boundary b (nativeRecord z p (.append .empty e) b boundaryPermission)] := rfl

theorem actual_interleaved_failure_position (z : EdgePhases I)
    (p : OriginalFamilyParameters) (a : Permissions z p)
    (q : ContractionInput z p) (permission : a.charged q)
    (e : OriginalFamilyUse I) (matrixPermission : a.matrix e)
    (fieldPermission : a.field p (neutralField p))
    (b : BoundaryInput (canonicalSource z p)) (boundaryPermission : a.boundary b)
    (failure : FamilyFailure) (h : evalOriginalFamilyUse z p e = .error failure) :
    firstFailureFrom z p a 0 (entries z p a (interleaved z p a q permission
      e matrixPermission fieldPermission b boundaryPermission)) = some (1, failure) := by
  rw [actual_interleaved_entries]
  simp [firstFailureFrom, eventFailure, resultFailure, h]

theorem actual_nonmatrix_and_B_computations (z : EdgePhases I)
    (p : OriginalFamilyParameters) (a : Permissions z p)
    (q : ContractionInput z p) (permission : a.charged q)
    (fieldPermission : a.field p (neutralField p))
    (before : OriginalFamilyHistory z p)
    (b : BoundaryInput (canonicalSource z p)) (boundaryPermission : a.boundary b)
    (hE : 0 < b.energy) :
    (evaluateContraction z p q permission).request = q ∧
    (evaluateContraction z p q permission).permission = permission ∧
    (evaluateContraction z p q permission).value = contractionValue z p q ∧
    (evaluateField z p fieldPermission).permission = fieldPermission ∧
    (evaluateField z p fieldPermission).law = neutralField p ∧
    (evaluateField z p fieldPermission).mass = neutralMajoranaMass p.massScale ∧
    (nativeRecord z p before b boundaryPermission).authority = ⟨b, boundaryPermission⟩ ∧
    (nativeRecord z p before b boundaryPermission).status =
      .ok (.scalar (fieldBoundaryTrace z p b)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, entire_mass_recovered z p, rfl,
    original_B_from_actual_field z p b hE⟩

/-- An actual original domain failure, not a supplied failed-answer equation.
Only the original permission to attempt this exact call is received. -/
theorem concrete_zero_energy_failure_retained (z : EdgePhases I)
    (p : OriginalFamilyParameters) (a : Permissions z p)
    (q : ContractionInput z p) (permission : a.charged q)
    (matrixPermission : a.matrix (.generator (.propagation 1 0)))
    (fieldPermission : a.field p (neutralField p))
    (b : BoundaryInput (canonicalSource z p)) (boundaryPermission : a.boundary b) :
    firstFailureFrom z p a 0 (entries z p a (interleaved z p a q permission
      (.generator (.propagation 1 0)) matrixPermission fieldPermission b boundaryPermission)) =
      some (1, .parameterDomain) :=
  actual_interleaved_failure_position z p a q permission _ matrixPermission
    fieldPermission b boundaryPermission .parameterDomain
    ((original_propagation_energy_domain z p 1 0).mpr le_rfl)

end AASC.SMOriginalNeutralMixedHistory
