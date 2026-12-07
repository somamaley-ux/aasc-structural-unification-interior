import SSMOriginalNeutralBoundaryUse

/-! P0 preferred primitive-standing edition, section2.1/Theorem4.2 and
Proposition4.5, PDF7/14-15/17; FCGS-I Definition3.5, PDF8.
The original fixed-packet model constructs a recorded event by evaluation and
append, rather than receiving a completed SourceRecord or a readout equality.
Auth(q) retains the ORIGINAL source-owned permission/type-and-role witness
for this exact source/target/call, before evaluation. It is not a success or
complete-neutral-receipt certificate. Arbitrary Auth instances are not thereby
physically authorized. Positive authority existence and whole JCN/CN/OccN
remain unproved. Native parameter errors are not unavailable-source classifiers.
-/
noncomputable section
namespace AASC.SMOriginalNeutralBoundaryRecord

open AASCKleinGordon.StructuralSM.GenerationPacket
open AASC.SMOriginalNeutralBoundaryUse
set_option autoImplicit false

universe u v
variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Only diagnostics of the already evaluated native expression. In particular,
absence of an original source authority witness is not classified here. -/
def resultDiagnostics : FamilyResult I → List FamilyFailure
  | .ok _ => []
  | .error failure => [failure]

/-- A concrete instance of665's receiving record interface. Every recorded
event has an actual preceding native history, a retained same-call authority
and the evaluated status. There is no free record or successful-value callback.
The history's second component retains the full original call and authority;
its first component is the actual fixed-packet evaluated history. -/
def nativeRecords (z : EdgePhases I) (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    (Auth : BoundaryInput s → Type v) : SourceRecords s where
  Status := FamilyResult I
  Diagnostic := FamilyFailure
  History := OriginalFamilyHistory z p × (Σ q : BoundaryInput s, Auth q)
  Authority := Σ q : BoundaryInput s, Auth q
  Recorded := fun q status diagnostics history authority =>
    Σ before : OriginalFamilyHistory z p,
      Σ sourceAuthority : (Σ call : BoundaryInput s, Auth call),
        PLift (
          history = (.append before (boundaryExpression q), sourceAuthority) ∧
          authority = sourceAuthority ∧ sourceAuthority.1 = q ∧
          status = evalOriginalFamilyUse z p (boundaryExpression q) ∧
          diagnostics = resultDiagnostics status)
  Admitted := fun q status _diagnostics history authority =>
    authority.1 = q ∧ history.2 = authority ∧ 0 < q.energy ∧
      ∃ value : ℂ, status = .ok (.scalar value)

/-- The source record is actually constructed from its input, prior native
history and original authority. The reply is the existing evaluator's output.
No desired scalar value, finished record, admission or matching law is supplied. -/
def nativeRecord (z : EdgePhases I) (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    {Auth : BoundaryInput s → Type v} (history : OriginalFamilyHistory z p)
    (q : BoundaryInput s) (authority : Auth q) :
    SourceRecord (nativeRecords z p Auth) q where
  status := evalOriginalFamilyUse z p (boundaryExpression q)
  diagnostics := resultDiagnostics (evalOriginalFamilyUse z p (boundaryExpression q))
  history := (.append history (boundaryExpression q), ⟨q, authority⟩)
  authority := ⟨q, authority⟩
  actualRecord := ⟨history, ⟨⟨q, authority⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩⟩⟩⟩

theorem native_record_actual_status (z : EdgePhases I) (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    {Auth : BoundaryInput s → Type v} (history : OriginalFamilyHistory z p)
    (q : BoundaryInput s) (authority : Auth q) :
    (nativeRecord z p history q authority).status =
      evalOriginalFamilyUse z p (boundaryExpression q) := rfl

theorem native_record_retains_source_call_authority (z : EdgePhases I)
    (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    {Auth : BoundaryInput s → Type v} (history : OriginalFamilyHistory z p)
    (q : BoundaryInput s) (authority : Auth q) :
    (nativeRecord z p history q authority).authority = ⟨q, authority⟩ ∧
      (nativeRecord z p history q authority).history.2 = ⟨q, authority⟩ := ⟨rfl, rfl⟩

theorem native_record_written_event (z : EdgePhases I) (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    {Auth : BoundaryInput s → Type v} (history : OriginalFamilyHistory z p)
    (q : BoundaryInput s) (authority : Auth q) :
    originalFamilyEntries z p (nativeRecord z p history q authority).history.1 =
      originalFamilyEntries z p history ++
        [evaluateOriginalFamilyEvent z p (boundaryExpression q)] := rfl

/-- The actual old native events, including their failure outputs, remain a
prefix. A later successful call does not repair an earlier failed construction. -/
theorem native_record_preserves_history_prefix (z : EdgePhases I)
    (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    {Auth : BoundaryInput s → Type v} (history : OriginalFamilyHistory z p)
    (q : BoundaryInput s) (authority : Auth q) :
    (originalFamilyEntries z p history).IsPrefix
      (originalFamilyEntries z p (nativeRecord z p history q authority).history.1) :=
  originalFamilyHistory_append_prefix z p history (boundaryExpression q)

theorem native_record_positive_reply (z : EdgePhases I) (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    {Auth : BoundaryInput s → Type v} (history : OriginalFamilyHistory z p)
    (q : BoundaryInput s) (authority : Auth q) (hE : 0 < q.energy) :
    (nativeRecord z p history q authority).status =
      .ok (.scalar (AASC.SMOriginalNeutralSourceRoot.computedTrace (receiveInput p q))) :=
  original_boundary_expression_readout z p q hE

theorem native_record_success_diagnostics (z : EdgePhases I) (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    {Auth : BoundaryInput s → Type v} (history : OriginalFamilyHistory z p)
    (q : BoundaryInput s) (authority : Auth q) (hE : 0 < q.energy) :
    (nativeRecord z p history q authority).diagnostics = [] := by
  change resultDiagnostics (evalOriginalFamilyUse z p (boundaryExpression q)) = []
  rw [original_boundary_expression_readout z p q hE]
  rfl

/-- Current native admission is derived for the actual supplied source
authority and positive energy, rather than received as a completed guard. -/
theorem native_record_admitted (z : EdgePhases I) (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    {Auth : BoundaryInput s → Type v} (history : OriginalFamilyHistory z p)
    (q : BoundaryInput s) (authority : Auth q) (hE : 0 < q.energy) :
    SourceAdmitted (nativeRecord z p history q authority) :=
  ⟨rfl, rfl, hE, ⟨_, original_boundary_expression_readout z p q hE⟩⟩

/-- A licensed request may have an invalid mathematical parameter; this
records the original model's error, without classifying an unavailable use. -/
theorem native_record_energy_error (z : EdgePhases I) (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    {Auth : BoundaryInput s → Type v} (history : OriginalFamilyHistory z p)
    (q : BoundaryInput s) (authority : Auth q) (hE : q.energy ≤ 0) :
    (nativeRecord z p history q authority).status = .error .parameterDomain :=
  original_boundary_expression_energy_error z p q hE

theorem native_record_nonpositive_not_admitted (z : EdgePhases I)
    (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    {Auth : BoundaryInput s → Type v} (history : OriginalFamilyHistory z p)
    (q : BoundaryInput s) (authority : Auth q) (hE : q.energy ≤ 0) :
    ¬ SourceAdmitted (nativeRecord z p history q authority) := by
  intro admitted
  exact (not_lt_of_ge hE) admitted.2.2.1

/--665's assumed-record premise is eliminated at this concrete original
declared-model branch: a computed appended record now supplies it. Original
source authority itself, whole physical histories and CN/OccN are not produced. -/
theorem constructed_admitted_boundary_receipt (z : EdgePhases I)
    (p : OriginalFamilyParameters)
    {s : AASC.SMOriginalNeutralSourceRoot.OriginalWeakSource I}
    {Auth : BoundaryInput s → Type v} (history : OriginalFamilyHistory z p)
    (q : BoundaryInput s) (authority : Auth q) (hE : 0 < q.energy) :
    ∃ value : ℂ,
      evalOriginalFamilyUse z p (boundaryExpression q) = .ok (.scalar value) ∧
      AASC.SMOriginalNeutralSourceRoot.NativeReadoutGraph
        (receiveRecord p (nativeRecord z p history q authority)) value ∧
      recoverRecord p
        (AASC.SMOriginalNeutralSourceRoot.observe
          (receiveRecord p (nativeRecord z p history q authority))).original =
            ⟨q, nativeRecord z p history q authority⟩ ∧
      (originalFamilyEntries z p history).IsPrefix
        (originalFamilyEntries z p (nativeRecord z p history q authority).history.1) := by
  obtain ⟨value, evaluated, readback, recovered⟩ := admitted_source_use_receiving_square
    z p (nativeRecord z p history q authority)
    (native_record_admitted z p history q authority hE) hE
  exact ⟨value, evaluated, readback, recovered,
    native_record_preserves_history_prefix z p history q authority⟩

end AASC.SMOriginalNeutralBoundaryRecord
