import SSMOriginalOperationDiagnostics

/-! CSP-S Def2.1/2.4 and Th2.5, CSP-R Th3.5: the sequential receiving leg.
Construct the ordered relational graph from the SAME original Application
receipts, joining at the literal classified result frame. A query word alone
does not supply an application, physical license, standing or continuation.
Every raw receipt, intrinsic endpoint, original call/action and same-result
boundary extraction remains in the graph. No raw output is selected.
Prefix statuses are original observations at completed native prefixes, not a
new first-failure classifier. No new standing-history admission is inferred.
Mixed/shared-input networks, full original target coverage, algebraic/context
quotient descent, PSM6 RedRep, Mraw and the encompassing root remain separate. -/
namespace AASC.SMOriginalSequentialContext
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMOperationDiagnostics
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}

abbrev Request (p : Protocol R) := Σ r, p.AD r

def nextFrame (p : Protocol R) {s : SourceFrame R} {r : LedgerRole} {q : p.AD r}
    (entry : Application p s r q) : SourceFrame R :=
  ⟨p.target s r q entry.domain, p.targetParticle s r q entry.domain,
    entry.result.context, entry.result.response⟩

/-- The complete ordered graph, with no functionalization of a relation. -/
inductive Run (p : Protocol R) : List (Request p) → SourceFrame R → SourceFrame R → Type where
  | nil (s : SourceFrame R) : Run p [] s s
  | cons {head : Request p} {tail : List (Request p)} {s t : SourceFrame R}
      (entry : Application p s head.1 head.2)
      (rest : Run p tail (nextFrame p entry) t) : Run p (head :: tail) s t

variable (p : Protocol R)

def appendRun {xs ys : List (Request p)} {s m t : SourceFrame R}
    (left : Run p xs s m) (right : Run p ys m t) : Run p (xs ++ ys) s t :=
  match left with
  | .nil _ => right
  | .cons entry rest => .cons entry (appendRun rest right)

abbrev SplitRun (xs ys : List (Request p)) (s t : SourceFrame R) :=
  Σ m : SourceFrame R, Run p xs s m × Run p ys m t

def splitRun (xs : List (Request p)) {ys : List (Request p)}
    {s t : SourceFrame R} (run : Run p (xs ++ ys) s t) : SplitRun p xs ys s t :=
  match xs, run with
  | [], run => ⟨s, .nil s, run⟩
  | _ :: xs, .cons entry rest =>
      let parts := splitRun xs rest
      ⟨parts.1, .cons entry parts.2.1, parts.2.2⟩

theorem graft_after_split (xs : List (Request p)) {ys : List (Request p)}
    {s t : SourceFrame R} (run : Run p (xs ++ ys) s t) :
    appendRun p (splitRun p xs run).2.1 (splitRun p xs run).2.2 = run := by
  induction xs generalizing s with
  | nil => rfl
  | cons head xs ih =>
    cases run with
    | cons entry rest =>
      exact congrArg
        (fun z : Run p (xs ++ ys) (nextFrame p entry) t => Run.cons entry z)
        (ih rest)

theorem split_after_graft {xs ys : List (Request p)} {s m t : SourceFrame R}
    (left : Run p xs s m) (right : Run p ys m t) :
    splitRun p xs (appendRun p left right) = ⟨m,left,right⟩ := by
  induction left with
  | nil => rfl
  | @cons head tail s0 m0 entry rest ih =>
    exact congrArg
      (fun parts : SplitRun p tail ys (nextFrame p entry) t =>
        (⟨parts.1, Run.cons entry parts.2.1, parts.2.2⟩ :
          SplitRun p (head :: tail) ys s0 t))
      (ih right)

/-- Exact middle incidence and all receipt data, not marginal response agreement. -/
def graftingEquiv (xs ys : List (Request p)) (s t : SourceFrame R) :
    Run p (xs ++ ys) s t ≃ SplitRun p xs ys s t where
  toFun := splitRun p xs
  invFun := fun parts => appendRun p parts.2.1 parts.2.2
  left_inv := graft_after_split p xs
  right_inv := by
    intro parts
    rcases parts with ⟨m,left,right⟩
    exact split_after_graft p left right

def headApplication {head : Request p} {tail : List (Request p)} {s t : SourceFrame R}
    (run : Run p (head :: tail) s t) : Application p s head.1 head.2 :=
  match run with | .cons entry _ => entry

def tailRun {head : Request p} {tail : List (Request p)} {s t : SourceFrame R}
    (run : Run p (head :: tail) s t) :
    Run p tail (nextFrame p (headApplication p run)) t :=
  match run with | .cons _ rest => rest

theorem original_head_and_tail_recover_every_receipt {head : Request p}
    {tail : List (Request p)} {s t : SourceFrame R} (run : Run p (head :: tail) s t) :
    Run.cons (headApplication p run) (tailRun p run) = run := by
  cases run
  rfl

theorem no_run_without_original_application {head : Request p}
    {tail : List (Request p)} {s t : SourceFrame R}
    (absent : ¬ Nonempty (Application p s head.1 head.2)) :
    ¬ Nonempty (Run p (head :: tail) s t) :=
  fun ⟨run⟩ => absent ⟨headApplication p run⟩

theorem no_run_without_original_request {head : Request p}
    {tail : List (Request p)} {s t : SourceFrame R}
    (absent : ¬ Nonempty (p.Domain s head.1 head.2)) :
    ¬ Nonempty (Run p (head :: tail) s t) :=
  fun ⟨run⟩ => absent ⟨(headApplication p run).domain⟩

/-- Status at a completed pre. The suffix is retained syntax, never evaluated
by this observation. No status is relabelled as failed, unlicensed or zero. -/
abbrev PrefixStatus (queries : List (Request p)) (s : SourceFrame R)
    (observed : Request p) (status : p.Status observed.1 observed.2) :=
  Σ pre : List (Request p), Σ suffix : List (Request p), Σ mid : SourceFrame R,
    PLift (queries = pre ++ observed :: suffix) × Run p pre s mid ×
      Σ entry : StatusReceipt p mid observed.1 observed.2,
        PLift ((p.statusEq observed.1 observed.2).r entry.status status)

def retainOriginalPrefixStatus {pre : List (Request p)} {s mid : SourceFrame R}
    (run : Run p pre s mid) (observed : Request p)
    (entry : StatusReceipt p mid observed.1 observed.2) (suffix : List (Request p)) :
    PrefixStatus p (pre ++ observed :: suffix) s observed entry.status :=
  ⟨pre,suffix,mid,⟨rfl⟩,run,entry,⟨(p.statusEq observed.1 observed.2).refl _⟩⟩

theorem prefix_status_has_original_path_and_status {queries : List (Request p)}
    {s : SourceFrame R} {observed : Request p} {status : p.Status observed.1 observed.2}
    (receipt : PrefixStatus p queries s observed status) :
    ∃ pre suffix mid, queries = pre ++ observed :: suffix ∧
      Nonempty (Run p pre s mid) ∧ (read p mid observed.1 observed.2).status status := by
  rcases receipt with ⟨pre,suffix,mid,eq,run,entry,related⟩
  exact ⟨pre,suffix,mid,eq.down,⟨run⟩,⟨entry,related⟩⟩

theorem prefix_status_exactly_original_support {queries : List (Request p)}
    {s : SourceFrame R} {observed : Request p} {status : p.Status observed.1 observed.2} :
    Nonempty (PrefixStatus p queries s observed status) ↔
      ∃ pre suffix mid, queries = pre ++ observed :: suffix ∧
        Nonempty (Run p pre s mid) ∧ (read p mid observed.1 observed.2).status status := by
  constructor
  · rintro ⟨receipt⟩
    exact prefix_status_has_original_path_and_status p receipt
  · rintro ⟨pre,suffix,mid,eq,⟨run⟩,⟨entry,related⟩⟩
    exact ⟨⟨pre,suffix,mid,⟨eq⟩,run,entry,related⟩⟩

variable (G : NativeFamily (programme p))

def originalSeedApplication (rep : NativeRep G) :
    Application p (inputFrame R rep.index rep.source) rep.role rep.query :=
  toApplication p rep.entry

theorem seed_result_is_same_native_output (rep : NativeRep G) :
    nextFrame p (originalSeedApplication p G rep) = outputFrame p G rep := rfl

/-- Same whole seed, followed by an actual original relational path. The final
frame need not be an input occurrence of any formation. No new alpha is made. -/
structure NativeContextUse where
  seed : NativeRep G
  queries : List (Request p)
  final : SourceFrame R
  continuation : Run p queries (outputFrame p G seed) final

def nativeContextPath (ctxUse : NativeContextUse p G) :
    Run p (⟨ctxUse.seed.role,ctxUse.seed.query⟩ :: ctxUse.queries)
      (inputFrame R ctxUse.seed.index ctxUse.seed.source) ctxUse.final :=
  .cons (originalSeedApplication p G ctxUse.seed) ctxUse.continuation

theorem seeded_head_is_same_original_application (ctxUse : NativeContextUse p G) :
    headApplication p (nativeContextPath p G ctxUse) = originalSeedApplication p G ctxUse.seed := rfl

def originalSingleUse (rep : NativeRep G) : NativeContextUse p G :=
  ⟨rep,[],outputFrame p G rep,.nil _⟩

def contextDiagnosticPort : AASC.SMWholeResidualClass.Port (NativeContextUse p G) where
  Probe := Σ r, p.AD r
  Answer := fun q => DiagnosticReply p q.1 q.2
  answerEq := fun q => diagnosticEq p q.1 q.2
  read := fun ctxUse q => diagnosticRead p ctxUse.final q.1 q.2

theorem original_single_use_port_is_same_accepted_output (rep : NativeRep G)
    (r : LedgerRole) (q : p.AD r) :
    (contextDiagnosticPort p G).reply (originalSingleUse p G rep) ⟨r,q⟩ =
      (outputDiagnosticPort p G).reply rep ⟨r,q⟩ := rfl

theorem context_port_retains_original_request_incidence (ctxUse : NativeContextUse p G)
    (r : LedgerRole) (q : p.AD r) :
    ((contextDiagnosticPort p G).read ctxUse ⟨r,q⟩).admittedRequest ↔
      Nonempty (p.Domain ctxUse.final r q) := Iff.rfl

theorem context_port_reports_original_status (ctxUse : NativeContextUse p G)
    (r : LedgerRole) (q : p.AD r) (entry : StatusReceipt p ctxUse.final r q) :
    ((contextDiagnosticPort p G).read ctxUse ⟨r,q⟩).reply.status entry.status :=
  actual_source_status_is_reported p _ _ _ entry

end AASC.SMOriginalSequentialContext
