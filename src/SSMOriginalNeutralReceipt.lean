import SSMOriginalNeutralContextTransport

/-! FCGS-I Definitions3.4-3.5/Theorem3.6 (preferred PDF8-9), receiving
P0 Theorem4.2/Propositions4.3-4.5. The candidate universe is the existing
C-intrinsic source, formed BEFORE assignments. JCN below is an explicit
same-packet conjunction; its canonical compatibility proof is constructed from the original primitive licences below.

Original source/type/role permissions remain inputs at their actual requests.
They contain no successful value, occupation equality or JCN certificate.
The registered repertoire is the actual672 SourceName/626 programme, including
its failed native uses, full source receipts and executed-prefix permission
fibres. No arbitrary physical continuation or authority producer is claimed.
Primitive standing/count and CSP-S current/ancestor restrictions are separate.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators ComplexOrder MatrixOrder
namespace AASC.SMOriginalNeutralReceipt

open AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.GradedGauge
open AASCKleinGordon.StructuralSM.ActualGauge
open AASCKleinGordon.StructuralSM.InvariantTrilinears
open AASC.SMOriginalNeutralSourceRoot
open AASC.SMOriginalNeutralBoundaryUse
open AASC.SMOriginalNeutralBoundaryRecord
open AASC.SMOriginalNeutralCanonicalCore
open AASC.SMOriginalNeutralComparison
open AASC.SMOriginalNeutralInventory
open AASC.SMOriginalNeutralField
open AASC.SMOriginalNeutralMixedHistory
open AASC.SMOriginalNeutralContextTransport
open AASC.SMOriginalNetworkCoverage

variable {I T : Type} [Fintype I] [DecidableEq I]

/-- The original source universe is formed before assignments, not from a component count. -/
abbrev CandN (z : EdgePhases I) (p : OriginalFamilyParameters) := CanonicalCandidate z p

/-- This is the original FULL canonical C-endpoint target, not generic partial ROC assignments.
Target coverage is coverage of that original endpoint inventory. Full
rooted coverage follows below from667's actual source-exhaustion theorem. -/
structure EligiblePreassignment (z : EdgePhases I) (p : OriginalFamilyParameters) where
  Carrier : Type
  finite : Fintype Carrier
  assign : Carrier → CandN z p
  injective : Function.Injective assign
  targetCoverage : ∀ endpoint : LeptonEndpoint I, ∃ i, (assign i).endpoint = endpoint

def canonicalPreassignment (z : EdgePhases I) (p : OriginalFamilyParameters) :
    EligiblePreassignment z p where
  Carrier := I
  finite := inferInstance
  assign := canonicalCandidateEquiv z p
  injective := (canonicalCandidateEquiv z p).injective
  targetCoverage endpoint := ⟨leptonEndpointEquiv.symm endpoint,
    leptonEndpointEquiv.apply_symm_apply endpoint⟩

theorem eligible_covers_source (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : EligiblePreassignment z p) : Function.Surjective a.assign := by
  intro r
  obtain ⟨i, hi⟩ := a.targetCoverage r.endpoint
  refine ⟨i, ?_⟩
  calc
    a.assign i = originalIncidence (canonicalSource z p) (a.assign i).endpoint :=
      canonical_candidate_exhaustion z p (a.assign i)
    _ = originalIncidence (canonicalSource z p) r.endpoint := congrArg _ hi
    _ = r := (canonical_candidate_exhaustion z p r).symm

theorem canonical_assignment_is_original (z : EdgePhases I)
    (p : OriginalFamilyParameters) (i : I) :
    (canonicalPreassignment z p).assign i = originalRootMap (canonicalSource z p) i := rfl

/-- Pointwise phase status only: this is NOT a prerequisite on the current
realized value for the original family-capability receipt. Not a count or finished joint receipt.
Reversal-sensitive CP is not imposed when the source duty does not demand it. -/
def LiveCircuit (z : EdgePhases I) : Prop :=
  ∃ i j k : I, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ trianglePhase z i j k ≠ 1

/-- Registration is a typed use of the ACTUAL672 inventory. It receives no
operation, output, diagnostic or coverage callback. Sharing/order are626's. -/
structure RegisteredUse (z : EdgePhases I) (p : OriginalFamilyParameters) where
  out : SourceSort
  inputs : List SourceSort
  program : Program (sourceInventory z p) out inputs
  arguments : Environment (sourceInventory z p) inputs

def useSignature (z : EdgePhases I) (p : OriginalFamilyParameters)
    (q : RegisteredUse z p) : ProgramResult (sourceInventory z p) q.out :=
  evaluateProgram (sourceInventory z p) q.program q.arguments

def registeredPrimitive (z : EdgePhases I) (p : OriginalFamilyParameters)
    (g : SourceName I) (xs : SourceArgs z p g) : RegisteredUse z p where
  out := sourceOutput g
  inputs := []
  program := .call g (fun i => .fixed (xs i)) (.done (.reference .here))
  arguments := ()

theorem registered_success_exact (z : EdgePhases I) (p : OriginalFamilyParameters)
    (g : SourceName I) (xs : SourceArgs z p g) (value : SourceValue z p (sourceOutput g))
    (h : sourceResult z p g xs = .ok value) :
    useSignature z p (registeredPrimitive z p g xs) = .inr value := by
  change (if hd : ∃ x, sourceResult z p g xs = .ok x then
    (Sum.inr (resultValue (sourceResult z p g xs) hd) :
      ProgramResult (sourceInventory z p) (sourceOutput g))
    else .inl (0, ⟨g, resultError (sourceResult z p g xs) hd⟩)) = _
  rw [dif_pos ⟨value, h⟩]
  change (Sum.inr (resultValue (sourceResult z p g xs) _) :
    ProgramResult (sourceInventory z p) (sourceOutput g)) = Sum.inr value
  apply congrArg Sum.inr
  have hv : ∃ x, sourceResult z p g xs = Except.ok x := ⟨value, h⟩
  have e := resultValue_readback (sourceResult z p g xs) hv
  exact Except.ok.inj (e.symm.trans h)

theorem registered_failure_exact (z : EdgePhases I) (p : OriginalFamilyParameters)
    (g : SourceName I) (xs : SourceArgs z p g) (failure : FamilyFailure)
    (h : sourceResult z p g xs = .error failure) :
    useSignature z p (registeredPrimitive z p g xs) = .inl (0, ⟨g, failure⟩) := by
  have hd : ¬ ∃ x, sourceResult z p g xs = .ok x := by
    rintro ⟨x, hx⟩; rw [h] at hx; cases hx
  change (if hd : ∃ x, sourceResult z p g xs = .ok x then
    (Sum.inr (resultValue (sourceResult z p g xs) hd) :
      ProgramResult (sourceInventory z p) (sourceOutput g))
    else .inl (0, ⟨g, resultError (sourceResult z p g xs) hd⟩)) = _
  rw [dif_neg hd]
  have extract (r : Except FamilyFailure (SourceValue z p (sourceOutput g)))
      (hr : r = .error failure) (hn : ¬ ∃ x, r = .ok x) :
      resultError r hn = failure := by
    cases r with
    | error e => exact Except.error.inj hr
    | ok value => cases hr
  exact congrArg (fun e : FamilyFailure =>
    (Sum.inl (0, ⟨g, e⟩) : ProgramResult (sourceInventory z p) (sourceOutput g)))
    (extract (sourceResult z p g xs) h hd)

/-- Original permissions on the SAME source. The four old native branches
are identified with their actual request fibres, rather than detached new
permissions. Other declared primitive licences are received source fibres;
neither their population nor their physical authority is inferred. -/
def sourcePermission (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p)
    (primitive : (g : SourceName I) → SourceArgs z p g → Type) :
    (g : SourceName I) → SourceArgs z p g → Type
  | .originalUse e, _ => a.matrix e
  | .contraction, xs => a.charged ⟨xs 0,
      (fieldCoordinates z p).symm (xs 1), (fieldCoordinates z p).symm (xs 2)⟩
  | .neutralLaw, _ => a.field p (neutralField p)
  | .boundaryRead, xs => a.boundary (xs 0)
  | g, xs => primitive g xs

theorem registered_original_operation (z : EdgePhases I) (p : OriginalFamilyParameters)
    (e : OriginalFamilyUse I) (xs : SourceArgs z p (.originalUse e)) :
    sourceResult z p (.originalUse e) xs = evalOriginalFamilyUse z p e := rfl

theorem registered_contraction_operation (z : EdgePhases I) (p : OriginalFamilyParameters)
    (xs : SourceArgs z p .contraction) :
    sourceResult z p .contraction xs = .ok (contractionValue z p
      ⟨xs 0, (fieldCoordinates z p).symm (xs 1), (fieldCoordinates z p).symm (xs 2)⟩) := by
  simp only [sourceResult, contractionValue, rootedContraction,
    LinearEquiv.apply_symm_apply]

theorem registered_field_operation (z : EdgePhases I) (p : OriginalFamilyParameters)
    (xs : SourceArgs z p .neutralLaw) :
    sourceResult z p .neutralLaw xs = .ok (neutralField p) := rfl

theorem registered_boundary_operation (z : EdgePhases I) (p : OriginalFamilyParameters)
    (xs : SourceArgs z p .boundaryRead) :
    sourceResult z p .boundaryRead xs = evalOriginalFamilyUse z p (boundaryExpression (xs 0)) := rfl

/-- Complete-signature observers may read products, aggregates and typed
dispositions of the registered results. They introduce no new physical call. -/
theorem registered_observer_transport (z : EdgePhases I) (p : OriginalFamilyParameters)
    (mark : T ≃ I) (q : RegisteredUse z p) {A : Type}
    (read : ProgramResult (markedInventory z p mark) q.out → A) :
    read (evaluateProgram (markedInventory z p mark)
      (pulledProgram (sourceInventory z p) _ (sourceMark z p mark) q.program)
      (pulledEnvironment (sourceInventory z p) _ (sourceMark z p mark) q.arguments)) =
      read (pulledResult (sourceInventory z p) _ (sourceMark z p mark)
        (useSignature z p q)) :=
  congrArg read (concrete_generated_context_transport z p mark q.program q.arguments)

def GeneratedTransport (z : EdgePhases I) (p : OriginalFamilyParameters) : Prop :=
  ∀ (T : Type) (mark : T ≃ I) (q : RegisteredUse z p),
    evaluateProgram (markedInventory z p mark)
      (pulledProgram (sourceInventory z p) _ (sourceMark z p mark) q.program)
      (pulledEnvironment (sourceInventory z p) _ (sourceMark z p mark) q.arguments) =
      pulledResult (sourceInventory z p) _ (sourceMark z p mark) (useSignature z p q)

theorem constructed_generated_transport (z : EdgePhases I) (p : OriginalFamilyParameters) :
    GeneratedTransport z p := fun _ mark q =>
  concrete_generated_context_transport z p mark q.program q.arguments


theorem complete_registered_signature_transport (z : EdgePhases I) (p : OriginalFamilyParameters)
    (mark : T ≃ I) :
    (fun q : RegisteredUse z p => evaluateProgram (markedInventory z p mark)
      (pulledProgram (sourceInventory z p) _ (sourceMark z p mark) q.program)
      (pulledEnvironment (sourceInventory z p) _ (sourceMark z p mark) q.arguments)) =
    (fun q : RegisteredUse z p => pulledResult (sourceInventory z p) _ (sourceMark z p mark)
      (useSignature z p q)) := by
  funext q
  exact constructed_generated_transport z p T mark q

theorem complete_registered_observation_transport (z : EdgePhases I) (p : OriginalFamilyParameters)
    (mark : T ≃ I) {A : Type}
    (observe : ((q : RegisteredUse z p) → ProgramResult (markedInventory z p mark) q.out) → A) :
    observe (fun q => evaluateProgram (markedInventory z p mark)
      (pulledProgram (sourceInventory z p) _ (sourceMark z p mark) q.program)
      (pulledEnvironment (sourceInventory z p) _ (sourceMark z p mark) q.arguments)) =
    observe (fun q => pulledResult (sourceInventory z p) _ (sourceMark z p mark) (useSignature z p q)) :=
  congrArg observe (complete_registered_signature_transport z p mark)

def PermissionTransport (z : EdgePhases I) (p : OriginalFamilyParameters)
    (Permit : (g : SourceName I) → SourceArgs z p g → Type) : Prop :=
  ∀ (T : Type) (mark : T ≃ I) (q : RegisteredUse z p),
    programAuthority (markedInventory z p mark) (markedPermission z p mark Permit)
      (pulledProgram (sourceInventory z p) _ (sourceMark z p mark) q.program)
      (pulledEnvironment (sourceInventory z p) _ (sourceMark z p mark) q.arguments) =
      programAuthority (sourceInventory z p) Permit q.program q.arguments

theorem constructed_permission_transport (z : EdgePhases I) (p : OriginalFamilyParameters)
    (Permit : (g : SourceName I) → SourceArgs z p g → Type) :
    PermissionTransport z p Permit := fun _ mark q =>
  concrete_generated_authority_transport z p mark Permit q.program q.arguments

def assignedBoundary (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : EligiblePreassignment z p) (i j : a.Carrier) (L E : ℝ) :=
  canonicalBoundaryInput z p (rootIndex z p (a.assign i)) (rootIndex z p (a.assign j)) L E

theorem canonical_boundary_same_call (z : EdgePhases I) (p : OriginalFamilyParameters)
    (i j : I) (L E : ℝ) :
    assignedBoundary z p (canonicalPreassignment z p) i j L E =
      canonicalBoundaryInput z p i j L E := by
  simp only [assignedBoundary, canonicalPreassignment, root_index_apply]

/-- One common positive witnessing length and all actual source-call permissions.
No successful record/readout equation is received. Those records are computed. -/
structure CommonBoundary (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p) (s : EligiblePreassignment z p) (E : ℝ) where
  length : ℝ
  positiveLength : 0 < length
  positiveEnergy : 0 < E
  permission : ∀ i j, a.boundary (assignedBoundary z p s i j length E)
  participation : ∀ i j : s.Carrier, i ≠ j →
    0 < neutralTransferProbability (boundaryTime p.massScale length E)
      (rootIndex z p (s.assign i)) (rootIndex z p (s.assign j))

theorem constructed_common_boundary [Nonempty I] (z : EdgePhases I)
    (p : OriginalFamilyParameters) (a : Permissions.{0,0,0,0,0} z p)
    (licensed : ∀ (i j : I) (L E : ℝ), 0 < L → 0 < E →
      a.boundary (canonicalBoundaryInput z p i j L E)) (E : ℝ) (hE : 0 < E) :
    Nonempty (CommonBoundary z p a (canonicalPreassignment z p) E) := by
  obtain ⟨L, hL, positive⟩ := neutralBoundary_positive_transfer
    (I := I) p.massScale E p.massScale_pos hE
  refine ⟨⟨L, hL, hE, ?_, ?_⟩⟩
  · intro i j
    rw [canonical_boundary_same_call]
    exact licensed i j L E hL hE
  · intro i j hij
    simpa only [canonicalPreassignment, root_index_apply] using positive i j hij


/-- The mandatory original M/F/C-endpoint uses are fixed by the source,
independently of any optional derived-use family supplied below. -/
inductive RequiredMatrix (z : EdgePhases I) (p : OriginalFamilyParameters) where
  | up | down | chargedLepton | weinberg
  | lepton (endpoint : LeptonEndpoint I)
  | pair (r s : CandN z p) (distinct : r ≠ s)
  | triangle (r s t : CandN z p) (rs : r ≠ s) (st : s ≠ t) (tr : t ≠ r)

def requiredMatrixUse (z : EdgePhases I) (p : OriginalFamilyParameters) :
    RequiredMatrix z p → OriginalFamilyUse I
  | .up => .generator .up
  | .down => .generator .down
  | .chargedLepton => .generator .chargedLepton
  | .weinberg => .generator .weinberg
  | .lepton endpoint => .generator (.leptonProjection endpoint)
  | .pair r s _ => pairQuestion z p r s
  | .triangle r s t _ _ _ => loopQuestion z p r s t

def chargedArguments (z : EdgePhases I) (p : OriginalFamilyParameters)
    (q : ContractionInput z p) : SourceArgs z p .contraction :=
  fun i => Fin.cases q.higgs
    (fun j => Fin.cases (fieldCoordinates z p q.left)
      (fun k => Fin.cases (fieldCoordinates z p q.right) (fun h => Fin.elim0 h) k) j) i

/-- Original type/role licence INDEX, not an assumed compatibility theorem.
The constructor fixes the actual carriers, representation, laws, source and
required request domain. The original source owns the licence family over
these data; no arbitrary witness is promoted to a physical authority theorem. -/
structure TypeRoleDatum (I : Type) [Fintype I] [DecidableEq I] where
  phases : EdgePhases I
  parameters : OriginalFamilyParameters
  representation : SMGroup → ActualFieldTuple I → ActualFieldTuple I
  charged : ChargedSM.YukawaParameters I
  neutral : ChargedSM.LawAlgebra I
  weakSource : OriginalWeakSource.{0,0,0,0} I
  permissions : Permissions.{0,0,0,0,0} phases parameters
  primitive : (g : SourceName I) → SourceArgs phases parameters g → Type
  matrixRequests : RequiredMatrix phases parameters → OriginalFamilyUse I
  ChargedDomain : Type
  chargedRequests : ChargedDomain → ContractionInput phases parameters
  ExtraDomain : Type
  extraRequests : ExtraDomain → RegisteredUse phases parameters

def typeRoleDatum (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p)
    (primitive : (g : SourceName I) → SourceArgs z p g → Type)
    {K X : Type} (charged : K → ContractionInput z p)
    (extra : X → RegisteredUse z p) : TypeRoleDatum I where
  phases := z
  parameters := p
  representation := fun g x => actualFieldRepresentation I g x
  charged := chargedParameters z
  neutral := neutralField p
  weakSource := canonicalSource z p
  permissions := a
  primitive := primitive
  matrixRequests := requiredMatrixUse z p
  ChargedDomain := K
  chargedRequests := charged
  ExtraDomain := X
  extraRequests := extra

/-- The ORIGINAL received source entry at its actual pre-evaluation operands.
No JCN, successful-value equality, occupation, count, or output matching occurs
among its fields. The mandatory uses cannot be erased by an empty optional
family. Additional required programmes retain their actual prefix authority;
there is no permission demand for every latent programme/arbitrary argument. -/
structure RequiredUseLicences (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p)
    (primitive : (g : SourceName I) → SourceArgs z p g → Type)
    (RoleLicence : TypeRoleDatum I → Type) where
  matrix : ∀ m : RequiredMatrix z p, a.matrix (requiredMatrixUse z p m)
  field : a.field p (neutralField p)
  ChargedDomain : Type
  chargedNonempty : Nonempty ChargedDomain
  chargedRequest : ChargedDomain → ContractionInput z p
  charged : ∀ k, a.charged (chargedRequest k)
  ExtraDomain : Type
  extraRequest : ExtraDomain → RegisteredUse z p
  extra : ∀ x, programAuthority (sourceInventory z p)
    (sourcePermission z p a primitive) (extraRequest x).program (extraRequest x).arguments
  typeRole : RoleLicence (typeRoleDatum z p a primitive chargedRequest extraRequest)

variable {RoleLicence : TypeRoleDatum I → Type}

theorem required_charged_native_binding (z : EdgePhases I) (p : OriginalFamilyParameters)
    (q : ContractionInput z p) :
    sourceResult z p .contraction (chargedArguments z p q) = .ok (contractionValue z p q) := by
  rw [registered_contraction_operation]
  change (Except.ok (contractionValue z p
    ⟨q.higgs, (fieldCoordinates z p).symm (fieldCoordinates z p q.left),
      (fieldCoordinates z p).symm (fieldCoordinates z p q.right)⟩) : Except FamilyFailure ℂ) =
    Except.ok (contractionValue z p q)
  simp only [LinearEquiv.symm_apply_apply]

theorem required_matrix_native_binding (z : EdgePhases I) (p : OriginalFamilyParameters)
    (m : RequiredMatrix z p) (xs : SourceArgs z p (.originalUse (requiredMatrixUse z p m))) :
    sourceResult z p (.originalUse (requiredMatrixUse z p m)) xs =
      evalOriginalFamilyUse z p (requiredMatrixUse z p m) := rfl

theorem required_source_permissions_nonvacuous (z : EdgePhases I)
    (p : OriginalFamilyParameters) {a : Permissions.{0,0,0,0,0} z p}
    {primitive : (g : SourceName I) → SourceArgs z p g → Type}
    (source : RequiredUseLicences z p a primitive RoleLicence) :
    Nonempty (a.field p (neutralField p)) ∧
      (∃ q : ContractionInput z p, Nonempty (a.charged q)) ∧
      (∀ m : RequiredMatrix z p, Nonempty (a.matrix (requiredMatrixUse z p m))) := by
  obtain ⟨k⟩ := source.chargedNonempty
  exact ⟨⟨source.field⟩, ⟨source.chargedRequest k, ⟨source.charged k⟩⟩,
    fun m => ⟨source.matrix m⟩⟩


/-- Original architectural Ω operands at a separately admitted witness phase.
Both entries use the SAME fixed original RoleLicence family and construction
I,p. There is no transfer of the current point's authority or numerical data.
No live/CP condition is imposed on the current realized z. -/
structure CircuitOperands (p : OriginalFamilyParameters) (RoleLicence : TypeRoleDatum I → Type) where
  i : I
  j : I
  k : I
  ij : i ≠ j
  jk : j ≠ k
  ki : k ≠ i
  permissions : Permissions.{0,0,0,0,0} (omegaPhases i j ij) p
  primitive : (g : SourceName I) → SourceArgs (omegaPhases i j ij) p g → Type
  source : RequiredUseLicences (omegaPhases i j ij) p permissions primitive RoleLicence
  boundary : ∀ (a b : I) (L E : ℝ), 0 < L → 0 < E →
    permissions.boundary (canonicalBoundaryInput (omegaPhases i j ij) p a b L E)

def circuitPhase (p : OriginalFamilyParameters) (c : CircuitOperands (I := I) p RoleLicence) :=
  omegaPhases c.i c.j c.ij

def circuitLoop (p : OriginalFamilyParameters) (c : CircuitOperands (I := I) p RoleLicence) :=
  loopQuestion (circuitPhase p c) p
    (canonicalCandidateEquiv (circuitPhase p c) p c.i)
    (canonicalCandidateEquiv (circuitPhase p c) p c.j)
    (canonicalCandidateEquiv (circuitPhase p c) p c.k)

def circuitLoopValue (p : OriginalFamilyParameters) (c : CircuitOperands (I := I) p RoleLicence) :=
  loopValue (circuitPhase p c) p
    (canonicalCandidateEquiv (circuitPhase p c) p c.i)
    (canonicalCandidateEquiv (circuitPhase p c) p c.j)
    (canonicalCandidateEquiv (circuitPhase p c) p c.k)

theorem circuit_loop_value_constructed (p : OriginalFamilyParameters)
    (c : CircuitOperands (I := I) p RoleLicence) : circuitLoopValue p c = Complex.I :=
  omega_loop_constructed p c.i c.j c.k c.ij c.jk c.ki

theorem circuit_loop_native_constructed (p : OriginalFamilyParameters)
    (c : CircuitOperands (I := I) p RoleLicence) :
    evalOriginalFamilyUse (circuitPhase p c) p (circuitLoop p c) = .ok (.scalar Complex.I) := by
  unfold circuitLoop
  rw [loop_question_actual]
  change (Except.ok (.scalar (circuitLoopValue p c)) : FamilyResult I) = .ok (.scalar Complex.I)
  rw [circuit_loop_value_constructed]

/-- This positive capability is an OUTPUT. Its source/permissions are retained
at the actual witness point. It is not pooled with current CandN/OccN. -/
structure FamilyCircuitCapability (p : OriginalFamilyParameters)
    (RoleLicence : TypeRoleDatum I → Type) (E : ℝ) where
  operands : CircuitOperands p RoleLicence
  loopActual : evalOriginalFamilyUse (circuitPhase p operands) p (circuitLoop p operands) =
    .ok (.scalar Complex.I)
  loopNonzero : circuitLoopValue p operands ≠ 1
  reversal : ¬ ResponseWeakCP (circuitPhase p operands)
  loopPermission : operands.permissions.matrix (circuitLoop p operands)
  boundary : Nonempty (CommonBoundary (circuitPhase p operands) p operands.permissions
    (canonicalPreassignment (circuitPhase p operands) p) E)

def constructed_family_capability [Nonempty I] (p : OriginalFamilyParameters)
    (c : CircuitOperands (I := I) p RoleLicence) (E : ℝ) (hE : 0 < E) :
    FamilyCircuitCapability p RoleLicence E where
  operands := c
  loopActual := circuit_loop_native_constructed p c
  loopNonzero := by
    rw [circuit_loop_value_constructed]
    intro h
    have hIm := congrArg Complex.im h
    norm_num at hIm
  reversal := omega_not_weakCP c.i c.j c.k c.ij c.jk c.ki
  loopPermission := c.source.matrix (.triangle
    (canonicalCandidateEquiv (circuitPhase p c) p c.i)
    (canonicalCandidateEquiv (circuitPhase p c) p c.j)
    (canonicalCandidateEquiv (circuitPhase p c) p c.k)
    ((canonicalCandidateEquiv _ p).injective.ne c.ij)
    ((canonicalCandidateEquiv _ p).injective.ne c.jk)
    ((canonicalCandidateEquiv _ p).injective.ne c.ki))
  boundary := constructed_common_boundary (circuitPhase p c) p c.permissions c.boundary E hE

/-- The inherited source's original arithmetic and global centre checks,
at the actual complete root fibre. These are proved outputs, not licences. -/
def SourceChargeChecks (z : EdgePhases I) (p : OriginalFamilyParameters) : Prop :=
  (letI := Fintype.ofEquiv I (canonicalCandidateEquiv z p)
   let J := CanonicalCandidate z p
   (∑ _r : J, ∑ f : LocalLaw.ChiralSpecies, LocalLaw.cubicColorContribution f) = 0 ∧
   (∑ _r : J, ∑ f : LocalLaw.ChiralSpecies, LocalLaw.colorSquaredChargeContribution f) = 0 ∧
   (∑ _r : J, ∑ f : LocalLaw.ChiralSpecies, LocalLaw.weakSquaredChargeContribution f) = 0 ∧
   (∑ _r : J, ∑ f : LocalLaw.ChiralSpecies, LocalLaw.chargeCubeContribution f) = 0 ∧
   (∑ _r : J, ∑ f : LocalLaw.ChiralSpecies, LocalLaw.gravitationalChargeContribution f) = 0 ∧
   Even (∑ _r : J, ∑ f : LocalLaw.ChiralSpecies, LocalLaw.weakDoubletContribution f)) ∧
  (∀ f : LocalLaw.ChiralSpecies, 6 ∣ LocalLaw.centerWeight f) ∧
  (∀ (n : LocalLaw.CentralDivisor) (f : LocalLaw.ChiralSpecies), n.value ∣ LocalLaw.centerWeight f) ∧
  (∀ n : LocalLaw.CentralDivisor, n.value ∣ 2*0+3*1+3) ∧
  (LocalLaw.hypercharge .quarkDoublet + 3 + LocalLaw.hypercharge .upConjugate = 0 ∧
   LocalLaw.hypercharge .quarkDoublet - 3 + LocalLaw.hypercharge .downConjugate = 0 ∧
   LocalLaw.hypercharge .leptonDoublet - 3 + LocalLaw.hypercharge .chargedConjugate = 0)

theorem constructed_source_charge_checks (z : EdgePhases I) (p : OriginalFamilyParameters) :
    SourceChargeChecks z p :=
  ⟨same_occurrence_anomalies z p, LocalLaw.each_center_weight_divisible_six,
   LocalLaw.each_center_weight_descends, LocalLaw.higgs_center_weight_descends,
   LocalLaw.charged_trilinear_charge_sums⟩

def SourceMassChecks (z : EdgePhases I) (p : OriginalFamilyParameters) : Prop :=
  (upResponse (I := I)).PosDef ∧ (uniformChargedResponse z).PosDef ∧
  (leptonResponse (I := I)).PosDef ∧
  Function.Injective (realDiagonal_hermitian (upEigenvalue (I := I))).eigenvalues ∧
  Function.Injective (realDiagonal_hermitian (leptonEigenvalue (I := I))).eigenvalues ∧
  Function.Injective (phaseResponse_isHermitian z (separatedDiagonal (I := I))).eigenvalues ∧
  (neutralWeinbergTensor (I := I) p.massScale p.vacuum).IsSymm ∧
  (((p.vacuum : ℂ)^2)/2) • neutralWeinbergTensor p.massScale p.vacuum = neutralMajoranaMass (I := I) p.massScale ∧
  (neutralResponse (I := I)).PosDef ∧
  Function.Injective (neutralResponse_posDef (I := I)).isHermitian.eigenvalues

theorem constructed_source_mass_checks (z : EdgePhases I) (p : OriginalFamilyParameters) :
    SourceMassChecks z p :=
  ⟨upResponse_posDef, uniformChargedResponse_posDef z, leptonResponse_posDef,
   upResponse_simpleSpectrum, leptonResponse_simpleSpectrum, uniformChargedResponse_simpleSpectrum z,
   neutralWeinbergTensor_symmetric p.massScale p.vacuum,
   neutralWeinbergTensor_mass_receipt p.massScale p.vacuum (ne_of_gt p.vacuum_pos),
   neutralResponse_posDef, neutralResponse_simpleSpectrum⟩

/-- The exact original compatibility conjunction. Its data all refer to the
one fixed source z,p; no source map or completed compatibility is a field input. -/
structure JCN (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p)
    (primitive : (g : SourceName I) → SourceArgs z p g → Type)
    (source : RequiredUseLicences z p a primitive RoleLicence)
    (E : ℝ) (s : EligiblePreassignment z p) : Prop where
  orthogonal : ∀ i j : s.Carrier, i ≠ j →
    (s.assign i).endpoint.projector * (s.assign j).endpoint.projector = 0
  resolves : letI := s.finite; (∑ i : s.Carrier, (s.assign i).endpoint.projector) = 1
  pairComplete : ∀ i j : s.Carrier, i ≠ j → pairValue z p (s.assign i) (s.assign j) = 1
  loopsActual : ∀ r q t : CandN z p,
    evalOriginalFamilyUse z p (loopQuestion z p r q t) = .ok (.scalar (loopValue z p r q t))
  faithfulPhase : ∀ (w : EdgePhases I), (∀ i, w.value i i = 1) →
    (VertexGaugeEquivalent z w ↔ SameLoopAnswers z w p)
  circuitCapability : Nonempty (FamilyCircuitCapability p RoleLicence E)
  boundary : Nonempty (CommonBoundary z p a s E)
  generatedUses : GeneratedTransport z p
  permissionUses : PermissionTransport z p (sourcePermission z p a primitive)
  chargedUses : ∀ k : source.ChargedDomain,
    sourceResult z p .contraction (chargedArguments z p (source.chargedRequest k)) =
      .ok (contractionValue z p (source.chargedRequest k))
  fieldUse : (evaluateField z p source.field).law = neutralField p ∧
    (evaluateField z p source.field).mass = neutralMajoranaMass p.massScale
  matrixUses : ∀ (m : RequiredMatrix z p)
    (xs : SourceArgs z p (.originalUse (requiredMatrixUse z p m))),
    sourceResult z p (.originalUse (requiredMatrixUse z p m)) xs =
      evalOriginalFamilyUse z p (requiredMatrixUse z p m)
  chargedResponses : upYukawa (I := I) * star upYukawa = upResponse ∧
    uniformChargedFactor z * star (uniformChargedFactor z) = uniformChargedResponse z ∧
    leptonYukawa (I := I) * star leptonYukawa = leptonResponse
  chargedGauge : ∀ (g : SMGroup) (H : Doublet × WeakDual) (x y : RootedFields z p),
    rootedContraction z p (smHiggs g H.1, actualConjugateHiggs g H.2)
      (rootedRepresentation z p g x) (rootedRepresentation z p g y) =
        rootedContraction z p H x y
  neutralGauge : ∀ g : SMGroup, actualRetainedLawAction I g (neutralField p) = neutralField p
  sourceCharges : SourceChargeChecks z p
  sourceMasses : SourceMassChecks z p
  wholeMass : recoveredMass z p = neutralMajoranaMass p.massScale
  originalB : ∀ q : BoundaryInput (canonicalSource z p), 0 < q.energy →
    evalOriginalFamilyUse z p (boundaryExpression q) = .ok (.scalar (fieldBoundaryTrace z p q))

theorem canonical_live_circuit (z : EdgePhases I) (p : OriginalFamilyParameters)
    (live : LiveCircuit z) :
    ∃ i j k : I, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
      loopValue z p ((canonicalPreassignment z p).assign i)
        ((canonicalPreassignment z p).assign j) ((canonicalPreassignment z p).assign k) ≠ 1 := by
  obtain ⟨i, j, k, hij, hjk, hki, phase⟩ := live
  refine ⟨i, j, k, hij, hjk, hki, ?_⟩
  have e := loop_phase_actual z p
    ((canonicalCandidateEquiv z p).injective.ne hij)
    ((canonicalCandidateEquiv z p).injective.ne hjk)
    ((canonicalCandidateEquiv z p).injective.ne hki)
  simp only [root_index_apply] at e
  exact fun h => phase (e.symm.trans h)

theorem constructed_canonical_JCN [Nonempty I] (z : EdgePhases I)
    (p : OriginalFamilyParameters) (a : Permissions.{0,0,0,0,0} z p)
    (primitive : (g : SourceName I) → SourceArgs z p g → Type)
    (source : RequiredUseLicences z p a primitive RoleLicence)
    (normalized : ∀ i, z.value i i = 1) (circuit : CircuitOperands p RoleLicence)
    (licensed : ∀ (i j : I) (L E : ℝ), 0 < L → 0 < E →
      a.boundary (canonicalBoundaryInput z p i j L E)) (E : ℝ) (hE : 0 < E) :
    JCN z p a primitive source E (canonicalPreassignment z p) where
  orthogonal _i _j hij := canonical_assignment_orthogonal z p hij
  resolves := canonical_assignment_resolves_identity z p
  pairComplete _i _j hij := pair_complete z p ((canonicalCandidateEquiv z p).injective.ne hij)
  loopsActual := loop_question_actual z p
  faithfulPhase w hw := faithful_phase_quotient z w p normalized hw
  circuitCapability := ⟨constructed_family_capability p circuit E hE⟩
  boundary := constructed_common_boundary z p a licensed E hE
  generatedUses := constructed_generated_transport z p
  permissionUses := constructed_permission_transport z p _
  chargedUses k := required_charged_native_binding z p (source.chargedRequest k)
  fieldUse := ⟨rfl, entire_mass_recovered z p⟩
  matrixUses := required_matrix_native_binding z p
  chargedResponses := ⟨upYukawa_receipt, uniformChargedFactor_receipt z, leptonYukawa_receipt⟩
  chargedGauge := rooted_contraction_gauge_invariant z p
  neutralGauge := neutral_field_gauge_invariant p
  sourceCharges := constructed_source_charge_checks z p
  sourceMasses := constructed_source_mass_checks z p
  wholeMass := entire_mass_recovered z p
  originalB := original_B_from_actual_field z p

/-- A retained source receipt. Inputs are actual requests/permissions; output
records and signatures are computed below. The compatible assignment is a
CONSTRUCTED output of canonicalReceipt, never its input. -/
structure CN (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p)
    (primitive : (g : SourceName I) → SourceArgs z p g → Type)
    (source : RequiredUseLicences z p a primitive RoleLicence) (E : ℝ) where
  assignment : EligiblePreassignment z p
  compatible : JCN z p a primitive source E assignment
  prior : History z p a

def canonicalReceipt [Nonempty I] (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p)
    (primitive : (g : SourceName I) → SourceArgs z p g → Type)
    (source : RequiredUseLicences z p a primitive RoleLicence)
    (normalized : ∀ i, z.value i i = 1) (circuit : CircuitOperands p RoleLicence)
    (licensed : ∀ (i j : I) (L E : ℝ), 0 < L → 0 < E →
      a.boundary (canonicalBoundaryInput z p i j L E))
    (E : ℝ) (hE : 0 < E) (prior : History z p a) : CN z p a primitive source E :=
  ⟨canonicalPreassignment z p,
    constructed_canonical_JCN z p a primitive source normalized circuit licensed E hE, prior⟩

def receiptSignature (z : EdgePhases I) (p : OriginalFamilyParameters)
    {a : Permissions.{0,0,0,0,0} z p}
    {primitive : (g : SourceName I) → SourceArgs z p g → Type}
    {source : RequiredUseLicences z p a primitive RoleLicence} {E : ℝ}
    (_receipt : CN z p a primitive source E) (q : RegisteredUse z p) := useSignature z p q

def receiptEntries (z : EdgePhases I) (p : OriginalFamilyParameters)
    {a : Permissions.{0,0,0,0,0} z p}
    {primitive : (g : SourceName I) → SourceArgs z p g → Type}
    {source : RequiredUseLicences z p a primitive RoleLicence} {E : ℝ}
    (receipt : CN z p a primitive source E) := entries z p a receipt.prior

theorem receipt_retains_full_history (z : EdgePhases I) (p : OriginalFamilyParameters)
    {a : Permissions.{0,0,0,0,0} z p}
    {primitive : (g : SourceName I) → SourceArgs z p g → Type}
    {source : RequiredUseLicences z p a primitive RoleLicence} {E : ℝ}
    (receipt : CN z p a primitive source E) (mark : T ≃ I) :
    (markedEntries z p a mark receipt.prior).map Prod.fst = receiptEntries z p receipt :=
  marked_history_retains_full_source z p a mark receipt.prior

theorem receipt_retains_first_failure (z : EdgePhases I) (p : OriginalFamilyParameters)
    {a : Permissions.{0,0,0,0,0} z p}
    {primitive : (g : SourceName I) → SourceArgs z p g → Type}
    {source : RequiredUseLicences z p a primitive RoleLicence} {E : ℝ}
    (receipt : CN z p a primitive source E) (mark : T ≃ I) :
    markedFirstFailureFrom 0 (markedEntries z p a mark receipt.prior) =
      firstFailureFrom z p a 0 (entries z p a receipt.prior) :=
  marked_first_failure_exact z p a mark (entries z p a receipt.prior) 0


def receiptChargedEvent (z : EdgePhases I) (p : OriginalFamilyParameters)
    {a : Permissions.{0,0,0,0,0} z p}
    {primitive : (g : SourceName I) → SourceArgs z p g → Type}
    {source : RequiredUseLicences z p a primitive RoleLicence} {E : ℝ}
    (_receipt : CN z p a primitive source E) (k : source.ChargedDomain) :=
  evaluateContraction z p (source.chargedRequest k) (source.charged k)

theorem receipt_charged_permission_and_value (z : EdgePhases I) (p : OriginalFamilyParameters)
    {a : Permissions.{0,0,0,0,0} z p}
    {primitive : (g : SourceName I) → SourceArgs z p g → Type}
    {source : RequiredUseLicences z p a primitive RoleLicence} {E : ℝ}
    (receipt : CN z p a primitive source E) (k : source.ChargedDomain) :
    (receiptChargedEvent z p receipt k).permission = source.charged k ∧
    (receiptChargedEvent z p receipt k).value = contractionValue z p (source.chargedRequest k) :=
  ⟨rfl, rfl⟩

def receiptBoundaryRecord (z : EdgePhases I) (p : OriginalFamilyParameters)
    {a : Permissions.{0,0,0,0,0} z p}
    {primitive : (g : SourceName I) → SourceArgs z p g → Type}
    {source : RequiredUseLicences z p a primitive RoleLicence} {E : ℝ}
    (receipt : CN z p a primitive source E)
    (b : CommonBoundary z p a receipt.assignment E) (i j : receipt.assignment.Carrier) :=
  nativeRecord z p (matrixProjection z p a receipt.prior)
    (assignedBoundary z p receipt.assignment i j b.length E) (b.permission i j)

theorem receipt_boundary_admitted (z : EdgePhases I) (p : OriginalFamilyParameters)
    {a : Permissions.{0,0,0,0,0} z p}
    {primitive : (g : SourceName I) → SourceArgs z p g → Type}
    {source : RequiredUseLicences z p a primitive RoleLicence} {E : ℝ}
    (receipt : CN z p a primitive source E)
    (b : CommonBoundary z p a receipt.assignment E) (i j : receipt.assignment.Carrier) :
    AASC.SMOriginalNeutralBoundaryUse.SourceAdmitted (receiptBoundaryRecord z p receipt b i j) :=
  native_record_admitted z p (matrixProjection z p a receipt.prior)
    (assignedBoundary z p receipt.assignment i j b.length E) (b.permission i j) b.positiveEnergy

theorem receipt_boundary_computed_status (z : EdgePhases I) (p : OriginalFamilyParameters)
    {a : Permissions.{0,0,0,0,0} z p}
    {primitive : (g : SourceName I) → SourceArgs z p g → Type}
    {source : RequiredUseLicences z p a primitive RoleLicence} {E : ℝ}
    (receipt : CN z p a primitive source E)
    (b : CommonBoundary z p a receipt.assignment E) (i j : receipt.assignment.Carrier) :
    (receiptBoundaryRecord z p receipt b i j).status = .ok (.scalar
      (fieldBoundaryTrace z p (assignedBoundary z p receipt.assignment i j b.length E))) :=
  original_B_from_actual_field z p _ b.positiveEnergy

/-- Original live union: images of positive assignments in this SAME packet.
CandN is already formed; occupation is not defined as that whole universe. -/
def Occupied (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p)
    (primitive : (g : SourceName I) → SourceArgs z p g → Type)
    (source : RequiredUseLicences z p a primitive RoleLicence) (E : ℝ)
    (r : CandN z p) : Prop :=
  ∃ s : EligiblePreassignment z p, JCN z p a primitive source E s ∧ ∃ i, s.assign i = r

def OccN (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p)
    (primitive : (g : SourceName I) → SourceArgs z p g → Type)
    (source : RequiredUseLicences z p a primitive RoleLicence) (E : ℝ) :=
  {r : CandN z p // Occupied z p a primitive source E r}

theorem positive_image_inside_candidates (z : EdgePhases I) (p : OriginalFamilyParameters)
    (a : Permissions.{0,0,0,0,0} z p)
    (primitive : (g : SourceName I) → SourceArgs z p g → Type)
    (source : RequiredUseLicences z p a primitive RoleLicence) (E : ℝ)
    (r : CandN z p) (h : Occupied z p a primitive source E r) :
    ∃ s : EligiblePreassignment z p, ∃ i, s.assign i = r := by
  obtain ⟨s, _positive, i, hi⟩ := h
  exact ⟨s, i, hi⟩

theorem complete_receipt_occupies_every_candidate (z : EdgePhases I)
    (p : OriginalFamilyParameters) {a : Permissions.{0,0,0,0,0} z p}
    {primitive : (g : SourceName I) → SourceArgs z p g → Type}
    {source : RequiredUseLicences z p a primitive RoleLicence} {E : ℝ}
    (receipt : CN z p a primitive source E) (r : CandN z p) : Occupied z p a primitive source E r := by
  obtain ⟨i, hi⟩ := eligible_covers_source z p receipt.assignment r
  exact ⟨receipt.assignment, receipt.compatible, i, hi⟩

theorem live_union_exact (z : EdgePhases I) (p : OriginalFamilyParameters)
    {a : Permissions.{0,0,0,0,0} z p}
    {primitive : (g : SourceName I) → SourceArgs z p g → Type}
    {source : RequiredUseLicences z p a primitive RoleLicence} {E : ℝ}
    (receipt : CN z p a primitive source E) :
    {r : CandN z p | Occupied z p a primitive source E r} = Set.univ := by
  ext r
  exact iff_of_true (complete_receipt_occupies_every_candidate z p receipt r) (Set.mem_univ r)

def originalOccupationEquiv (z : EdgePhases I) (p : OriginalFamilyParameters)
    {a : Permissions.{0,0,0,0,0} z p}
    {primitive : (g : SourceName I) → SourceArgs z p g → Type}
    {source : RequiredUseLicences z p a primitive RoleLicence} {E : ℝ}
    (receipt : CN z p a primitive source E) : I ≃ OccN z p a primitive source E where
  toFun i := ⟨canonicalCandidateEquiv z p i,
    complete_receipt_occupies_every_candidate z p receipt _⟩
  invFun r := rootIndex z p r.val
  left_inv i := root_index_apply z p i
  right_inv r := Subtype.ext ((canonicalCandidateEquiv z p).apply_symm_apply r.val)

theorem occupation_keeps_original_projector (z : EdgePhases I) (p : OriginalFamilyParameters)
    {a : Permissions.{0,0,0,0,0} z p}
    {primitive : (g : SourceName I) → SourceArgs z p g → Type}
    {source : RequiredUseLicences z p a primitive RoleLicence} {E : ℝ}
    (receipt : CN z p a primitive source E) (i : I) :
    (originalOccupationEquiv z p receipt i).val.endpoint.projector = lineProjector i := rfl

end AASC.SMOriginalNeutralReceipt
