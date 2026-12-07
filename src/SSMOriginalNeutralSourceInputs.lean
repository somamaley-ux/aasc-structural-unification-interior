import SSMOriginalNeutralReceipt
import SSMAnonymousNeutralRoot
import SSMA5StandingComparison

/-! Frozen N1 / R0 B2. P0 Def2.1, section2.1, Theorem4.2,
Props4.3-4.5, section4.4/Th5.1; FCGS-I Def3.4-3.5/Th3.6.
Original source-owned carrier identities/qualification and raw Lic relations
are conditional inputs. The finite source operator supplies only their native
licence receipts at the actual computed copy, never joint adequacy or count.
R/Q/W and neutral-law/bridge roles remain distinct. Native operation values,
comparison quotient, joint equations and occupation are constructed.
The boundary input is LOCAL to one mathematically constructed common length.
No licence for every positive physical baseline is assumed. This localizes the
stronger sufficient674 interface without changing its accepted scoped API.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped Classical BigOperators ComplexOrder MatrixOrder
namespace AASC.SMOriginalNeutralSourceInputs
open AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.AnonymousNeutral
open AASCKleinGordon.StructuralSM.GradedGauge
open AASCKleinGordon.StructuralSM.ActualGauge
open AASCKleinGordon.StructuralSM.InvariantTrilinears
open AASC.SMA5
open AASC.SMOriginalNeutralSourceRoot
open AASC.SMOriginalNeutralBoundaryUse
open AASC.SMOriginalNeutralCanonicalCore
open AASC.SMOriginalNeutralComparison
open AASC.SMOriginalNeutralInventory
open AASC.SMOriginalNeutralField
open AASC.SMOriginalNeutralMixedHistory
open AASC.SMOriginalNeutralContextTransport
open AASC.SMOriginalNeutralReceipt

inductive OriginalRole where
  | representation | charge | weak | bridge

/-- Typed ORIGINAL skins/uses, before any computed result. -/
inductive RoleSkin (I : Type) [Fintype I] [DecidableEq I] : OriginalRole → Type 1 where
  | representation (action : SMGroup → ActualFieldTuple I → ActualFieldTuple I) :
      RoleSkin I .representation
  | charge (charges : LocalLaw.ChiralSpecies → ℤ) : RoleSkin I .charge
  | weak (action : SMGroup → ActualFieldTuple I → ActualFieldTuple I)
      (source : OriginalWeakSource.{0,0,0,0} I) : RoleSkin I .weak
  | bridge (charged : ChargedSM.YukawaParameters I) (neutral : ChargedSM.LawAlgebra I)
      (vacuum : ℝ) : RoleSkin I .bridge

inductive OriginalUse {I : Type} [Fintype I] [DecidableEq I]
    (z : EdgePhases I) (p : OriginalFamilyParameters) where
  | matrix (expression : OriginalFamilyUse I)
  | charged (input : ContractionInput z p)
  | field (parameters : OriginalFamilyParameters) (law : ChargedSM.LawAlgebra I)
  | boundary (input : BoundaryInput (canonicalSource z p))
  | primitive (name : SourceName I) (arguments : SourceArgs z p name)

/-- SAME original y/presentation. Source carrier sorts, actual occupants,
qualification and Lic are original inputs; none is made true by naming it.
Every licensing argument below retains the actual typed original skin/use. -/
structure InheritedInventory {U : Type} {D : U} (y : OriginalYD U D)
    (owner : y.a1.Presentation y.target) where
  sourceIdentity : {p : y.a1.Presentation y.target // p = owner} := ⟨owner, rfl⟩
  Carrier : OriginalRole → Type
  carrier : (role : OriginalRole) → Carrier role
  Qualified : (role : OriginalRole) → Carrier role → Type
  qualification : (role : OriginalRole) → Qualified role (carrier role)
  roleLic : (I : Type) → [Fintype I] → [DecidableEq I] →
    (z : EdgePhases I) → (p : OriginalFamilyParameters) →
    (role : OriginalRole) → Carrier role → RoleSkin I role → Type
  useLic : (I : Type) → [Fintype I] → [DecidableEq I] →
    (z : EdgePhases I) → (p : OriginalFamilyParameters) → OriginalUse z p → Type

variable {U : Type} {D : U} {y : OriginalYD U D} {owner : y.a1.Presentation y.target}
variable {I : Type} [Fintype I] [DecidableEq I]

def permissions (s : InheritedInventory y owner) (z : EdgePhases I)
    (p : OriginalFamilyParameters) : Permissions.{0,0,0,0,0} z p where
  matrix e := s.useLic I z p (.matrix e)
  charged q := s.useLic I z p (.charged q)
  field q law := s.useLic I z p (.field q law)
  boundary q := s.useLic I z p (.boundary q)

def primitiveLicence (s : InheritedInventory y owner) (z : EdgePhases I)
    (p : OriginalFamilyParameters) (g : SourceName I) (xs : SourceArgs z p g) : Type :=
  s.useLic I z p (.primitive g xs)

def roleSkin (d : TypeRoleDatum I) : (r : OriginalRole) → RoleSkin I r
  | .representation => .representation d.representation
  | .charge => .charge LocalLaw.hypercharge
  | .weak => .weak d.representation d.weakSource
  | .bridge => .bridge d.charged d.neutral d.parameters.vacuum

/-- The original finite-copy operation's concrete native operands, independent
of the receiving TypeRoleDatum and any finished qualification. -/
def nativeRoleSkin (z : EdgePhases I) (p : OriginalFamilyParameters) :
    (r : OriginalRole) → RoleSkin I r
  | .representation => .representation (fun g x => actualFieldRepresentation I g x)
  | .charge => .charge LocalLaw.hypercharge
  | .weak => .weak (fun g x => actualFieldRepresentation I g x) (canonicalSource z p)
  | .bridge => .bridge (chargedParameters z) (neutralField p) p.vacuum

/-- Constructed from FOUR original qualification/licensing projections, never
received as one unexplained TypeRoleDatum qualification. -/
def actualRoleLicence (s : InheritedInventory y owner) (d : TypeRoleDatum I) : Type :=
  (r : OriginalRole) → s.Qualified r (s.carrier r) ×
    s.roleLic I d.phases d.parameters r (s.carrier r) (roleSkin d r)

def commonLength (p : OriginalFamilyParameters) (E : ℝ) (hE : 0 < E) : ℝ :=
  Classical.choose (neutralBoundary_positive_transfer (I := I) p.massScale E p.massScale_pos hE)

theorem common_length_positive (p : OriginalFamilyParameters) (E : ℝ) (hE : 0 < E) :
    0 < commonLength (I := I) p E hE :=
  (Classical.choose_spec (neutralBoundary_positive_transfer (I := I) p.massScale E p.massScale_pos hE)).1

theorem common_length_participation (p : OriginalFamilyParameters) (E : ℝ) (hE : 0 < E)
    (i j : I) (ij : i ≠ j) :
    0 < neutralTransferProbability (boundaryTime p.massScale (commonLength (I := I) p E hE) E) i j :=
  (Classical.choose_spec (neutralBoundary_positive_transfer (I := I) p.massScale E p.massScale_pos hE)).2 i j ij

/-- The original count-open finite-copy/licensing operator. Its domain and
formation are source input data. Only original role/native licence receipts
are supplied: no value matching, CN/JCN, occupation or cardinality field.
Extra requests are the declared repertoire, not every latent programme. -/
structure SourceEntry {U : Type} {D : U} (y : OriginalYD U D)
    (owner : y.a1.Presentation y.target) where
  inherited : InheritedInventory y owner
  CopyDomain : (I : Type) → [Fintype I] → [DecidableEq I] →
    EdgePhases I → OriginalFamilyParameters → Type
  finiteFormation : (I : Type) → [Fintype I] → [DecidableEq I] → [Nonempty I] →
    (z : EdgePhases I) → (p : OriginalFamilyParameters) →
    (∀ i, z.value i i = 1) → CopyDomain I z p
  ChargedDomain : (I : Type) → [Fintype I] → [DecidableEq I] →
    EdgePhases I → OriginalFamilyParameters → Type
  chargedRequest : (I : Type) → [Fintype I] → [DecidableEq I] →
    (z : EdgePhases I) → (p : OriginalFamilyParameters) → ChargedDomain I z p → ContractionInput z p
  chargedNonempty : (I : Type) → [Fintype I] → [DecidableEq I] →
    (z : EdgePhases I) → (p : OriginalFamilyParameters) → CopyDomain I z p → Nonempty (ChargedDomain I z p)
  ExtraDomain : (I : Type) → [Fintype I] → [DecidableEq I] →
    EdgePhases I → OriginalFamilyParameters → Type
  extraRequest : (I : Type) → [Fintype I] → [DecidableEq I] →
    (z : EdgePhases I) → (p : OriginalFamilyParameters) → ExtraDomain I z p → RegisteredUse z p
  roleFormation : (I : Type) → [Fintype I] → [DecidableEq I] →
    (z : EdgePhases I) → (p : OriginalFamilyParameters) → CopyDomain I z p →
    (r : OriginalRole) → inherited.roleLic I z p r (inherited.carrier r)
      (nativeRoleSkin z p r)
  matrixFormation : (I : Type) → [Fintype I] → [DecidableEq I] →
    (z : EdgePhases I) → (p : OriginalFamilyParameters) → CopyDomain I z p →
    (m : RequiredMatrix z p) → inherited.useLic I z p (.matrix (requiredMatrixUse z p m))
  fieldFormation : (I : Type) → [Fintype I] → [DecidableEq I] →
    (z : EdgePhases I) → (p : OriginalFamilyParameters) → CopyDomain I z p →
    inherited.useLic I z p (.field p (neutralField p))
  chargedFormation : (I : Type) → [Fintype I] → [DecidableEq I] →
    (z : EdgePhases I) → (p : OriginalFamilyParameters) → CopyDomain I z p →
    (k : ChargedDomain I z p) → inherited.useLic I z p (.charged (chargedRequest I z p k))
  extraFormation : (I : Type) → [Fintype I] → [DecidableEq I] →
    (z : EdgePhases I) → (p : OriginalFamilyParameters) → CopyDomain I z p →
    (k : ExtraDomain I z p) → programAuthority (sourceInventory z p)
      (sourcePermission z p (permissions inherited z p) (primitiveLicence inherited z p))
      (extraRequest I z p k).program (extraRequest I z p k).arguments
  BoundaryDomain : (I : Type) → [Fintype I] → [DecidableEq I] →
    (z : EdgePhases I) → (p : OriginalFamilyParameters) → CopyDomain I z p →
    BoundaryInput (canonicalSource z p) → Type
  boundaryFormation : (I : Type) → [Fintype I] → [DecidableEq I] →
    (z : EdgePhases I) → (p : OriginalFamilyParameters) → (formed : CopyDomain I z p) →
    (E : ℝ) → (hE : 0 < E) → (i j : I) →
    BoundaryDomain I z p formed (canonicalBoundaryInput z p i j (commonLength (I := I) p E hE) E)
  boundaryLicence : (I : Type) → [Fintype I] → [DecidableEq I] →
    (z : EdgePhases I) → (p : OriginalFamilyParameters) → (formed : CopyDomain I z p) →
    (q : BoundaryInput (canonicalSource z p)) → BoundaryDomain I z p formed q →
    inherited.useLic I z p (.boundary q)

def receivedRoleLicence (s : SourceEntry y owner) (z : EdgePhases I) (p : OriginalFamilyParameters)
    (formed : s.CopyDomain I z p) :
    actualRoleLicence s.inherited (typeRoleDatum z p (permissions s.inherited z p)
      (primitiveLicence s.inherited z p) (s.chargedRequest I z p) (s.extraRequest I z p)) :=
  fun r => ⟨s.inherited.qualification r, s.roleFormation I z p formed r⟩

def requiredLicences (s : SourceEntry y owner) (z : EdgePhases I) (p : OriginalFamilyParameters)
    (formed : s.CopyDomain I z p) :
    RequiredUseLicences z p (permissions s.inherited z p) (primitiveLicence s.inherited z p)
      (actualRoleLicence s.inherited) where
  matrix m := s.matrixFormation I z p formed m
  field := s.fieldFormation I z p formed
  ChargedDomain := s.ChargedDomain I z p
  chargedNonempty := s.chargedNonempty I z p formed
  chargedRequest := s.chargedRequest I z p
  charged k := s.chargedFormation I z p formed k
  ExtraDomain := s.ExtraDomain I z p
  extraRequest := s.extraRequest I z p
  extra k := s.extraFormation I z p formed k
  typeRole := receivedRoleLicence s z p formed

theorem required_matrix_is_original_call (s : SourceEntry y owner) (z : EdgePhases I)
    (p : OriginalFamilyParameters) (formed : s.CopyDomain I z p) (m : RequiredMatrix z p) :
    (requiredLicences s z p formed).matrix m = s.matrixFormation I z p formed m := rfl

def localBoundary (s : SourceEntry y owner) (z : EdgePhases I) (p : OriginalFamilyParameters)
    (formed : s.CopyDomain I z p) (E : ℝ) (hE : 0 < E) :
    CommonBoundary z p (permissions s.inherited z p) (canonicalPreassignment z p) E where
  length := commonLength (I := I) p E hE
  positiveLength := common_length_positive p E hE
  positiveEnergy := hE
  permission i j := by
    rw [canonical_boundary_same_call]
    exact s.boundaryLicence I z p formed _ (s.boundaryFormation I z p formed E hE i j)
  participation i j ij := by
    simpa only [canonicalPreassignment, root_index_apply] using common_length_participation (I := I) p E hE i j ij

/-- Every original674 joint equation is retained. The stronger all-baseline
CircuitOperands is replaced by an ACTUAL admitted live comparison readout on
this same original witnessing packet. No occupation/adequacy is an input. -/
structure Joint (s : SourceEntry y owner) (z : EdgePhases I) (p : OriginalFamilyParameters)
    (formed : s.CopyDomain I z p) (E : ℝ) (a : EligiblePreassignment z p) : Prop where
  originalLicences : Nonempty (RequiredUseLicences z p (permissions s.inherited z p)
    (primitiveLicence s.inherited z p) (actualRoleLicence s.inherited))
  orthogonal : ∀ i j : a.Carrier, i ≠ j → (a.assign i).endpoint.projector * (a.assign j).endpoint.projector = 0
  resolves : letI := a.finite; (∑ i : a.Carrier, (a.assign i).endpoint.projector) = 1
  pairComplete : ∀ i j : a.Carrier, i ≠ j → pairValue z p (a.assign i) (a.assign j) = 1
  loopsActual : ∀ r q t : CandN z p,
    evalOriginalFamilyUse z p (loopQuestion z p r q t) = .ok (.scalar (loopValue z p r q t))
  faithfulPhase : ∀ w : EdgePhases I, (∀ i, w.value i i = 1) →
    (VertexGaugeEquivalent z w ↔ SameLoopAnswers z w p)
  circuit : ∃ i j k : I, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
    (lineProjector i * uniformChargedResponse z * lineProjector j *
      uniformChargedResponse z * lineProjector k * uniformChargedResponse z).trace.im ≠ 0
  boundary : Nonempty (CommonBoundary z p (permissions s.inherited z p) a E)
  generatedUses : GeneratedTransport z p
  permissionUses : PermissionTransport z p (sourcePermission z p (permissions s.inherited z p) (primitiveLicence s.inherited z p))
  chargedUses : ∀ k : s.ChargedDomain I z p,
    sourceResult z p .contraction (chargedArguments z p (s.chargedRequest I z p k)) =
      .ok (contractionValue z p (s.chargedRequest I z p k))
  fieldUse : (evaluateField z p (requiredLicences s z p formed).field).law = neutralField p ∧
    (evaluateField z p (requiredLicences s z p formed).field).mass = neutralMajoranaMass p.massScale
  matrixUses : ∀ (m : RequiredMatrix z p) (xs : SourceArgs z p (.originalUse (requiredMatrixUse z p m))),
    sourceResult z p (.originalUse (requiredMatrixUse z p m)) xs = evalOriginalFamilyUse z p (requiredMatrixUse z p m)
  chargedResponses : upYukawa (I := I) * star upYukawa = upResponse ∧
    uniformChargedFactor z * star (uniformChargedFactor z) = uniformChargedResponse z ∧
    leptonYukawa (I := I) * star leptonYukawa = leptonResponse
  chargedGauge : ∀ (g : SMGroup) (H : Doublet × WeakDual) (x y : RootedFields z p),
    rootedContraction z p (smHiggs g H.1, actualConjugateHiggs g H.2)
      (rootedRepresentation z p g x) (rootedRepresentation z p g y) = rootedContraction z p H x y
  neutralGauge : ∀ g : SMGroup, actualRetainedLawAction I g (neutralField p) = neutralField p
  sourceCharges : SourceChargeChecks z p
  sourceMasses : SourceMassChecks z p
  wholeMass : recoveredMass z p = neutralMajoranaMass p.massScale
  originalB : ∀ q : BoundaryInput (canonicalSource z p), 0 < q.energy →
    evalOriginalFamilyUse z p (boundaryExpression q) = .ok (.scalar (fieldBoundaryTrace z p q))

variable {J : Type} {raw : ComparisonCochain J PhaseAdditive}
abbrev Support (model : MinimalArchitecture raw) := RootCarrier model
instance supportNonempty (model : MinimalArchitecture raw) : Nonempty (Support model) := by
  apply Fintype.card_pos_iff.mp
  rw [rootCarrier_card model]
  decide

def sourcePhases (model : MinimalArchitecture raw) : EdgePhases (Support model) := cochainPhases (restrictedComparison model)
theorem source_phase_normalized (model : MinimalArchitecture raw) (i : Support model) :
    (sourcePhases model).value i i = 1 := cochainPhases_diagonal _ i

def sourceFormation (s : SourceEntry y owner) (model : MinimalArchitecture raw) (p : OriginalFamilyParameters) :=
  s.finiteFormation (Support model) (sourcePhases model) p (source_phase_normalized model)

theorem constructed_joint_on_original_support (s : SourceEntry y owner)
    (model : MinimalArchitecture raw) (p : OriginalFamilyParameters) (E : ℝ) (hE : 0 < E) :
    Joint s (sourcePhases model) p (sourceFormation s model p) E
      (canonicalPreassignment (sourcePhases model) p) where
  originalLicences := ⟨requiredLicences s _ p (sourceFormation s model p)⟩
  orthogonal _i _j ij := canonical_assignment_orthogonal _ _ ij
  resolves := canonical_assignment_resolves_identity (sourcePhases model) p
  pairComplete _i _j ij := pair_complete _ _ ((canonicalCandidateEquiv _ p).injective.ne ij)
  loopsActual := loop_question_actual _ _
  faithfulPhase w hw := faithful_phase_quotient _ w p (source_phase_normalized model) hw
  circuit := (accepted_live_iff_actual_triangle_readout (restrictedComparison model)).mp (restrictedComparison_live model)
  boundary := ⟨localBoundary s _ p (sourceFormation s model p) E hE⟩
  generatedUses := constructed_generated_transport _ _
  permissionUses := constructed_permission_transport _ _ _
  chargedUses k := required_charged_native_binding (sourcePhases model) p
    (s.chargedRequest (Support model) (sourcePhases model) p k)
  fieldUse := ⟨rfl, entire_mass_recovered _ p⟩
  matrixUses := required_matrix_native_binding _ _
  chargedResponses := ⟨upYukawa_receipt, uniformChargedFactor_receipt _, leptonYukawa_receipt⟩
  chargedGauge := rooted_contraction_gauge_invariant _ _
  neutralGauge := neutral_field_gauge_invariant p
  sourceCharges := constructed_source_charge_checks _ _
  sourceMasses := constructed_source_mass_checks _ _
  wholeMass := entire_mass_recovered _ p
  originalB := original_B_from_actual_field _ p

/-- Receipt of computed compatibility; its source licences come from the exact
original finite-copy entry. An arbitrary earlier history remains retained. -/
structure Receipt (s : SourceEntry y owner) (z : EdgePhases I) (p : OriginalFamilyParameters)
    (formed : s.CopyDomain I z p) (E : ℝ) where
  assignment : EligiblePreassignment z p
  compatible : Joint s z p formed E assignment
  prior : History z p (permissions s.inherited z p)

def sourceReceipt (s : SourceEntry y owner) (model : MinimalArchitecture raw)
    (p : OriginalFamilyParameters) (E : ℝ) (hE : 0 < E)
    (prior : History (sourcePhases model) p (permissions s.inherited (sourcePhases model) p)) :
    Receipt s (sourcePhases model) p (sourceFormation s model p) E :=
  ⟨canonicalPreassignment _ _, constructed_joint_on_original_support s model p E hE, prior⟩

def Occupied (s : SourceEntry y owner) (z : EdgePhases I) (p : OriginalFamilyParameters)
    (formed : s.CopyDomain I z p) (E : ℝ) (r : CandN z p) : Prop :=
  ∃ a : EligiblePreassignment z p, Joint s z p formed E a ∧ ∃ i, a.assign i = r
abbrev OccN (s : SourceEntry y owner) (z : EdgePhases I) (p : OriginalFamilyParameters)
    (formed : s.CopyDomain I z p) (E : ℝ) := {r : CandN z p // Occupied s z p formed E r}

theorem receipt_occupies_every_candidate (s : SourceEntry y owner) (z : EdgePhases I)
    (p : OriginalFamilyParameters) {formed : s.CopyDomain I z p} {E : ℝ}
    (receipt : Receipt s z p formed E) (r : CandN z p) : Occupied s z p formed E r := by
  obtain ⟨i, hi⟩ := eligible_covers_source z p receipt.assignment r
  exact ⟨receipt.assignment, receipt.compatible, i, hi⟩

def occupationEquiv (s : SourceEntry y owner) (z : EdgePhases I) (p : OriginalFamilyParameters)
    {formed : s.CopyDomain I z p} {E : ℝ} (receipt : Receipt s z p formed E) :
    I ≃ OccN s z p formed E where
  toFun i := ⟨canonicalCandidateEquiv z p i, receipt_occupies_every_candidate s z p receipt _⟩
  invFun r := rootIndex z p r.val
  left_inv i := root_index_apply z p i
  right_inv r := Subtype.ext ((canonicalCandidateEquiv z p).apply_symm_apply r.val)

theorem original_phase_quotient_is_exact (model : MinimalArchitecture raw)
    (p : OriginalFamilyParameters) (other : ComparisonCochain (Support model) PhaseAdditive) :
    (restrictedComparison model).GaugeEquivalent other ↔
      SameLoopAnswers (sourcePhases model) (cochainPhases other) p := by
  rw [accepted_gauge_iff_phase_gauge]
  exact faithful_phase_quotient (sourcePhases model) (cochainPhases other) p
    (source_phase_normalized model) (cochainPhases_diagonal other)

theorem original_loop_readout (model : MinimalArchitecture raw) (p : OriginalFamilyParameters)
    (i j k : Support model) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    loopValue (sourcePhases model) p (canonicalCandidateEquiv (sourcePhases model) p i)
      (canonicalCandidateEquiv (sourcePhases model) p j) (canonicalCandidateEquiv (sourcePhases model) p k) =
      ((Additive.toMul (raw.triangle i.val j.val k.val) : unitary ℂ) : ℂ) := by
  have h := loop_phase_actual (sourcePhases model) p ((canonicalCandidateEquiv _ p).injective.ne ij)
    ((canonicalCandidateEquiv _ p).injective.ne jk) ((canonicalCandidateEquiv _ p).injective.ne ki)
  simp only [root_index_apply] at h
  exact h

theorem every_ambient_occurrence_has_a_minimal_support (live : ¬ raw.doubled.IsGradient) (v : J) :
    ∃ model : MinimalArchitecture raw, v ∈ model.val := by
  obtain ⟨i,j,h⟩ := raw.doubled.live_triangle_at_every_vertex live v
  refine ⟨⟨{v,i,j}, ?_⟩, by simp⟩
  exact (raw.minimalReversalSupport_iff_doubled _).mpr
    ((raw.doubled.minimalLiveSupport_iff_triangle _).mpr ⟨v,i,j,h,rfl⟩)

theorem source_support_cardinality_is_derived (model : MinimalArchitecture raw) :
    Fintype.card (Support model) = 3 := rootCarrier_card model

/-- Uniform source-qualified reception on all minimal supports. The ambient
carrier is not assumed finite. No physical inventories are pooled. -/
theorem original_source_joint_reception_at_every_occurrence (s : SourceEntry y owner)
    (live : ¬ raw.doubled.IsGradient) (p : OriginalFamilyParameters) (E : ℝ) (hE : 0 < E) (v : J) :
    ∃ model : MinimalArchitecture raw, v ∈ model.val ∧
      Nonempty (Receipt s (sourcePhases model) p (sourceFormation s model p) E) := by
  obtain ⟨model, hv⟩ := every_ambient_occurrence_has_a_minimal_support live v
  exact ⟨model, hv, ⟨sourceReceipt s model p E hE (.base .empty)⟩⟩

end AASC.SMOriginalNeutralSourceInputs
