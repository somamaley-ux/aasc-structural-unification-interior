import SSMOriginalLatticeOperations

/-! A4/A5 original source-instance receiving construction.
The raw state/support carrier is formed BEFORE a probe or result. Full AD,
answer equivalence, partial action/status graphs and same-call extraction remain
original source data. The whole raw reply is COMPUTED from one original
assembled observation and its source codec. No old opaque reader equality,
native matching, anomaly zero, NF equality or Klat certificate is an input.
This constructs a new explicitly source-defined instance, not identity with an
arbitrary previously qualified source. Original source authority, encoding graph
fidelity and PS M3 licensing remain their genuine conditional source inputs.
-/
namespace AASC.SMLatticeA5
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment AASC.SMPreparedSource
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMAbelianAction
  AASC.SMAuthoritativeRatio AASC.SMAuthoritativeNormalization
  AASC.SMLatticeSource
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}

/-- Actual original pre-probe source state/formation incidence. Neither the
state carrier nor its support contains a chosen AD probe or successful result.
These are original physical source primitives, not inferred from a Type name. -/
structure StateContext (k : OriginalParticleInputs y) (T : OriginalFiniteTest y) where
  RawState : (U : y.roles.Domain) → k.ParticleClass U → Type
  formationSupport : {U : y.roles.Domain} → {pi : k.ParticleClass U} →
    RawState U pi → OriginalAssembly T → Type

variable {k : OriginalParticleInputs y} {T : OriginalFiniteTest y}

structure State (s : StateContext k T) (U : y.roles.Domain) (pi : k.ParticleClass U) where
  raw : s.RawState U pi
  assembly : OriginalAssembly T
  support : s.formationSupport raw assembly

/-- The original complete partial source operations, with their E carrier
installed as the original pre-probe state/support image. No result selector,
domain decider, total operation or invented failure classifier is introduced. -/
structure StateOperations (s : StateContext k T) where
  OriginalTest : (U : y.roles.Domain) → (pi : k.ParticleClass U) →
    ClassifiedContext k U pi → (V : y.roles.Domain) → k.ParticleClass V → Type
  ActG : {U V : y.roles.Domain} → (pi : k.ParticleClass U) → (pj : k.ParticleClass V) →
    ClassifiedContext k U pi → (p : y.a1.Presentation U) → (q : y.a1.Presentation V) →
    A1SourceArrow y.a1 U V p q → State s U pi → State s V pj → Type
  ActTransport : {U : y.roles.Domain} → (pi : k.ParticleClass U) → ClassifiedContext k U pi →
    (c : TransportCall y U) → (pj : k.ParticleClass c.target) → State s U pi → State s c.target pj → Type
  ActOmega : {U : y.roles.Domain} → (pi : k.ParticleClass U) → ClassifiedContext k U pi →
    A3StandingResidue y U → State s U pi → State s U pi → Type
  ActTest : {U V : y.roles.Domain} → (pi : k.ParticleClass U) → (pj : k.ParticleClass V) →
    (ctx : ClassifiedContext k U pi) → OriginalTest U pi ctx V pj → State s U pi → State s V pj → Type

def graphs {s : StateContext k T} (o : StateOperations s) : ResponseGraphs k where
  E := State s
  OriginalTest := o.OriginalTest
  ActG := o.ActG
  ActTransport := o.ActTransport
  ActOmega := o.ActOmega
  ActTest := o.ActTest

variable {s : StateContext k T} {o : StateOperations s}
  {f : Formation y}

/-- One original target beta and original whole raw codec, fixed before the
two observation values. This is source notation/encoding, never a guard law. -/
structure ObservationCode (p : Programme (graphs o) f) (r : LedgerRole) (a : p.AD r) where
  beta : y.boundaryFamily.Query y.target r
  encode : y.boundaryFamily.RawAnswer y.target r beta → p.RawAnswer r a
  respects : ∀ x z, (y.boundaryFamily.answerEq y.target r beta).r x z →
    (p.answerEq r a).r (encode x) (encode z)

def observe (p : Programme (graphs o) f)
    (assemble : OriginalAssembly T → SourceLedger y.roles y.target)
    (code : ∀ (i : ParticleIndex k f) (_e : NativeE (graphs o) i) r a, ObservationCode p r a)
    (i : ParticleIndex k f) (e : NativeE (graphs o) i) (r : LedgerRole) (a : p.AD r) :=
  (code i e r a).encode (y.boundaryFamily.read y.target (assemble e.assembly) r (code i e r a).beta)

/-- Full ORIGINAL same-call/chi encoding semantics for the constructed raw
value, at the original AD and status families. The two laws are the original
operation-level source encoding/fidelity inputs of575, not equations to native
Q/NF or a finished anomaly result. Concrete per-test local-to-target transport/extraction is received separately
at TransportPlacement and its actual application entry. No domain inhabitant,
successful application or source existence is inferred by this encoding.
-/
structure OriginalEncoding (p : Programme (graphs o) f)
    (assemble : OriginalAssembly T → SourceLedger y.roles y.target) where
  code : ∀ (i : ParticleIndex k f) (_e : NativeE (graphs o) i) r a, ObservationCode p r a
  boundaryFidelity : ∀ i e r a b,
    p.supportsBoundary r a (observe p assemble code i e r a) b ↔
      Nonempty (Σ w : ApplicationEntry p i e r a, PLift ((p.boundaryEq r a).r w.boundary b))
  statusFidelity : ∀ i e r a b,
    p.supportsStatus r a (observe p assemble code i e r a) b ↔
      Nonempty (Σ w : StatusEntry p i e r a, PLift ((p.statusEq r a).r w.status b))

def constructedOutput (p : Programme (graphs o) f)
    (assemble : OriginalAssembly T → SourceLedger y.roles y.target)
    (encoding : OriginalEncoding p assemble) : OriginalOutput p where
  wholeReply := fun i e r a =>
    ⟨observe p assemble encoding.code i e r a,
      encoding.boundaryFidelity i e r a,encoding.statusFidelity i e r a⟩

theorem constructed_output_computes_shared_original_observation
    (p : Programme (graphs o) f) (assemble : OriginalAssembly T → SourceLedger y.roles y.target)
    (encoding : OriginalEncoding p assemble) (i : ParticleIndex k f)
    (e : NativeE (graphs o) i) (r : LedgerRole) (a : p.AD r) :
    originalRead p (constructedOutput p assemble encoding) i e r a =
      observe p assemble encoding.code i e r a := rfl

theorem constructed_output_preserves_full_original_graphs
    (p : Programme (graphs o) f) (assemble : OriginalAssembly T → SourceLedger y.roles y.target)
    (encoding : OriginalEncoding p assemble) (i : ParticleIndex k f)
    (e : NativeE (graphs o) i) (r : LedgerRole) (a : p.AD r) :
    (∀ b, p.supportsBoundary r a (originalRead p (constructedOutput p assemble encoding) i e r a) b ↔
      Nonempty (Σ w : ApplicationEntry p i e r a, PLift ((p.boundaryEq r a).r w.boundary b))) ∧
    (∀ b, p.supportsStatus r a (originalRead p (constructedOutput p assemble encoding) i e r a) b ↔
      Nonempty (Σ w : StatusEntry p i e r a, PLift ((p.statusEq r a).r w.status b))) :=
  ⟨encoding.boundaryFidelity i e r a,encoding.statusFidelity i e r a⟩


/-- Original admitted local-to-fixed-D transport for this ACTUAL source call.
Both endpoint identification and call identity precede the reply/guard. The
entry itself retains actual action and SAME-result chi extraction; no arbitrary
Placement Type, total placement map or all-query transport theorem is used.
-/
structure TransportPlacement (p : Programme (graphs o) f)
    (i : ParticleIndex k f) (e : NativeE (graphs o) i)
    (r : LedgerRole) (a : p.AD r) (entry : ApplicationEntry p i e r a) where
  transport : TransportCall y (localDomain i)
  particle : k.ParticleClass transport.target
  actualTarget : p.target i e r a entry.domain = transport.target
  fixedTarget : transport.target = y.target
  actualCall : HEq (p.call i e r a entry.domain)
    (.transport transport particle : Call (graphs o).OriginalTest (localDomain i)
      (localParticle i) (actualOrigin i) transport.target particle)

theorem registered_transport_is_on_fixed_original_target
    (p : Programme (graphs o) f) {i : ParticleIndex k f}
    {e : NativeE (graphs o) i} {r : LedgerRole} {a : p.AD r}
    {entry : ApplicationEntry p i e r a} (t : TransportPlacement p i e r a entry) :
    p.target i e r a entry.domain = y.target := t.actualTarget.trans t.fixedTarget

section SourcePreparation
variable {d : OriginalPreparation y}
  {s0 : StateContext d.particles d.formation.1} {ops : StateOperations s0}
  (p : Programme (graphs ops) d.formation)
  (encoding : OriginalEncoding p (d.assemble d.formation.1))

theorem canonical_preparation_reader_is_constructed_source
    (i : ParticleIndex d.particles d.formation) (e : NativeE (graphs ops) i)
    (r : LedgerRole) (a : p.AD r) :
    (source (sourcePreparation d p (constructedOutput p (d.assemble d.formation.1) encoding))).W_R i e r a =
      observe p (d.assemble d.formation.1) encoding.code i e r a := rfl

/-- Explicit transport of the COMPLETE opaque residual payload. Response-
indexed programme/readers/alpha are not silently reused by this construction. -/
def receiveCarriers {Z : Type} (F : OriginalResidualCarriers d Z) :
    OriginalResidualCarriers (sourcePreparation d p (constructedOutput p (d.assemble d.formation.1) encoding)) Z where
  Unbr := F.Unbr
  RedRep := F.RedRep
  RedCh := F.RedCh
  ResAnom := F.ResAnom

def receiveFullV {Z : Type} {F : OriginalResidualCarriers d Z} (V : OriginalFullV d Z F) :
    OriginalFullV (sourcePreparation d p (constructedOutput p (d.assemble d.formation.1) encoding)) Z
      (receiveCarriers p encoding F) where
  sourceZ := V.sourceZ
  unbr := V.unbr
  redRep := V.redRep
  redCh := V.redCh
  resAnom := V.resAnom

def forgetFullV {Z : Type} {F : OriginalResidualCarriers d Z}
    (V : OriginalFullV (sourcePreparation d p (constructedOutput p (d.assemble d.formation.1) encoding)) Z
      (receiveCarriers p encoding F)) : OriginalFullV d Z F where
  sourceZ := V.sourceZ
  unbr := V.unbr
  redRep := V.redRep
  redCh := V.redCh
  resAnom := V.resAnom

theorem complete_residual_payload_has_exact_receiving_inverse
    {Z : Type} {F : OriginalResidualCarriers d Z} (V : OriginalFullV d Z F) :
    forgetFullV p encoding (receiveFullV p encoding V) = V := by cases V; rfl

theorem complete_received_payload_has_exact_reverse_inverse
    {Z : Type} {F : OriginalResidualCarriers d Z}
    (V : OriginalFullV (sourcePreparation d p (constructedOutput p (d.assemble d.formation.1) encoding)) Z
      (receiveCarriers p encoding F)) :
    receiveFullV p encoding (forgetFullV p encoding V) = V := by cases V; rfl

end SourcePreparation

/-- One SAME original lattice operation, two admitted operand presentations.
Neither application is selected by its output or by a passing guard. -/
structure PairedOperation {m : SourceModules y} {c : ResponseCore m} (v : LatticeView c) where
  entry : v.Entry
  ready : v.Ready entry
  kind : OperationKind
  operation : (v.programme entry).Operation kind
  admission : (v.programme entry).admission kind operation
  leftOperands : Operand kind → v.Member entry
  rightOperands : Operand kind → v.Member entry
  leftDomain : (v.programme entry).SourceDomain kind operation
    (fun k => (v.memberInput entry (leftOperands k)).response.index)
    (fun k => (v.memberInput entry (leftOperands k)).response.original)
  rightDomain : (v.programme entry).SourceDomain kind operation
    (fun k => (v.memberInput entry (rightOperands k)).response.index)
    (fun k => (v.memberInput entry (rightOperands k)).response.original)

def leftRequest {m : SourceModules y} {c : ResponseCore m} {v : LatticeView c} (a : PairedOperation v) :
    SourceRequest v := ⟨a.entry,a.ready,a.kind,a.operation,a.admission,a.leftOperands,a.leftDomain⟩

def rightRequest {m : SourceModules y} {c : ResponseCore m} {v : LatticeView c} (a : PairedOperation v) :
    SourceRequest v := ⟨a.entry,a.ready,a.kind,a.operation,a.admission,a.rightOperands,a.rightDomain⟩

theorem paired_applications_use_identical_original_operation
    {m : SourceModules y} {c : ResponseCore m} {v : LatticeView c} (a : PairedOperation v) :
    (leftRequest a).kind = (rightRequest a).kind ∧
      HEq (leftRequest a).operation (rightRequest a).operation := ⟨rfl,HEq.rfl⟩

section ActualLattice
variable {d : OriginalPreparation y}
  {s0 : StateContext d.particles d.formation.1} {ops : StateOperations s0}
  (p : Programme (graphs ops) d.formation)
  (encoding : OriginalEncoding p (d.assemble d.formation.1))
  {Z : Type} {F : OriginalResidualCarriers d Z} (V0 : OriginalFullV d Z F)
  (J : OriginalSourceRelations p)
  (a : OriginalModuleInputs (source (sourcePreparation d p (constructedOutput p (d.assemble d.formation.1) encoding))))
  (sectors : a.SectorLedger) (product : a.ProductStatus sectors) (coupled : a.CoupledLedger sectors)
  {A : {A : a.Algebra // a.algebraQualified A}} {baseline : a.DefBase}

abbrev actualInputs := AASC.SMA4Retention.sourceInputs p
  (constructedOutput p (d.assemble d.formation.1) encoding) J a sectors product coupled

abbrev actualCore := core (receiveFullV p encoding V0) (actualInputs p encoding J a sectors product coupled)
  (AASC.SMA4Retention.sourceCore p (constructedOutput p (d.assemble d.formation.1) encoding)
    J a sectors product coupled (receiveFullV p encoding V0) A baseline)

variable {src : OriginalLatticeSource (actualCore p encoding V0 J a sectors product coupled (A := A) (baseline := baseline))}
  {w : src.Witness}

/-- The source comparison owns BOTH actual same-operation call/extraction
receipts, partial placement witnesses, original same-data gauge/same-load pair,
and the COMMON original beta/codec fixed independently of the reply values.
The original A5 gauge comparison of output assemblies is an INPUT: a common
operator token alone proves neither operand redescription nor output covariance.
No finished source/native response equality, neutrality, or NF is supplied. -/
structure ActualComparison (op : PairedOperation (src.view w)) where
  role : LedgerRole
  query : p.AD role
  common : ObservationCode p role query
  leftCode : encoding.code (resultIndex (leftRequest op)) (sourceOutput (leftRequest op)) role query = common
  rightCode : encoding.code (resultIndex (rightRequest op)) (sourceOutput (rightRequest op)) role query = common
  gauge : OriginalGaugeFamily (sourceOutput (leftRequest op)).assembly (sourceOutput (rightRequest op)).assembly
  sameDomain : OriginalSameDomain (sourceOutput (leftRequest op)).assembly (sourceOutput (rightRequest op)).assembly
  leftEntry : ApplicationEntry p (resultIndex (leftRequest op)) (sourceOutput (leftRequest op)) role query
  rightEntry : ApplicationEntry p (resultIndex (rightRequest op)) (sourceOutput (rightRequest op)) role query
  leftPlacement : TransportPlacement p (resultIndex (leftRequest op)) (sourceOutput (leftRequest op)) role query leftEntry
  rightPlacement : TransportPlacement p (resultIndex (rightRequest op)) (sourceOutput (rightRequest op)) role query rightEntry

def originalProbe {op : PairedOperation (src.view w)}
    (t : ActualComparison p encoding V0 J a sectors product coupled (A := A) (baseline := baseline) op) : OriginalProbe y :=
  ⟨d.formation.1,(sourceOutput (leftRequest op)).assembly,
    (sourceOutput (rightRequest op)).assembly,t.gauge,t.sameDomain⟩

theorem source_defined_output_tests_from_original_A5
    (physicalAdmission : OriginalAssemblyStanding y d.assemble)
    {op : PairedOperation (src.view w)}
    (t : ActualComparison p encoding V0 J a sectors product coupled (A := A) (baseline := baseline) op) :
    (p.answerEq t.role t.query).r
      (observe p (d.assemble d.formation.1) encoding.code _ (sourceOutput (leftRequest op)) t.role t.query)
      (observe p (d.assemble d.formation.1) encoding.code _ (sourceOutput (rightRequest op)) t.role t.query) := by
  unfold observe
  have leftCode := t.leftCode
  have rightCode := t.rightCode
  simp only [AASC.SMLatticeSource.resultIndex] at leftCode rightCode
  rw [leftCode,rightCode]
  exact t.common.respects _ _ (physicalAdmission
    (originalProbe p encoding V0 J a sectors product coupled (A := A) (baseline := baseline) t) t.role t.common.beta)

theorem actual_native_output_tests_from_original_A5
    (physicalAdmission : OriginalAssemblyStanding y d.assemble)
    {op : PairedOperation (src.view w)}
    (t : ActualComparison p encoding V0 J a sectors product coupled (A := A) (baseline := baseline) op)
    (nl : NativeLift (leftRequest op)) (nr : NativeLift (rightRequest op)) :
    (p.answerEq t.role t.query).r
      (nativeReply (leftRequest op) nl t.role t.query)
      (nativeReply (rightRequest op) nr t.role t.query) :=
  (p.answerEq t.role t.query).trans
    ((p.answerEq t.role t.query).symm (lattice_operation_action_square (leftRequest op) nl t.role t.query))
    ((p.answerEq t.role t.query).trans
      (source_defined_output_tests_from_original_A5 p encoding V0 J a sectors product coupled (A := A) (baseline := baseline) physicalAdmission t)
      (lattice_operation_action_square (rightRequest op) nr t.role t.query))

theorem actual_native_output_test_quotients_agree
    (physicalAdmission : OriginalAssemblyStanding y d.assemble)
    {op : PairedOperation (src.view w)}
    (t : ActualComparison p encoding V0 J a sectors product coupled (A := A) (baseline := baseline) op)
    (nl : NativeLift (leftRequest op)) (nr : NativeLift (rightRequest op)) :
    Quotient.mk (p.answerEq t.role t.query) (nativeReply (leftRequest op) nl t.role t.query) =
      Quotient.mk (p.answerEq t.role t.query) (nativeReply (rightRequest op) nr t.role t.query) :=
  Quotient.sound (actual_native_output_tests_from_original_A5
    p encoding V0 J a sectors product coupled physicalAdmission t nl nr)


theorem actual_comparison_keeps_both_source_extraction_boundaries
    {op : PairedOperation (src.view w)}
    (t : ActualComparison p encoding V0 J a sectors product coupled (A := A) (baseline := baseline) op)
    (nl : NativeLift (leftRequest op)) (nr : NativeLift (rightRequest op)) :
    p.supportsBoundary t.role t.query (nativeReply (leftRequest op) nl t.role t.query) t.leftEntry.boundary ∧
    p.supportsBoundary t.role t.query (nativeReply (rightRequest op) nr t.role t.query) t.rightEntry.boundary :=
  ⟨(p.boundarySupportStable t.role t.query _ _
      (lattice_operation_action_square (leftRequest op) nl t.role t.query) t.leftEntry.boundary).mp
      (actual_application_result_is_reported p (constructedOutput p (d.assemble d.formation.1) encoding) t.leftEntry),
   (p.boundarySupportStable t.role t.query _ _
      (lattice_operation_action_square (rightRequest op) nr t.role t.query) t.rightEntry.boundary).mp
      (actual_application_result_is_reported p (constructedOutput p (d.assemble d.formation.1) encoding) t.rightEntry)⟩


theorem both_actual_output_tests_are_on_original_fixed_target
    {op : PairedOperation (src.view w)}
    (t : ActualComparison p encoding V0 J a sectors product coupled (A := A) (baseline := baseline) op) :
    p.target _ _ t.role t.query t.leftEntry.domain = y.target ∧
      p.target _ _ t.role t.query t.rightEntry.domain = y.target :=
  ⟨registered_transport_is_on_fixed_original_target p t.leftPlacement,
    registered_transport_is_on_fixed_original_target p t.rightPlacement⟩

variable {ratio : SourceRatioProgramme (actualCore p encoding V0 J a sectors product coupled (A := A) (baseline := baseline))}
  {g : OriginalQualifications (modules (receiveFullV p encoding V0)
    (actualInputs p encoding J a sectors product coupled))}
  {rest : OriginalChargeRest (modules (receiveFullV p encoding V0)
    (actualInputs p encoding J a sectors product coupled)).chargeSite}
  (q : OriginalSourceQualification g (latticeRest src rest) ratio)

/-- THIS source-defined q, not an updated arbitrary old point. Source members
are retained separately from the computed native states; no exact alpha,
continuous standing, state/history identity or output product receipt follows.
-/
theorem same_qualified_point_lattice_coordinate_comparison
    (physicalAdmission : OriginalAssemblyStanding y d.assemble)
    {op : PairedOperation (src.view w)}
    (t : ActualComparison p encoding V0 J a sectors product coupled (A := A) (baseline := baseline) op)
    (nl : NativeLift (leftRequest op)) (nr : NativeLift (rightRequest op)) :
    (projectCharge (receivePoint q)).C.Q.read
      ((projectCharge (receivePoint q)).C.Q.Q
        (responseChargeClass (receivePoint q) (sourceResultUse src q w (leftRequest op)).source.response))
      t.role t.query =
    (projectCharge (receivePoint q)).C.Q.read
      ((projectCharge (receivePoint q)).C.Q.Q
        (responseChargeClass (receivePoint q) (sourceResultUse src q w (rightRequest op)).source.response))
      t.role t.query :=
  (output_member_coordinate_is_actual_native_readout src w (leftRequest op) nl
    (projectCharge (receivePoint q)).C.Q t.role t.query).trans
    ((actual_native_output_test_quotients_agree p encoding V0 J a sectors product coupled (A := A) (baseline := baseline)
      physicalAdmission t nl nr).trans
      (output_member_coordinate_is_actual_native_readout src w (rightRequest op) nr
        (projectCharge (receivePoint q)).C.Q t.role t.query).symm)

theorem qualified_point_keeps_complete_predecessor_residual_payload :
    forgetFullV p encoding (receivePoint q).parent.val.V = V0 :=
  complete_residual_payload_has_exact_receiving_inverse p encoding V0


/-- Whole actual per-test input/output readout: preserves the original gauge
probe, complete call/extraction/transport witnesses, actual native states and
raw replies and the SAME source-defined qualified point's full residual value.
No exact alpha, retention or identity is asserted for a computed native output.
-/
def qualifiedComparisonReadout
    {op : PairedOperation (src.view w)}
    (t : ActualComparison p encoding V0 J a sectors product coupled (A := A) (baseline := baseline) op)
    (nl : NativeLift (leftRequest op)) (nr : NativeLift (rightRequest op)) :=
  (t,(receivePoint q).parent.val.V,nativeOutput (leftRequest op) nl,
    nativeOutput (rightRequest op) nr,
    nativeReply (leftRequest op) nl t.role t.query,
    nativeReply (rightRequest op) nr t.role t.query)

end ActualLattice
end AASC.SMLatticeA5
