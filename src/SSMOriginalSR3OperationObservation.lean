import SSMOriginalSR3SourceExtraction

/-! Original A4 Defs4.6/4.10, PSM3 Defs4.1-4.3/Th5.2 and SR3 Def7.1.

The original neutral AD/answer/status families are fixed BEFORE the raw
declarations below. No feature-indexed Query, standing certificate, completed
profile equation, result selector, or unavailable-operation classifier occurs.

Native domains and receipts are COMPUTED from the actual declaration. Joint
assembly and partial-map values are computed before their original per-use
realization receipts are consumed. A pairing result stays in PairingValue.
Original extraction/status graphs and owner occurrence incidence remain
explicit original upstream source data. Their physical authority is not proved
by this signature. The full SR3 comparison/filter and fresh p3 are not claimed.
-/
namespace AASC.SMOriginalSR3OperationObservation
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMContextAlgebraicReader
  AASC.SMOriginalSR3CarrierIncidence AASC.SMOriginalSR3SourceExtraction
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R) (x : AlgRefInput p) (g : SourceContext x.carriers)
  (a : x.carriers.AlgebraIndex)

/-- Common container only. Every selected domain/receipt is constructed by
the declaration-specific definitions below, never supplied by an observer. -/
structure NativePort where
  Input : Type
  Domain : Input → Type
  Receipt : (i : Input) → Domain i → Type

structure DeclaredDomain (o : OperationDeclaration p x a)
    (e : R.E o.input.val.1 o.input.val.2) where
  domain : p.Domain ⟨o.input.val.1,o.input.val.2,o.inputContext,e⟩ o.role o.query
  callMatches : HEq
    (p.call ⟨o.input.val.1,o.input.val.2,o.inputContext,e⟩ o.role o.query domain)
    (ownedCall p x o.use)

/-- A particular original invocation, including the actual domain receipt.
No output alpha lift is manufactured for an unselected native result. -/
structure DeclaredReceipt (o : OperationDeclaration p x a)
    (e : R.E o.input.val.1 o.input.val.2) (d : DeclaredDomain p x a o e) where
  output : R.E o.target.val.1 o.target.val.2
  native : OperationDeclaration.nativeGraph p x a o e output
  domainMatches : native.1.domain = d.domain

def operationPort (o : OperationDeclaration p x a) : NativePort where
  Input := At p x a o.input o.inputContext
  Domain := fun i => DeclaredDomain p x a o i.original
  Receipt := fun i d => DeclaredReceipt p x a o i.original d

def JointInputs (j : JointDeclaration p x a) :=
  (i : j.Part) → At p x a (j.factorSite i) (j.factorContext i)

/-- Actual original assembly availability BEFORE the subsequent application.
The algebraic input is j.algebraicAssembly.value, not an independent At.value.
The original realization/assembly/call receipts are partial source data. -/
structure JointDomain (j : JointDeclaration p x a) (f : JointInputs p x a j) where
  assembled : j.algebraicAssembly.Domain (fun i => (f i).value)
  original : R.E j.operation.input.val.1 j.operation.input.val.2
  realization : x.carriers.alpha a j.operation.input original
    (j.algebraicAssembly.value (fun i => (f i).value) assembled)
  carrier : x.carriers.CarrierAt a j.operation.input
  carrierUse : x.carriers.carrierUse a j.operation.input j.operation.inputContext
    original (j.algebraicAssembly.value (fun i => (f i).value) assembled)
    realization carrier
  assembly : j.nativeAssembly (fun i => (f i).original) original
  applicationDomain : DeclaredDomain p x a j.operation original

def jointApplicationInput {j : JointDeclaration p x a} {f : JointInputs p x a j}
    (d : JointDomain p x a j f) : At p x a j.operation.input j.operation.inputContext where
  original := d.original
  value := j.algebraicAssembly.value (fun i => (f i).value) d.assembled
  alpha := d.realization
  carrier := d.carrier
  receipt := d.carrierUse

def jointPort (j : JointDeclaration p x a) : NativePort where
  Input := JointInputs p x a j
  Domain := JointDomain p x a j
  Receipt := fun _ d => DeclaredReceipt p x a j.operation d.original d.applicationDomain

theorem joint_input_is_computed {j : JointDeclaration p x a}
    {f : JointInputs p x a j} (d : JointDomain p x a j f) :
    (jointApplicationInput p x a d).value =
      j.algebraicAssembly.value (fun i => (f i).value) d.assembled := rfl

def jointReceiptToOriginalGraph {j : JointDeclaration p x a}
    {f : JointInputs p x a j} (d : JointDomain p x a j f)
    (w : (jointPort p x a j).Receipt f d) :
    JointDeclaration.nativeGraph p x a j (fun i => (f i).original) w.output :=
  ⟨d.original,d.assembly,w.native⟩

/-- An output realization is retained only when this original use supplies it.
Its existence is not inferred from a native success or imposed on every call. -/
structure RealizedJointResult {j : JointDeclaration p x a}
    {f : JointInputs p x a j} (d : JointDomain p x a j f)
    (w : (jointPort p x a j).Receipt f d) where
  value : x.carriers.V a j.operation.target
  alpha : x.carriers.alpha a j.operation.target w.output value
  carrier : x.carriers.CarrierAt a j.operation.target
  receipt : x.carriers.carrierUse a j.operation.target j.operation.outputContext
    w.output value alpha carrier
  license : (OperationDeclaration.algebraic p x a j.operation).License
  available : (OperationDeclaration.algebraic p x a j.operation).domain license
    (jointApplicationInput p x a d).value

def jointOccurrence {j : JointDeclaration p x a} {f : JointInputs p x a j}
    (d : JointDomain p x a j f) (w : (jointPort p x a j).Receipt f d)
    (r : RealizedJointResult p x a d w) : JointOccurrence p x a j where
  factor := f
  operation := {
    input := jointApplicationInput p x a d
    output := ⟨w.output,r.value,r.alpha,r.carrier,r.receipt⟩
    native := w.native
    license := r.license
    available := r.available }
  assembly := d.assembly
  assembled := d.assembled

theorem joint_occurrence_keeps_computed_input {j : JointDeclaration p x a}
    {f : JointInputs p x a j} (d : JointDomain p x a j f)
    (w : (jointPort p x a j).Receipt f d) (r : RealizedJointResult p x a d w) :
    (jointOccurrence p x a d w r).operation.input.value =
      j.algebraicAssembly.value (fun i => (f i).value) d.assembled := rfl

structure PairInputs (d : DualDeclaration p x a) where
  leftContext : ClassifiedContext k d.left.val.1 d.left.val.2
  rightContext : ClassifiedContext k d.right.val.1 d.right.val.2
  left : At p x a d.left leftContext
  right : At p x a d.right rightContext

def pairPort (d : DualDeclaration p x a) : NativePort where
  Input := PairInputs p x a d
  Domain := fun i => PLift (d.pairing.Domain (i.left.value,i.right.value))
  Receipt := fun i h => d.nativePairing i.left.original i.right.original
    (d.pairing.value (i.left.value,i.right.value) h.down)

def pairValue {d : DualDeclaration p x a} (i : (pairPort p x a d).Input)
    (h : (pairPort p x a d).Domain i) : d.PairingValue :=
  d.pairing.value (i.left.value,i.right.value) h.down

def pairingOccurrence {d : DualDeclaration p x a} (i : (pairPort p x a d).Input)
    (h : (pairPort p x a d).Domain i) (w : (pairPort p x a d).Receipt i h) :
    DualOccurrence p x a d where
  leftContext := i.leftContext
  rightContext := i.rightContext
  left := i.left
  right := i.right
  available := h.down
  native := w

theorem pairing_uses_literal_heterogeneous_value {d : DualDeclaration p x a}
    (i : (pairPort p x a d).Input) (h : (pairPort p x a d).Domain i) :
    pairValue p x a i h = d.pairing.value (i.left.value,i.right.value) h.down := rfl

/-- The original native call belonging to a particular original algebraic map.
Contexts, neutral request and use are upstream raw operands, not preservation
proofs. The old partial map is the literal parameter f, not another callback. -/
structure SourceMap (u v : SourceSite (programme p))
    (_f : PartialMap (x.carriers.V a u) (x.carriers.V a v)) where
  inputContext : ClassifiedContext k u.val.1 u.val.2
  outputContext : ClassifiedContext k v.val.1 v.val.2
  role : LedgerRole
  query : p.AD role
  use : OwnedUse p x u inputContext v

def SourceMap.operation {u v : SourceSite (programme p)}
    {f : PartialMap (x.carriers.V a u) (x.carriers.V a v)}
    (m : SourceMap p x a u v f) : OperationDeclaration p x a where
  input := u
  target := v
  inputContext := m.inputContext
  outputContext := m.outputContext
  role := m.role
  query := m.query
  use := m.use

structure MapDomain {u v : SourceSite (programme p)}
    {f : PartialMap (x.carriers.V a u) (x.carriers.V a v)}
    (m : SourceMap p x a u v f) (i : At p x a u m.inputContext) where
  defined : f.Domain i.value
  nativeDomain : DeclaredDomain p x a (SourceMap.operation p x a m) i.original

structure MapReceipt {u v : SourceSite (programme p)}
    {f : PartialMap (x.carriers.V a u) (x.carriers.V a v)}
    (m : SourceMap p x a u v f) (i : At p x a u m.inputContext)
    (h : MapDomain p x a m i) where
  original : R.E v.val.1 v.val.2
  alpha : x.carriers.alpha a v original (f.value i.value h.defined)
  carrier : x.carriers.CarrierAt a v
  carrierUse : x.carriers.carrierUse a v m.outputContext original
    (f.value i.value h.defined) alpha carrier
  native : OperationDeclaration.nativeGraph p x a (SourceMap.operation p x a m)
    i.original original
  domainMatches : native.1.domain = h.nativeDomain.domain

def mapPort {u v : SourceSite (programme p)}
    {f : PartialMap (x.carriers.V a u) (x.carriers.V a v)}
    (m : SourceMap p x a u v f) : NativePort where
  Input := At p x a u m.inputContext
  Domain := MapDomain p x a m
  Receipt := MapReceipt p x a m

def mapOutput {u v : SourceSite (programme p)}
    {f : PartialMap (x.carriers.V a u) (x.carriers.V a v)}
    (m : SourceMap p x a u v f) {i : (mapPort p x a m).Input}
    {h : (mapPort p x a m).Domain i} (w : (mapPort p x a m).Receipt i h) :
    At p x a v m.outputContext where
  original := w.original
  value := f.value i.value h.defined
  alpha := w.alpha
  carrier := w.carrier
  receipt := w.carrierUse

theorem partial_map_output_is_computed {u v : SourceSite (programme p)}
    {f : PartialMap (x.carriers.V a u) (x.carriers.V a v)}
    (m : SourceMap p x a u v f) {i : (mapPort p x a m).Input}
    {h : (mapPort p x a m).Domain i} (w : (mapPort p x a m).Receipt i h) :
    (mapOutput p x a m w).value = f.value i.value h.defined := rfl

variable {Z : Type} {C : AbelianRefinement (SourceChargeSite p x g)}
  {schema : OriginalZSchema p x g C Z} {z : Z}

inductive JointCode (d : Declarations p x a g C schema z) where
  | directSum (n : d.Sum)
  | tensor (n : d.Tensor)
  | independent (n : d.Tensor) (t : (d.tensor n).IndependentPresentation)
  | alternativeSum (n : d.Tensor) (t : (d.tensor n).SumPresentation)

def jointDeclaration {d : Declarations p x a g C schema z}
    (c : JointCode p x g a d) : JointDeclaration p x a :=
  match c with
  | .directSum n => (d.sum n).joint
  | .tensor n => (d.tensor n).joint
  | .independent n t => (d.tensor n).independent t
  | .alternativeSum n t => ((d.tensor n).sumPresentation t).joint

inductive MapCode (d : Declarations p x a g C schema z) where
  | inclusion (n : d.Sum) (i : (d.sum n).joint.Part)
  | projection (n : d.Sum) (i : (d.sum n).joint.Part)
  | alternativeInclusion (n : d.Tensor) (t : (d.tensor n).SumPresentation)
      (i : ((d.tensor n).sumPresentation t).joint.Part)
  | alternativeProjection (n : d.Tensor) (t : (d.tensor n).SumPresentation)
      (i : ((d.tensor n).sumPresentation t).joint.Part)
  | restriction (n : d.Asymmetric) (b : (d.asymmetric n).Branch)

def mapInput {d : Declarations p x a g C schema z}
    (c : MapCode p x g a d) : SourceSite (programme p) :=
  match c with
  | .inclusion n i => (d.sum n).joint.factorSite i
  | .projection n _ => (d.sum n).joint.operation.target
  | .alternativeInclusion n t i => ((d.tensor n).sumPresentation t).joint.factorSite i
  | .alternativeProjection n t _ => ((d.tensor n).sumPresentation t).joint.operation.target
  | .restriction n _ => (d.asymmetric n).parent

def mapTarget {d : Declarations p x a g C schema z}
    (c : MapCode p x g a d) : SourceSite (programme p) :=
  match c with
  | .inclusion n _ => (d.sum n).joint.operation.target
  | .projection n i => (d.sum n).joint.factorSite i
  | .alternativeInclusion n t _ => ((d.tensor n).sumPresentation t).joint.operation.target
  | .alternativeProjection n t i => ((d.tensor n).sumPresentation t).joint.factorSite i
  | .restriction n b => ((d.asymmetric n).branchOperation b).input

def mapFunction {d : Declarations p x a g C schema z} (c : MapCode p x g a d) :
    PartialMap (x.carriers.V a (mapInput p x g a c))
      (x.carriers.V a (mapTarget p x g a c)) :=
  match c with
  | .inclusion n i => (d.sum n).inclusion i
  | .projection n i => (d.sum n).projection i
  | .alternativeInclusion n t i => ((d.tensor n).sumPresentation t).inclusion i
  | .alternativeProjection n t i => ((d.tensor n).sumPresentation t).projection i
  | .restriction n b => (d.asymmetric n).sourceRestriction b

def MapSources (d : Declarations p x a g C schema z) :=
  (c : MapCode p x g a d) → SourceMap p x a
    (mapInput p x g a c) (mapTarget p x g a c) (mapFunction p x g a c)

inductive HigherCode (d : Declarations p x a g C schema z) where
  | joint (c : JointCode p x g a d)
  | pairing (n : d.Dual)
  | partialMap (c : MapCode p x g a d)

/-- Source case dispatch is literal. No raw Graph/Domain field can replace
the selected original computation in this dispatcher. -/
def higherPort {d : Declarations p x a g C schema z}
    (maps : MapSources p x g a d) (c : HigherCode p x g a d) : NativePort :=
  match c with
  | .joint j => jointPort p x a (jointDeclaration p x g a j)
  | .pairing n => pairPort p x a (d.dual n)
  | .partialMap f => mapPort p x a (maps f)

/-- Primitive ORIGINAL extraction graphs on the computed whole native receipt.
The neutral p.AD and its answer/status quotients were fixed before any feature
declaration. This structure supplies no standing or preservation theorem. -/
structure OriginalExtraction (c : NativePort) (i : c.Input) where
  boundary : (d : c.Domain i) → c.Receipt i d →
    (r : LedgerRole) → (q : p.AD r) → p.BoundaryAnswer r q → Type
  status : (r : LedgerRole) → (q : p.AD r) → p.Status r q → Type

def observe {c : NativePort} {i : c.Input} (e : OriginalExtraction p c i)
    (r : LedgerRole) (q : p.AD r) : Reply p r q where
  boundary := fun b => Nonempty (Σ d : c.Domain i, Σ w : c.Receipt i d,
    Σ raw : p.BoundaryAnswer r q,
      e.boundary d w r q raw × PLift ((p.boundaryEq r q).r raw b))
  status := fun b => Nonempty (Σ raw : p.Status r q,
    e.status r q raw × PLift ((p.statusEq r q).r raw b))

def available (c : NativePort) (i : c.Input) : Prop := Nonempty (c.Domain i)

theorem observed_boundary_has_original_domain {c : NativePort} {i : c.Input}
    (e : OriginalExtraction p c i) (r : LedgerRole) (q : p.AD r)
    (b : p.BoundaryAnswer r q) :
    (observe p e r q).boundary b → available c i := by
  rintro ⟨⟨d,_,_,_⟩⟩
  exact ⟨d⟩

theorem original_extraction_is_reported {c : NativePort} {i : c.Input}
    (e : OriginalExtraction p c i) (d : c.Domain i) (w : c.Receipt i d)
    (r : LedgerRole) (q : p.AD r) (b : p.BoundaryAnswer r q)
    (h : e.boundary d w r q b) : (observe p e r q).boundary b :=
  ⟨⟨d,w,b,h,⟨(p.boundaryEq r q).refl b⟩⟩⟩

theorem boundary_support_respects_original_quotient {c : NativePort} {i : c.Input}
    (e : OriginalExtraction p c i) (r : LedgerRole) (q : p.AD r)
    (b b' : p.BoundaryAnswer r q) (same : (p.boundaryEq r q).r b b') :
    (observe p e r q).boundary b ↔ (observe p e r q).boundary b' := by
  constructor
  · rintro ⟨⟨d,w,raw,h,eq⟩⟩
    exact ⟨⟨d,w,raw,h,⟨(p.boundaryEq r q).trans eq.down same⟩⟩⟩
  · rintro ⟨⟨d,w,raw,h,eq⟩⟩
    exact ⟨⟨d,w,raw,h,⟨(p.boundaryEq r q).trans eq.down ((p.boundaryEq r q).symm same)⟩⟩⟩

theorem recorded_status_does_not_require_success {c : NativePort} {i : c.Input}
    (e : OriginalExtraction p c i) (r : LedgerRole) (q : p.AD r)
    (b : p.Status r q) (h : e.status r q b) :
    (observe p e r q).status b :=
  ⟨⟨b,h,⟨(p.statusEq r q).refl b⟩⟩⟩

theorem unavailable_has_no_boundary_result {c : NativePort} {i : c.Input}
    (e : OriginalExtraction p c i) (unavailable : ¬ available c i)
    (r : LedgerRole) (q : p.AD r) (b : p.BoundaryAnswer r q) :
    ¬ (observe p e r q).boundary b := by
  intro h
  exact unavailable (observed_boundary_has_original_domain p e r q b h)

/-- No status is invented from absence of an application or domain. A supplied
original status survives even when the operation is unavailable. -/
theorem status_survives_unavailable_domain {c : NativePort} {i : c.Input}
    (e : OriginalExtraction p c i) (unavailable : ¬ available c i)
    (r : LedgerRole) (q : p.AD r) (b : p.Status r q) (h : e.status r q b) :
    (observe p e r q).status b ∧
      ∀ v : p.BoundaryAnswer r q, ¬ (observe p e r q).boundary v :=
  ⟨recorded_status_does_not_require_success p e r q b h,
    fun v => unavailable_has_no_boundary_result p e unavailable r q v⟩

/-- The actual original source owner is received before filtering. Its raw
operation payload and source occurrence/extraction graphs are original inputs;
physical interpretation is NOT inferred from their names or ledger index.
Every later declaration and observation below uses this SAME occurrence graph.
No separately supplied FullSource or finished comparison is an input. -/
structure OriginalOwner {F : OriginalResidualCarriers (sourcePreparation g) Z}
    (full : OriginalFullV (sourcePreparation g) Z F) where
  earlier : EarlierInputs p x g
  anomalySchema : OriginalZSchema p x g C Z
  raw : (a : x.carriers.AlgebraIndex) →
    Declarations p x a g C anomalySchema full.sourceZ
  maps : (a : x.carriers.AlgebraIndex) → MapSources p x g a (raw a)
  Occurrence : (a : x.carriers.AlgebraIndex) → y.roles.representation y.target →
    Formation y → (c : HigherCode p x g a (raw a)) →
    (higherPort p x g a (maps a) c).Input → Type
  extraction : (a : x.carriers.AlgebraIndex) → (f : Formation y) →
    (c : HigherCode p x g a (raw a)) →
    (i : (higherPort p x g a (maps a) c).Input) →
    Occurrence a (earlier.repLedger a) f c i →
    (d : (higherPort p x g a (maps a) c).Domain i) →
    (higherPort p x g a (maps a) c).Receipt i d →
    (r : LedgerRole) → (q : p.AD r) → p.BoundaryAnswer r q → Type
  status : (a : x.carriers.AlgebraIndex) → (f : Formation y) →
    (c : HigherCode p x g a (raw a)) →
    (i : (higherPort p x g a (maps a) c).Input) →
    Occurrence a (earlier.repLedger a) f c i →
    (r : LedgerRole) → (q : p.AD r) → p.Status r q → Type
  ProductIncident : (s : earlier.SectorLedger) → (prod : earlier.ProductStatus s) →
    (coupled : earlier.CoupledLedger s) → (a : x.carriers.AlgebraIndex) →
    Feature p x a g (raw a) → earlier.ProductRole s prod coupled → Type

variable {F : OriginalResidualCarriers (sourcePreparation g) Z}
  {full : OriginalFullV (sourcePreparation g) Z F}

def ownerFullSource (o : OriginalOwner p x g (C := C) full) : FullSource p x g C full where
  earlier := o.earlier
  anomalySchema := o.anomalySchema
  declarations := o.raw
  ProductIncident := o.ProductIncident

structure OwnerUse (o : OriginalOwner p x g (C := C) full)
    (a : x.carriers.AlgebraIndex) where
  formation : Formation y
  code : HigherCode p x g a (o.raw a)
  input : (higherPort p x g a (o.maps a) code).Input
  occurrence : o.Occurrence a (o.earlier.repLedger a) formation code input

def ownedExtraction (o : OriginalOwner p x g (C := C) full) (u : OwnerUse p x g o a) :
    OriginalExtraction p (higherPort p x g a (o.maps a) u.code) u.input where
  boundary := o.extraction a u.formation u.code u.input u.occurrence
  status := o.status a u.formation u.code u.input u.occurrence

def ownedObserve (o : OriginalOwner p x g (C := C) full) (u : OwnerUse p x g o a)
    (r : LedgerRole) (q : p.AD r) : Reply p r q :=
  observe p (ownedExtraction p x g a o u) r q

theorem owned_extraction_consumes_literal_source_occurrence
    (o : OriginalOwner p x g (C := C) full) (u : OwnerUse p x g o a)
    (d : (higherPort p x g a (o.maps a) u.code).Domain u.input)
    (w : (higherPort p x g a (o.maps a) u.code).Receipt u.input d)
    (r : LedgerRole) (q : p.AD r) (b : p.BoundaryAnswer r q) :
    (ownedExtraction p x g a o u).boundary d w r q b =
      o.extraction a u.formation u.code u.input u.occurrence d w r q b := rfl

theorem declarations_are_literal_owner_projections
    (o : OriginalOwner p x g (C := C) full) :
    (ownerFullSource p x g o).declarations a = o.raw a := rfl

theorem declaration_owner_is_original_anchor (o : OriginalOwner p x g (C := C) full) :
    (ownerFullSource p x g o).earlier.repLedger a = y.anchors.representation :=
  o.earlier.repLedgerSource a

/-- This signature is for the actual higher-operation graph of ONE original
use. It is not named or asserted to be the complete fifteen-column SR3 profile. -/
def ownedSignature (o : OriginalOwner p x g (C := C) full) (u : OwnerUse p x g o a) :=
  fun (r : LedgerRole) (q : p.AD r) => Quotient.mk (replyEq p r q) (ownedObserve p x g a o u r q)

theorem actual_higher_signature_exact (o : OriginalOwner p x g (C := C) full)
    (u v : OwnerUse p x g o a) :
    ownedSignature p x g a o u = ownedSignature p x g a o v ↔
      ∀ r q, (replyEq p r q).r
        (ownedObserve p x g a o u r q) (ownedObserve p x g a o v r q) := by
  constructor
  · intro h r q
    exact Quotient.exact (congrFun (congrFun h r) q)
  · intro h
    funext r q
    exact Quotient.sound (h r q)

/-- A real source probe on whole receipts cannot be discarded just because
the selected endpoint projection agrees. This is a regression implication,
not a claim that a particular physical source has a separating probe. -/
theorem endpoint_projection_does_not_override_original_graph_probe
    (o : OriginalOwner p x g (C := C) full) {T : Type}
    (endpoint : OwnerUse p x g o a → T) (u v : OwnerUse p x g o a)
    (same : endpoint u = endpoint v) (r : LedgerRole) (q : p.AD r)
    (b : p.BoundaryAnswer r q)
    (left : (ownedObserve p x g a o u r q).boundary b)
    (right : ¬ (ownedObserve p x g a o v r q).boundary b) :
    ¬ (∀ s t : OwnerUse p x g o a, endpoint s = endpoint t →
      ownedSignature p x g a o s = ownedSignature p x g a o t) := by
  intro collapse
  have eq := (actual_higher_signature_exact p x g a o u v).mp (collapse u v same)
  exact right (((eq r q).1 b).mp left)

end AASC.SMOriginalSR3OperationObservation
