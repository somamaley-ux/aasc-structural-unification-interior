import SSMOriginalLatticeA5Incidence

/-! Original PSM4/PSM6/SR4 lattice residual receiving construction.
The whole ORIGINAL source inventory, its partial application/query domains,
status and restriction data are conditional source inputs, fixed before V/q.
The fiber theorem reindexes that inventory; it cannot certify an arbitrary
carrier as the original inventory or make every application active.
Native operations are constructed from the same E-only programme. Full RedCh
is extended before V/q, preserving every original ratio field and remaining
payload. Normalized replies and whole-domain distinction/collapse are derived
using the SAME Res/refinement. No source charge equals reduced charge premise,
finished native/NF matching field, full Klat or Stage5A acceptance is introduced.
-/
namespace AASC.SMLatticeResidual
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment AASC.SMAbelianAction
  AASC.SMAuthoritativeRatio AASC.SMPreparedSource AASC.SMResidualRatio
  AASC.SMLatticeSource
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D} {d : OriginalPreparation y}

/-- Actual original whole lattice witness and E-only operation projections.
Witness/Member/Ready are the original source objects, not qualification derived
from these field types. Source origin, local finiteness and original admission
remain their source-qualified hypotheses. No V/Core/NF/q occurs here. -/
structure RawProgramme (d : OriginalPreparation y) where
  Witness : Type
  Entry : Witness → Type
  Member : (w : Witness) → Entry w → Type
  Ready : (w : Witness) → Entry w → Type
  memberIndex : (w : Witness) → (e : Entry w) → Member w e → ParticleIndex d.particles d.formation
  memberState : (w : Witness) → (e : Entry w) → (u : Member w e) → d.responses.E (memberIndex w e u)
  Operation : (w : Witness) → Entry w → OperationKind → Type
  admission : (w : Witness) → (e : Entry w) → (k : OperationKind) → Operation w e k → Type
  outputIndex : (w : Witness) → (e : Entry w) → (k : OperationKind) → Operation w e k →
    (Operand k → ParticleIndex d.particles d.formation) → ParticleIndex d.particles d.formation
  Domain : (w : Witness) → (e : Entry w) → (k : OperationKind) → (op : Operation w e k) →
    (is : Operand k → ParticleIndex d.particles d.formation) → ((s : Operand k) → d.responses.E (is s)) → Type
  operation : (w : Witness) → (e : Entry w) → (k : OperationKind) → (op : Operation w e k) →
    (is : Operand k → ParticleIndex d.particles d.formation) → (es : (s : Operand k) → d.responses.E (is s)) →
    Domain w e k op is es → d.responses.E (outputIndex w e k op is)

structure RawApplication (P : RawProgramme d) where
  origin : P.Witness
  entry : P.Entry origin
  ready : P.Ready origin entry
  kind : OperationKind
  operation : P.Operation origin entry kind
  admission : P.admission origin entry kind operation
  operands : Operand kind → P.Member origin entry
  domain : P.Domain origin entry kind operation
    (fun s => P.memberIndex origin entry (operands s))
    (fun s => P.memberState origin entry (operands s))

def rawIndices {P : RawProgramme d} (a : RawApplication P) :=
  fun s => P.memberIndex a.origin a.entry (a.operands s)

def rawStates {P : RawProgramme d} (a : RawApplication P) :=
  fun s => P.memberState a.origin a.entry (a.operands s)

def rawOutputIndex {P : RawProgramme d} (a : RawApplication P) :=
  P.outputIndex a.origin a.entry a.kind a.operation (rawIndices a)

def rawOutput {P : RawProgramme d} (a : RawApplication P) : d.responses.E (rawOutputIndex a) :=
  P.operation a.origin a.entry a.kind a.operation (rawIndices a) (rawStates a) a.domain

/-- Original source closure in W_R only, not a native/NF comparison. This does
not define the original source's physical qualification or local finiteness. -/
structure RawClosure (P : RawProgramme d) where
  outputMember : (a : RawApplication P) → P.Member a.origin a.entry
  sourceReadback : ∀ a r q, (d.responses.answerEq r q).r
    (d.responses.W_R (P.memberIndex a.origin a.entry (outputMember a))
      (P.memberState a.origin a.entry (outputMember a)) r q)
    (d.responses.W_R (rawOutputIndex a) (rawOutput a) r q)

section Native
variable {Z : Type} {F : OriginalResidualCarriers d Z}
  {V : OriginalFullV d Z F} {a : OriginalModuleInputs (source d)}
  {c : OriginalCoreInputs (modules V a)}

/-- Particular original alpha/retention/product receipt at a fixed raw member.
The E value is already fixed; no equality to an arbitrary old CoreUse is assumed. -/
structure MemberLift (i : ParticleIndex d.particles d.formation) (e : d.responses.E i) where
  value : a.V c.A.val i
  realization : a.alpha c.A.val i e value
  retained : a.retainedResponse c.A.val ⟨i,e,value,realization⟩
  productRole : a.ProductRole c.sectors c.product c.coupled
  productWitness : a.productIncidence c.sectors c.product c.coupled c.A.val
    ⟨i,e,value,realization⟩ productRole

def memberUse {i : ParticleIndex d.particles d.formation} {e : d.responses.E i}
    (u : MemberLift (V := V) (a := a) (c := c) i e) : CoreUse (core V a c) :=
  ⟨⟨i,e,u.value,u.realization⟩,u.retained,u.productRole,u.productWitness⟩

/-- Original licensed native half and domain/action laws for THIS raw
programme. PSM3 licensing is an explicit original input, not an NF guard. -/
structure NativeProgramme (P : RawProgramme d) where
  member : (w : P.Witness) → (e : P.Entry w) → (u : P.Member w e) →
    MemberLift (V := V) (a := a) (c := c) (P.memberIndex w e u) (P.memberState w e u)
  Domain : (w : P.Witness) → (e : P.Entry w) → (k : OperationKind) → (op : P.Operation w e k) →
    (is : Operand k → ParticleIndex d.particles d.formation) → ((s : Operand k) → a.V c.A.val (is s)) → Type
  operation : (w : P.Witness) → (e : P.Entry w) → (k : OperationKind) → (op : P.Operation w e k) →
    (is : Operand k → ParticleIndex d.particles d.formation) → (vs : (s : Operand k) → a.V c.A.val (is s)) →
    Domain w e k op is vs → a.V c.A.val (P.outputIndex w e k op is)
  domainLift : ∀ w e k op, P.admission w e k op → ∀ is es vs,
    (∀ s, WitnessComparison (core V a c) (is s) (es s) (vs s)) →
    P.Domain w e k op is es → Nonempty (Domain w e k op is vs)
  actionSquare : ∀ w e k op, P.admission w e k op → ∀ is es vs,
    (∀ s, WitnessComparison (core V a c) (is s) (es s) (vs s)) →
    ∀ (sd : P.Domain w e k op is es) (nd : Domain w e k op is vs),
    WitnessComparison (core V a c) (P.outputIndex w e k op is)
      (P.operation w e k op is es sd) (operation w e k op is vs nd)

def operationProgramme {P : RawProgramme d} (n : NativeProgramme (V := V) (a := a) (c := c) P)
    (w : P.Witness) (e : P.Entry w) : OperationProgramme (core V a c) where
  Operation := P.Operation w e
  admission := P.admission w e
  outputIndex := P.outputIndex w e
  SourceDomain := P.Domain w e
  sourceOperation := P.operation w e
  NativeDomain := n.Domain w e
  nativeOperation := n.operation w e
  domainLift := n.domainLift w e
  actionSquare := n.actionSquare w e

def nativeView {P : RawProgramme d} (n : NativeProgramme (V := V) (a := a) (c := c) P)
    (w : P.Witness) : LatticeView (core V a c) where
  Entry := P.Entry w
  Member := P.Member w
  Ready := P.Ready w
  memberInput := fun e u => memberUse (n.member w e u)
  programme := operationProgramme n w

def forgetRequest {P : RawProgramme d} (n : NativeProgramme (V := V) (a := a) (c := c) P)
    {w : P.Witness} (u : SourceRequest (nativeView n w)) : RawApplication P :=
  ⟨w,u.entry,u.ready,u.kind,u.operation,u.admission,u.operands,u.domain⟩

def receiveRequest {P : RawProgramme d} (n : NativeProgramme (V := V) (a := a) (c := c) P)
    (u : RawApplication P) : SourceRequest (nativeView n u.origin) :=
  ⟨u.entry,u.ready,u.kind,u.operation,u.admission,u.operands,u.domain⟩

theorem raw_application_receiving_retains_entire_domain {P : RawProgramme d}
    (n : NativeProgramme (V := V) (a := a) (c := c) P) (u : RawApplication P) :
    forgetRequest n (receiveRequest n u) = u := by cases u; rfl

theorem native_request_receiving_retains_entire_domain {P : RawProgramme d}
    (n : NativeProgramme (V := V) (a := a) (c := c) P) {w : P.Witness}
    (u : SourceRequest (nativeView n w)) : receiveRequest n (forgetRequest n u) = u := by cases u; rfl

theorem forgotten_output_is_actual_raw_operation {P : RawProgramme d}
    (n : NativeProgramme (V := V) (a := a) (c := c) P) {w : P.Witness}
    (u : SourceRequest (nativeView n w)) :
    rawOutput (forgetRequest n u) = AASC.SMLatticeSource.sourceOutput u := rfl

def nativeSource {P : RawProgramme d} (n : NativeProgramme (V := V) (a := a) (c := c) P)
    (laws : RawClosure P) : OriginalLatticeSource (core V a c) where
  Witness := P.Witness
  view := nativeView n
  laws := fun _ =>
    { outputMember := fun u => laws.outputMember (forgetRequest n u)
      outputWitness := fun u => laws.sourceReadback (forgetRequest n u) }

theorem source_result_member_is_original_closure {P : RawProgramme d}
    (n : NativeProgramme (V := V) (a := a) (c := c) P) (laws : RawClosure P)
    {w : P.Witness} (u : SourceRequest (nativeView n w)) :
    ((nativeSource n laws).laws w).outputMember u = laws.outputMember (forgetRequest n u) := rfl
end Native

/- Genuine complete ORIGINAL residual inventory at x, not an arbitrary Type
certified by a completeness label. Record retains ALL original status data,
including inactive/failed records. Domain is the original partial paired-query
domain; neither its decision nor an inhabitant for every record is supplied.
The two applications belong to the SAME original paired residual test. -/
/-- Fixed original source schema, supplied before the Type0 whole source value.
Schema families do not assert that every residual/application is inhabited. -/
structure InventorySchema (P : RawProgramme d)
    (r : OriginalRefinementData d.reduction d.schema)
    (x : ResidualImage d.reduction) (h : r.Retained x) where
  Record : Type
  Domain : Record → Type
  OriginalComparison : RawApplication P → RawApplication P → Type
  Status : Type
  Restriction : Type
  Answer : (w : Record) → Domain w → Type

variable {P : RawProgramme d} {r : OriginalRefinementData d.reduction d.schema}
  {x : ResidualImage d.reduction} {hx : r.Retained x}

/-- Whole original DATA in the fixed schema. Inactive records and all actual
status/restriction data are retained, not filtered by the admitted query domain. -/
structure OriginalInventory (K : InventorySchema P r x hx) where
  left : (w : K.Record) → K.Domain w → RawApplication P
  right : (w : K.Record) → K.Domain w → RawApplication P
  comparison : ∀ w hd, K.OriginalComparison (left w hd) (right w hd)
  status : K.Record → K.Status
  restriction : (w : K.Record) → K.Domain w → K.Restriction
  queryLeft : (w : K.Record) → K.Domain w → d.reduction.ChargeQuery
  queryRight : (w : K.Record) → K.Domain w → d.reduction.ChargeQuery
  answerEq : (w : K.Record) → (hd : K.Domain w) → Setoid (K.Answer w hd)
  extractLeft : (w : K.Record) → (hd : K.Domain w) → d.reduction.ChargeAnswer (queryLeft w hd) → K.Answer w hd
  extractRight : (w : K.Record) → (hd : K.Domain w) → d.reduction.ChargeAnswer (queryRight w hd) → K.Answer w hd
  leftRespects : ∀ w hd u v, (d.reduction.chargeEq (queryLeft w hd)).r u v →
    (answerEq w hd).r (extractLeft w hd u) (extractLeft w hd v)
  rightRespects : ∀ w hd u v, (d.reduction.chargeEq (queryRight w hd)).r u v →
    (answerEq w hd).r (extractRight w hd u) (extractRight w hd v)

variable {K : InventorySchema P r x hx}

abbrev OriginalInventory.Record (_z : OriginalInventory K) := K.Record
abbrev OriginalInventory.Domain (_z : OriginalInventory K) := K.Domain

/-- Original fixed source schema family; data are supplied only at actual V's
own original residual/retention. This is not all-source occupancy. -/
abbrev SchemaFamily (P : RawProgramme d) :=
  (r : OriginalRefinementData d.reduction d.schema) → (x : ResidualImage d.reduction) →
    (hx : r.Retained x) → InventorySchema P r x hx

abbrev Active (z : OriginalInventory K) := Σ w : z.Record, z.Domain w

def applicationPair (z : OriginalInventory K) (w : Active z) :=
  (z.left w.1 w.2,z.right w.1 w.2)

def Fiber (z : OriginalInventory K) (ab : RawApplication P × RawApplication P) :=
  {w : Active z // applicationPair z w = ab}

def indexOriginal (z : OriginalInventory K) (w : Active z) :
    Σ ab : RawApplication P × RawApplication P, Fiber z ab :=
  ⟨applicationPair z w,⟨w,rfl⟩⟩

def forgetIndexed (z : OriginalInventory K)
    (w : Σ ab : RawApplication P × RawApplication P, Fiber z ab) : Active z := w.2.val

theorem every_original_admitted_record_is_recovered (z : OriginalInventory K) (w : Active z) :
    forgetIndexed z (indexOriginal z w) = w := rfl

theorem every_indexed_comparison_is_the_original_record (z : OriginalInventory K)
    (w : Σ ab : RawApplication P × RawApplication P, Fiber z ab) :
    indexOriginal z (forgetIndexed z w) = w := by
  rcases w with ⟨ab,t,ht⟩
  cases ht
  rfl

theorem indexing_retains_arbitrary_whole_record_observers (z : OriginalInventory K)
    (w : Active z) {B : Type} (read : z.Record → B) :
    read (forgetIndexed z (indexOriginal z w)).1 = read w.1 := rfl

/-- Raw decoders are quotient lifts of the ORIGINAL charge extraction. -/
def decodeLeft (z : OriginalInventory K) (w : Active z) :
    Quotient (d.reduction.chargeEq (z.queryLeft w.1 w.2)) → Quotient (z.answerEq w.1 w.2) :=
  Quotient.lift (fun v => Quotient.mk _ (z.extractLeft w.1 w.2 v))
    (fun u v h => Quotient.sound (z.leftRespects w.1 w.2 u v h))

def decodeRight (z : OriginalInventory K) (w : Active z) :
    Quotient (d.reduction.chargeEq (z.queryRight w.1 w.2)) → Quotient (z.answerEq w.1 w.2) :=
  Quotient.lift (fun v => Quotient.mk _ (z.extractRight w.1 w.2 v))
    (fun u v h => Quotient.sound (z.rightRespects w.1 w.2 u v h))

def rawLeft (z : OriginalInventory K) (w : Active z) :=
  decodeLeft z w (chargeReadClass d.reduction (z.queryLeft w.1 w.2) x.1.charge)

def rawRight (z : OriginalInventory K) (w : Active z) :=
  decodeRight z w (chargeReadClass d.reduction (z.queryRight w.1 w.2) x.1.charge)

/-- The SAME original ratio signature, with the full lattice inventory inserted
in its Remaining role BEFORE V. Every preexisting ratio field is literal. -/
def extendedSignature {ratio : OriginalProgramme d} (R : OriginalRedChSignature d ratio)
    (P : RawProgramme d) (L : SchemaFamily P) : OriginalRedChSignature d ratio where
  Probe := R.Probe
  Answer := R.Answer
  answerEq := R.answerEq
  Remaining := fun r x hx => R.Remaining r x hx × OriginalInventory (L r x hx)

variable {L : SchemaFamily P}

def forgetRedCh {ratio : OriginalProgramme d} {R : OriginalRedChSignature d ratio}
    (z : OriginalRedCh (extendedSignature R P L) r x hx) : OriginalRedCh R r x hx where
  remaining := z.remaining.1
  actualQuery := z.actualQuery
  variedQuery := z.variedQuery
  actualExtract := z.actualExtract
  variedExtract := z.variedExtract
  actualRespects := z.actualRespects
  variedRespects := z.variedRespects

def installRedCh {ratio : OriginalProgramme d} {R : OriginalRedChSignature d ratio}
    (z : OriginalRedCh R r x hx) (lattice : OriginalInventory (L r x hx)) :
    OriginalRedCh (extendedSignature R P L) r x hx where
  remaining := (z.remaining,lattice)
  actualQuery := z.actualQuery
  variedQuery := z.variedQuery
  actualExtract := z.actualExtract
  variedExtract := z.variedExtract
  actualRespects := z.actualRespects
  variedRespects := z.variedRespects

theorem entire_original_RedCh_is_retained {ratio : OriginalProgramme d}
    {R : OriginalRedChSignature d ratio} (z : OriginalRedCh R r x hx)
    (lattice : OriginalInventory (L r x hx)) :
    forgetRedCh (installRedCh z lattice) = z := by cases z; rfl

section FullV
variable {ratio : OriginalProgramme d} {R : OriginalRedChSignature d ratio}
  {Z : Type} {o : OtherResidualCarriers d Z}

def installFullV (V0 : OriginalFullV d Z (sourceCarriers R o))
    (lattice : OriginalInventory (L d.refinement (candidate d).val (candidate d).property)) :
    OriginalFullV d Z (sourceCarriers (extendedSignature R P L) o) where
  sourceZ := V0.sourceZ
  unbr := V0.unbr
  redRep := V0.redRep
  redCh := installRedCh V0.redCh lattice
  resAnom := V0.resAnom

def forgetFullV (V : OriginalFullV d Z (sourceCarriers (extendedSignature R P L) o)) :
    OriginalFullV d Z (sourceCarriers R o) where
  sourceZ := V.sourceZ
  unbr := V.unbr
  redRep := V.redRep
  redCh := forgetRedCh V.redCh
  resAnom := V.resAnom

theorem full_original_payload_is_retained (V0 : OriginalFullV d Z (sourceCarriers R o))
    (lattice : OriginalInventory (L d.refinement (candidate d).val (candidate d).property)) :
    forgetFullV (installFullV V0 lattice) = V0 := by cases V0; rfl

def inventory (V : OriginalFullV d Z (sourceCarriers (extendedSignature R P L) o)) := V.redCh.remaining.2

def normalizedLeft (V : OriginalFullV d Z (sourceCarriers (extendedSignature R P L) o))
    (w : Active (inventory V)) := decodeLeft (inventory V) w
      (normalChargeReply d ((inventory V).queryLeft w.1 w.2) (nfProjection V))

def normalizedRight (V : OriginalFullV d Z (sourceCarriers (extendedSignature R P L) o))
    (w : Active (inventory V)) := decodeRight (inventory V) w
      (normalChargeReply d ((inventory V).queryRight w.1 w.2) (nfProjection V))

theorem normalized_left_is_original_raw_reply
    (V : OriginalFullV d Z (sourceCarriers (extendedSignature R P L) o)) (w : Active (inventory V)) :
    normalizedLeft V w = rawLeft (inventory V) w :=
  congrArg (decodeLeft (inventory V) w)
    (d.refinement.chargeReadback (candidate d).val (candidate d).property ((inventory V).queryLeft w.1 w.2))

theorem normalized_right_is_original_raw_reply
    (V : OriginalFullV d Z (sourceCarriers (extendedSignature R P L) o)) (w : Active (inventory V)) :
    normalizedRight V w = rawRight (inventory V) w :=
  congrArg (decodeRight (inventory V) w)
    (d.refinement.chargeReadback (candidate d).val (candidate d).property ((inventory V).queryRight w.1 w.2))

theorem original_paired_distinction_is_equivalent_after_normalization
    (V : OriginalFullV d Z (sourceCarriers (extendedSignature R P L) o)) (w : Active (inventory V)) :
    normalizedLeft V w ≠ normalizedRight V w ↔ rawLeft (inventory V) w ≠ rawRight (inventory V) w := by
  rw [normalized_left_is_original_raw_reply,normalized_right_is_original_raw_reply]

theorem complete_original_profile_collapse_is_equivalent_after_normalization
    (V : OriginalFullV d Z (sourceCarriers (extendedSignature R P L) o)) :
    (∀ w : Active (inventory V), normalizedLeft V w = normalizedRight V w) ↔
      (∀ w : Active (inventory V), rawLeft (inventory V) w = rawRight (inventory V) w) := by
  simp only [normalized_left_is_original_raw_reply,normalized_right_is_original_raw_reply]

variable {V : OriginalFullV d Z (sourceCarriers (extendedSignature R P L) o)}
  {a : OriginalModuleInputs (source d)} {c : OriginalCoreInputs (modules V a)}
  (n : NativeProgramme (V := V) (a := a) (c := c) P) (laws : RawClosure P)
  {g : OriginalQualifications (modules V a)}
  {rest : OriginalChargeRest (modules V a).chargeSite}
  {s : SourceRatioProgramme (core V a c)}
  (q : OriginalSourceQualification g (latticeRest (nativeSource n laws) rest) s)

/-- The ACTUAL entire RedCh slot of this source-defined qualified point.
No old opaque point, ratio relabelling or postqualification replacement. -/
def qualifiedInventory := inventory (receivePoint q).parent.val.V

structure ActualPair where
  leftOrigin : P.Witness
  rightOrigin : P.Witness
  left : SourceRequest (nativeView n leftOrigin)
  right : SourceRequest (nativeView n rightOrigin)
  test : Fiber (qualifiedInventory n laws q) (forgetRequest n left,forgetRequest n right)

def receiveOriginalPair (w : Active (qualifiedInventory n laws q)) : ActualPair n laws q where
  leftOrigin := ((qualifiedInventory n laws q).left w.1 w.2).origin
  rightOrigin := ((qualifiedInventory n laws q).right w.1 w.2).origin
  left := receiveRequest n ((qualifiedInventory n laws q).left w.1 w.2)
  right := receiveRequest n ((qualifiedInventory n laws q).right w.1 w.2)
  test := ⟨w,by
    rw [raw_application_receiving_retains_entire_domain,raw_application_receiving_retains_entire_domain]
    rfl⟩

theorem every_original_active_comparison_is_consumed
    (w : Active (qualifiedInventory n laws q)) : (receiveOriginalPair n laws q w).test.val = w := rfl

theorem actual_native_pair_has_exact_original_applications (t : ActualPair n laws q) :
    applicationPair (qualifiedInventory n laws q) t.test.val =
      (forgetRequest n t.left,forgetRequest n t.right) := t.test.property

/-- Retain the actual ORIGINAL Type-valued comparison witness under the exact
application-pair reindexing. No comparison or outcome selector is introduced. -/
def actualPairOriginalComparison (t : ActualPair n laws q) :
    (L d.refinement (candidate d).val (candidate d).property).OriginalComparison
      (forgetRequest n t.left) (forgetRequest n t.right) :=
  Eq.mp (congrArg (fun ab : RawApplication P × RawApplication P =>
    (L d.refinement (candidate d).val (candidate d).property).OriginalComparison ab.1 ab.2)
      t.test.property)
    ((qualifiedInventory n laws q).comparison t.test.val.1 t.test.val.2)

theorem actual_pair_normalized_left_is_same_source_reply (t : ActualPair n laws q) :
    normalizedLeft (receivePoint q).parent.val.V t.test.val =
      rawLeft (qualifiedInventory n laws q) t.test.val :=
  normalized_left_is_original_raw_reply (receivePoint q).parent.val.V t.test.val

theorem actual_pair_normalized_right_is_same_source_reply (t : ActualPair n laws q) :
    normalizedRight (receivePoint q).parent.val.V t.test.val =
      rawRight (qualifiedInventory n laws q) t.test.val :=
  normalized_right_is_original_raw_reply (receivePoint q).parent.val.V t.test.val

theorem same_point_retains_full_original_RedCh :
    forgetFullV (receivePoint q).parent.val.V = forgetFullV V := rfl

def pairedReadout (t : ActualPair n laws q) (nl : NativeLift t.left) (nr : NativeLift t.right) :=
  (t,(receivePoint q).parent.val.V,nativeOutput t.left nl,nativeOutput t.right nr,
    normalizedLeft (receivePoint q).parent.val.V t.test.val,
    normalizedRight (receivePoint q).parent.val.V t.test.val)

theorem paired_readout_retains_entire_original_test (t : ActualPair n laws q)
    (nl : NativeLift t.left) (nr : NativeLift t.right) :
    (pairedReadout n laws q t nl nr).1.test.val = t.test.val := rfl

end FullV
end AASC.SMLatticeResidual
