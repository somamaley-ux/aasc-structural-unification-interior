import SSMOriginalReframedEdge154Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalReverseIssuer155
open AASC.SMA5 AASC.SMOriginalContinuationSite
open AASC.SMOriginalQualifiedNativeSourceIndependent731b
open AASC.SMOriginalAddressJoint114 (Joint originalSource originalYD generatedJoint)
open AASC.SMOriginalUnitReceiving113
open AASC.SMOriginalAddressedUse114 (originalPacket retargetNative projectOriginalNative)
open AASC.SMOriginalNativeGaugeJoin153 (restrictedPointed restricted_output_join)
open AASC.SMOriginalReframedEdge154 (comparisonLegs formedProbe licensedSquare)

variable {c : TargetContext} (b : AASC.SMOriginalOwnerFactory113.Body c) (N : NativeData (originalSource b))
  (oldA4 : NativeLocalA4 (originalSource b) N) {Interior : Type} {D : Interior}
  (receiving : (coreData (originalSource b) N).ReceivingData
    (BoundaryDomain (originalSource b) N oldA4) Interior D)

section Operand
variable (P : Primitives (originalSource b) N)

abbrev NativeKey (U V : c.Domain) := (x : Presentation (originalSource b) U) ×
  (y : Presentation (originalSource b) V) × Arrow (originalSource b) N x y

/-- All call fields refer to the original PSM1 operand at its distinguished whole. -/
abbrev OperandInverseCall (U V : c.Domain) :=
  let L := ownLie (originalSource b) N P oldA4 receiving
  (a : L.Representative L.value U) × (z : L.Representative L.value V) ×
    (g : L.Arrow a z) × L.InverseDomain g

def operandKeys {U V : c.Domain} (call : OperandInverseCall b N oldA4 receiving P U V) :
    NativeKey b N U V × NativeKey b N V U :=
  let L := ownLie (originalSource b) N P oldA4 receiving
  (⟨⟨b.value,call.1⟩,⟨b.value,call.2.1⟩,call.2.2.1⟩,
   ⟨⟨b.value,call.2.1⟩,⟨b.value,call.1⟩,L.inverse call.2.2.1 call.2.2.2⟩)

/-- Construct the pointed call from its native receipt. The equalities put
    both attained presentations over the operand's actual distinguished whole. -/
def liftInverseCall {U V : c.Domain} {x : Presentation (originalSource b) U}
    {y : Presentation (originalSource b) V} (g : Arrow (originalSource b) N x y)
    (hx : x.1 = b.value) (hy : y.1 = b.value) (receipt : P.InverseDomain g.raw) :
    OperandInverseCall b N oldA4 receiving P U V := by
  rcases x with ⟨wx,a⟩
  rcases y with ⟨wy,z⟩
  change wx = b.value at hx
  change wy = b.value at hy
  subst wx
  subst wy
  exact ⟨a,z,g,receipt⟩

theorem lifted_inverse_keys {U V : c.Domain} {x : Presentation (originalSource b) U}
    {y : Presentation (originalSource b) V} (g : Arrow (originalSource b) N x y)
    (hx : x.1 = b.value) (hy : y.1 = b.value) (receipt : P.InverseDomain g.raw) :
    operandKeys b N oldA4 receiving P (liftInverseCall b N oldA4 receiving P g hx hy receipt) =
      (⟨x,y,g⟩,⟨y,x,inverse (originalSource b) N P g receipt⟩) := by
  rcases x with ⟨wx,a⟩
  rcases y with ⟨wy,z⟩
  change wx = b.value at hx
  change wy = b.value at hy
  subst wx
  subst wy
  rfl
end Operand

section Comparison
variable {b N oldA4 receiving} {U V : c.Domain}
  {x : Presentation (originalSource b) U} {y : Presentation (originalSource b) V}
  (j : Joint b N oldA4 receiving x y)

abbrev SupportedRole := {r : c.comparison U V //
  receiving.comparisonSupport U V j.declared.interface j.declared.continuation j.declared.transition r ∧
  (receiving.comparisonEq U V).r r j.referenceComparison}

/-- Replace only the declared comparison, using both original receiving
    premises. The native arrow and the reference support remain the seed's. -/
def withRole (r : SupportedRole j) : Joint b N oldA4 receiving x y where
  native := j.native
  declared := ⟨j.declared.interface,j.declared.continuation,j.declared.transition,r.val,r.property.1⟩
  declaredNativeSupport := j.declaredNativeSupport
  referenceComparison := j.referenceComparison
  referenceSupport := j.referenceSupport
  comparisonRelated := r.property.2
  interfaceRelated := j.interfaceRelated
  continuationMatches := j.continuationMatches
  represents := j.represents

abbrev JointFibre := {row : Joint b N oldA4 receiving x y //
  row.native = j.native ∧ row.declared.interface = j.declared.interface ∧
  row.declared.continuation = j.declared.continuation ∧ row.declared.transition = j.declared.transition ∧
  row.referenceComparison = j.referenceComparison}

/-- At the complete native arrow and fixed declaring address, transition
    and reference, these two upstream receiving predicates specify the
    entire fibre of original joints, including their proof fields. -/
def jointFibreEquiv : JointFibre j ≃ SupportedRole j where
  toFun row := ⟨row.val.declared.comparison,by
    rcases row.property with ⟨_,hi,hk,ht,href⟩
    exact ⟨by simpa only [← hi,← hk,← ht] using row.val.declared.supported,
      by simpa only [← href] using row.val.comparisonRelated⟩⟩
  invFun r := ⟨withRole j r,rfl,rfl,rfl,rfl,rfl⟩
  left_inv := by
    rintro ⟨row,hn,hi,hk,ht,href⟩
    apply Subtype.ext
    rcases row with ⟨native,declared,licensed,reference,supported,related,interfaces,continuations,represents⟩
    rcases declared with ⟨iface,k,tr,role,roleSupport⟩
    change native = j.native at hn
    change iface = j.declared.interface at hi
    change k = j.declared.continuation at hk
    change tr = j.declared.transition at ht
    change reference = j.referenceComparison at href
    subst native
    subst iface
    subst k
    subst tr
    subst reference
    rfl
  right_inv _ := Subtype.ext rfl

theorem attained_fibre_class :
    {v : Quotient (receiving.comparisonEq U V) | ∃ row : JointFibre j,
      Quotient.mk (receiving.comparisonEq U V) row.val.declared.comparison = v} =
    {Quotient.mk (receiving.comparisonEq U V) j.referenceComparison} := by
  apply Set.ext
  intro v
  constructor
  · rintro ⟨row,rfl⟩
    exact Quotient.sound ((jointFibreEquiv j row).property.2)
  · intro hit
    change v = Quotient.mk (receiving.comparisonEq U V) j.referenceComparison at hit
    refine ⟨⟨j,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
    exact (Quotient.sound j.comparisonRelated).trans hit.symm
end Comparison

section Formation
open AASC.SMPreparedSource AASC.SMA4Origin
open AASC.SMOriginalCodecComparison059 (FrameComparison)
open AASC.SMOriginal687NativeOccurrence065 (SourceOwner)
open AASC.SMOriginalMemberFramePath067 (RestrictionLicence)
variable {prep : OriginalPreparation (originalYD b N oldA4 receiving)}
  {ops : AASC.SMCharacterOperation.OriginalOperations prep.particles}
  (formation : SourceOwner prep ops) (comparison : FrameComparison formation.base)
  (licence : RestrictionLicence (comparisonLegs formation comparison).1)

theorem start_operand_inverse_iff (P : Primitives (originalSource b) N) :
    let p := formedProbe formation comparison
    let i := p.test.start licence.output
    let sq := licensedSquare b N oldA4 receiving formation comparison licence
    (∃ call : OperandInverseCall b N oldA4 receiving P (p.test.region i) (p.test.region i),
      (operandKeys b N oldA4 receiving P call).1 = ⟨p.left.presentation i,p.right.presentation i,sq.startChange⟩) ↔
    (p.left.presentation i).1 = b.value ∧ (p.right.presentation i).1 = b.value ∧
      Nonempty (P.InverseDomain sq.startChange.raw) := by
  let p := formedProbe formation comparison
  let i := p.test.start licence.output
  let sq := licensedSquare b N oldA4 receiving formation comparison licence
  let eligible := fun row : NativeKey b N (p.test.region i) (p.test.region i) =>
    row.1.1 = b.value ∧ row.2.1.1 = b.value ∧ Nonempty (P.InverseDomain row.2.2.raw)
  constructor
  · rintro ⟨call,equal⟩
    have used : eligible (operandKeys b N oldA4 receiving P call).1 := ⟨rfl,rfl,⟨call.2.2.2⟩⟩
    exact (congrArg eligible equal).mp used
  · rintro ⟨hx,hy,⟨receipt⟩⟩
    exact ⟨liftInverseCall b N oldA4 receiving P sq.startChange hx hy receipt,
      congrArg Prod.fst (lifted_inverse_keys b N oldA4 receiving P sq.startChange hx hy receipt)⟩

/-- At the actual shared test edge the right formation supplies its own
    supported comparison and its relation to the common reference. These
    instantiate the original joint constructor on the unchanged left arrow. -/
def rightRoleAtLeft (e : Fin comparison.original.test.edgeCount) :=
  let legs := comparisonLegs formation comparison
  let l := generatedJoint b N oldA4 receiving legs.1 e
  let r := generatedJoint b N oldA4 receiving legs.2 e
  withRole l ⟨r.declared.comparison,r.declared.supported,r.comparisonRelated⟩

variable (owner : b.Representative b.value receiving.target)
  (q : OriginalArrowQuotient b N oldA4 receiving owner)

def addressedRightRole (e : Fin comparison.original.test.edgeCount) :=
  originalPacket b N oldA4 receiving owner q (rightRoleAtLeft b N oldA4 receiving formation comparison e)

/-- The old ResD receipt operates on exactly the native addresses retained
    by the two resulting joints. It is the left call's original receipt. -/
def originalResDAtBothRoles :
    let first := rightRoleAtLeft b N oldA4 receiving formation comparison licence.input
    let last := rightRoleAtLeft b N oldA4 receiving formation comparison licence.output
    let u := (comparisonLegs formation comparison).1
    formation.operations.ResD first.native.raw.interface first.native.raw.continuation
      (u.assembly.presentation (u.test.start licence.input)) (u.assembly.presentation (u.test.finish licence.input))
      last.native.raw.interface last.native.raw.continuation
      (u.assembly.presentation (u.test.start licence.output)) (u.assembly.presentation (u.test.finish licence.output)) :=
  licence.native

theorem addressed_output_readback :
    let e := licence.output
    let legs := comparisonLegs formation comparison
    let l := generatedJoint b N oldA4 receiving legs.1 e
    let r := generatedJoint b N oldA4 receiving legs.2 e
    let packet := addressedRightRole b N oldA4 receiving formation comparison owner q e
    let n := packet.receipt.native b N oldA4 receiving owner q
    let full := n.sourceArrow (priorSource b N oldA4 receiving owner) (priorNative b N oldA4 receiving owner)
      (priorA4 b N oldA4 receiving owner)
    let restricted := restrictedPointed b N oldA4 receiving owner legs.1 licence
    packet.continuation = (retargetNative b N oldA4 receiving owner l).raw.continuation ∧
      packet.transition = .original l.declared.transition ∧ packet.comparison = .original r.declared.comparison ∧
      projectOriginalNative b N oldA4 receiving owner n = some l.native ∧
      n.admitted.omega = (legs.1.arrow e).omega.receipt.admission.omega ∧
      n.admitted.source.extraction = (legs.1.arrow e).omega.receipt.admission.source.extraction ∧
      n.admitted.target.extraction = (legs.1.arrow e).omega.receipt.admission.target.extraction ∧
      full = restricted ∧ arrowClass b N oldA4 receiving owner q full =
        arrowClass b N oldA4 receiving owner q restricted ∧
      Quotient.mk (receiving.comparisonEq _ _) r.declared.comparison =
        Quotient.mk (receiving.comparisonEq _ _) l.referenceComparison ∧
      originalResDAtBothRoles b N oldA4 receiving formation comparison licence = licence.native := by
  let legs := comparisonLegs formation comparison
  let l := generatedJoint b N oldA4 receiving legs.1 licence.output
  let r := generatedJoint b N oldA4 receiving legs.2 licence.output
  have equal := (restricted_output_join b N oldA4 receiving owner legs.1 licence q).1.symm
  exact ⟨rfl,rfl,rfl,AASC.SMOriginalAddressedUse114.retarget_native_retraction b N oldA4 receiving owner l,
    rfl,rfl,rfl,equal,congrArg (arrowClass b N oldA4 receiving owner q) equal,
    Quotient.sound r.comparisonRelated,rfl⟩
section DirectNabla
open AASC.SMA4Origin (TransportCall)
open AASC.SMOriginalNeutralRequest (NablaNative)

/-- The declared native interface and both support receipts are taken from the
    original joint before it is projected to a receiving comparison class. -/
def jointNabla {U V : c.Domain} {x : Presentation (originalSource b) U}
    {z : Presentation (originalSource b) V} (j : Joint b N oldA4 receiving x z) :
    NablaNative (originalYD b N oldA4 receiving) :=
  ⟨U, { target := V
        interface := j.declared.interface
        continuation := j.declared.continuation
        interfaceSupported := j.declaredNativeSupport
        transition := j.declared.transition
        comparison := j.declared.comparison
        comparisonSupported := j.declared.supported }⟩

/-- Form the original transport operand independently, directly from the
    right assembly's own comparison and the test at the selected edge. -/
def rightTestNabla (e : Fin comparison.original.test.edgeCount) :
    NablaNative (originalYD b N oldA4 receiving) :=
  let p := formedProbe formation comparison
  ⟨p.test.region (p.test.start e),
    { target := p.test.region (p.test.finish e)
      interface := p.test.interface e
      continuation := p.test.continuation e
      interfaceSupported := p.test.supported e
      transition := p.test.transition e
      comparison := p.right.comparison e
      comparisonSupported := p.right.comparisonSupported e }⟩

/-- At both ends of this exact restriction the complete 710 transport operand
    agrees with its independent formation from the right test. The native
    arrow remains the left leg's at each edge. -/
theorem restricted_nabla_pair :
    let legs := comparisonLegs formation comparison
    let cross := rightRoleAtLeft b N oldA4 receiving formation comparison
    let left := generatedJoint b N oldA4 receiving legs.1
    (cross licence.input).native = (left licence.input).native ∧
      (cross licence.output).native = (left licence.output).native ∧
      jointNabla b N oldA4 receiving (cross licence.input) =
        rightTestNabla b N oldA4 receiving formation comparison licence.input ∧
      jointNabla b N oldA4 receiving (cross licence.output) =
        rightTestNabla b N oldA4 receiving formation comparison licence.output :=
  ⟨rfl, rfl, rfl, rfl⟩
end DirectNabla
end Formation
end AASC.SMOriginalReverseIssuer155

#check AASC.SMOriginalReverseIssuer155.liftInverseCall
#print axioms AASC.SMOriginalReverseIssuer155.liftInverseCall
#check AASC.SMOriginalReverseIssuer155.lifted_inverse_keys
#print axioms AASC.SMOriginalReverseIssuer155.lifted_inverse_keys
#check AASC.SMOriginalReverseIssuer155.withRole
#print axioms AASC.SMOriginalReverseIssuer155.withRole
#check AASC.SMOriginalReverseIssuer155.jointFibreEquiv
#print axioms AASC.SMOriginalReverseIssuer155.jointFibreEquiv
#check AASC.SMOriginalReverseIssuer155.attained_fibre_class
#print axioms AASC.SMOriginalReverseIssuer155.attained_fibre_class
#check AASC.SMOriginalReverseIssuer155.start_operand_inverse_iff
#print axioms AASC.SMOriginalReverseIssuer155.start_operand_inverse_iff
#check AASC.SMOriginalReverseIssuer155.rightRoleAtLeft
#print axioms AASC.SMOriginalReverseIssuer155.rightRoleAtLeft
#check AASC.SMOriginalReverseIssuer155.addressedRightRole
#print axioms AASC.SMOriginalReverseIssuer155.addressedRightRole
#check AASC.SMOriginalReverseIssuer155.originalResDAtBothRoles
#print axioms AASC.SMOriginalReverseIssuer155.originalResDAtBothRoles
#check AASC.SMOriginalReverseIssuer155.addressed_output_readback
#print axioms AASC.SMOriginalReverseIssuer155.addressed_output_readback
#check AASC.SMOriginalReverseIssuer155.jointNabla
#print axioms AASC.SMOriginalReverseIssuer155.jointNabla
#check AASC.SMOriginalReverseIssuer155.rightTestNabla
#print axioms AASC.SMOriginalReverseIssuer155.rightTestNabla
#check AASC.SMOriginalReverseIssuer155.restricted_nabla_pair
#print axioms AASC.SMOriginalReverseIssuer155.restricted_nabla_pair
