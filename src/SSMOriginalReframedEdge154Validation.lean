import SSMOriginalNativeGaugeJoin153Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalReframedEdge154
open AASC.SMA5 AASC.SMOriginalContinuationSite
open AASC.SMOriginalQualifiedNativeSourceIndependent731b
open AASC.SMOriginalPartialNativeQueriesIndependent731b (reading_ext qualified_preservation_iff singletonReading)

section Composition
variable {c : TargetContext} (M : Source c) (N : NativeData M) (P : Primitives M N)
  {U V W : c.Domain} {x : Presentation M U} {m : Presentation M V} {z : Presentation M W}
  (g : Arrow M N x m) (h : Arrow M N m z) (call : P.CompD g h)

/-- Test the primitive's two induced selectors on the original getter at the
    actual middle presentation, and check the primitive obstruction. -/
def compositionGuard : Prop :=
  let o := P.compose g h call
  let left : Expr M (M.localType V) o.label := .comp g.raw.interface.target o.left
  let right : Expr M (M.localType V) o.label := .comp h.raw.interface.source o.right
  let initial := (M.display.getters V).read m
  (left.eval M.display.types M.display.native).read initial =
      (right.eval M.display.types M.display.native).read initial ∧
    P.boundaryObstruction g h call = P.zero

theorem compAdm_iff_guard :
    CompAdm M N P g h call ↔ compositionGuard M N P g h call := by
  let o := P.compose g h call
  let left := QueryOccurrence.append M g.admitted.target (f := o.left) (b := o.leftMiddle) o.left_target
  let right := QueryOccurrence.append M h.admitted.source (f := o.right) (b := o.rightMiddle) o.right_source
  have l := QueryOccurrence.singleton M left
  have r := QueryOccurrence.singleton M right
  constructor
  · intro adm
    have d := (qualified_preservation_iff o.leftMiddle o.rightMiddle).mpr adm.middle
    have same : singletonReading o.leftMiddle = singletonReading o.rightMiddle :=
      reading_ext _ _ _ d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2
    exact ⟨l.trans (same.trans r.symm),adm.obstructionZero⟩
  · rintro ⟨reads,zero⟩
    have same : singletonReading o.leftMiddle = singletonReading o.rightMiddle :=
      l.symm.trans (reads.trans r)
    refine admitComposition M N P g h call ?_ zero
    apply (qualified_preservation_iff o.leftMiddle o.rightMiddle).mp
    rw [same]
    exact preserves_refl _ _

/-- Identical induced selector syntax is a sufficient source-side test at a
    shared point. The actual CompD receipt and zero obstruction are still used. -/
theorem admit_same_selector
    (syntaxMatch : let o := P.compose g h call
      (.comp g.raw.interface.target o.left : Expr M (M.localType V) o.label) =
      (.comp h.raw.interface.source o.right : Expr M (M.localType V) o.label))
    (zero : P.boundaryObstruction g h call = P.zero) : CompAdm M N P g h call := by
  apply (compAdm_iff_guard M N P g h call).mpr
  exact ⟨congrArg (fun e : Expr M (M.localType V) (P.compose g h call).label =>
    (e.eval M.display.types M.display.native).read ((M.display.getters V).read m)) syntaxMatch,zero⟩

def composeAt (checked : compositionGuard M N P g h call) : Arrow M N x z :=
  compose M N P g h call ((compAdm_iff_guard M N P g h call).mpr checked)
end Composition

structure EdgeSquare {c : TargetContext} (M : Source c) (N : NativeData M) {U V : c.Domain}
    (a a' : Presentation M U) (z z' : Presentation M V) where
  startChange : Arrow M N a a'
  leftEdge : Arrow M N a z
  finishChange : Arrow M N z z'
  rightEdge : Arrow M N a' z'

section TwoCalls
variable {c : TargetContext} {M : Source c} {N : NativeData M} (P : Primitives M N)
  {U V : c.Domain} {a a' : Presentation M U} {z z' : Presentation M V}
  (s : EdgeSquare M N a a' z z')

/-- Each later primitive call uses the preceding computed native output.
    The checks are literal selector evaluations and obstruction values. -/
structure ReframeCalls where
  reverse : P.InverseDomain s.startChange.raw
  first : P.CompD (inverse M N P s.startChange reverse) s.leftEdge
  firstOK : compositionGuard M N P (inverse M N P s.startChange reverse) s.leftEdge first
  last : P.CompD (composeAt M N P (inverse M N P s.startChange reverse) s.leftEdge first firstOK)
    s.finishChange
  lastOK : compositionGuard M N P
    (composeAt M N P (inverse M N P s.startChange reverse) s.leftEdge first firstOK) s.finishChange last

def reframe (calls : ReframeCalls P s) : Arrow M N a' z' :=
  let reversed := inverse M N P s.startChange calls.reverse
  let first := composeAt M N P reversed s.leftEdge calls.first calls.firstOK
  composeAt M N P first s.finishChange calls.last calls.lastOK
end TwoCalls

section Original
open AASC.SMPreparedSource AASC.SMA4Origin
open AASC.SMOriginalCodecComparison059 (FrameComparison)
open AASC.SMOriginal687NativeOccurrence065 (SourceOwner)
open AASC.SMOriginalSourceAssemblyNative066 (GeneratedUse)
open AASC.SMOriginalMemberFramePath067 (RestrictionLicence)
open AASC.SMOriginalAddressJoint114 (originalSource originalYD generatedJoint)
open AASC.SMOriginalAssemblyEndpoint112 (recoverNative)
open AASC.SMOriginalGeneratedRestriction116 (restrictedNative)
open AASC.SMOriginalNativeGaugeJoin153 (liftOriginal liftOriginal_injective)
open AASC.SMOriginalUnitReceiving113 (OriginalArrowQuotient arrowClass)

variable {c : TargetContext} (b : AASC.SMOriginalOwnerFactory113.Body c) (N : NativeData (originalSource b))
  (oldA4 : NativeLocalA4 (originalSource b) N) {Interior : Type} {D : Interior}
  (receiving : (coreData (originalSource b) N).ReceivingData
    (BoundaryDomain (originalSource b) N oldA4) Interior D)

section Formation
variable {I : Type} {v : I} {y : OriginalYD I v} {d : OriginalPreparation y}
  {ops : AASC.SMCharacterOperation.OriginalOperations d.particles}
  (formation : SourceOwner d ops) (comparison : FrameComparison formation.base)

/-- The two generated uses are computed from the comparison's own native
    output indices, inputs, shared test and separate original support proofs. -/
def comparisonLegs : GeneratedUse formation × GeneratedUse formation :=
  (⟨⟨comparison.leftIndex,comparison.leftInput⟩,comparison.original.test,comparison.original.leftSupport⟩,
   ⟨⟨comparison.rightIndex,comparison.rightInput⟩,comparison.original.test,comparison.original.rightSupport⟩)

def formedProbe : OriginalProbe y where
  test := comparison.original.test
  left := (comparisonLegs formation comparison).1.assembly
  right := (comparisonLegs formation comparison).2.assembly
  gauge := comparison.original.gauge
  sameDomain := comparison.original.sameDomain
end Formation

variable {preparation : OriginalPreparation (originalYD b N oldA4 receiving)}
  {ops : AASC.SMCharacterOperation.OriginalOperations preparation.particles}
  (formation : SourceOwner preparation ops) (comparison : FrameComparison formation.base)
  (licence : RestrictionLicence (comparisonLegs formation comparison).1)

/-- The left edge is the output of its own regional restriction. The right
    edge is independently generated at the same original 583 test edge. -/
def licensedSquare :
    let p := formedProbe formation comparison
    let i := p.test.start licence.output
    let j := p.test.finish licence.output
    EdgeSquare (originalSource b) N (p.left.presentation i) (p.right.presentation i)
      (p.left.presentation j) (p.right.presentation j) :=
  let p := formedProbe formation comparison
  let e := licence.output
  { startChange := recoverNative (originalSource b) N oldA4 receiving (p.gauge.localChange (p.test.start e))
    leftEdge := restrictedNative (originalSource b) N oldA4 receiving (comparisonLegs formation comparison).1 licence
    finishChange := recoverNative (originalSource b) N oldA4 receiving (p.gauge.localChange (p.test.finish e))
    rightEdge := (generatedJoint b N oldA4 receiving (comparisonLegs formation comparison).2 e).native }

/-- A local input retains the full seven-function reading and all seven
    original extraction receipts, before its query expression is applied. -/
def initialExtraction {U : c.Domain} {x : Presentation (originalSource b) U} {j : b.Label}
    {e : Expr (originalSource b) (b.localType U) j} (use : QueryOccurrence (originalSource b) x e) :
    (r : A1Reading ((b.values (b.localType U)).nativeValues)) × (b.functions U).getters.Occurrence x r :=
  ⟨use.initial,use.extraction⟩

/-- This compatibility requires only the left restriction licence. In
    particular both right-end initial extraction fibres agree with the
    independently formed right edge before an inverse or composite is issued. -/
theorem formed_edge_compatibility :
    let sq := licensedSquare b N oldA4 receiving formation comparison licence
    let p := formedProbe formation comparison
    let e := licence.output
    initialExtraction b sq.startChange.admitted.target = initialExtraction b sq.rightEdge.admitted.source ∧
      initialExtraction b sq.finishChange.admitted.target = initialExtraction b sq.rightEdge.admitted.target ∧
      sq.leftEdge.sourceArrow (originalSource b) N oldA4 = p.left.transition e ∧
      sq.rightEdge.sourceArrow (originalSource b) N oldA4 = p.right.transition e ∧
      (receiving.comparisonEq _ _).r (p.left.comparison e) (p.right.comparison e) ∧
      receiving.adjustmentSupport _ _ (p.test.interface e) (p.test.continuation e) (p.test.transition e)
        (p.left.comparison e) (p.right.comparison e) (p.gauge.adjustment e).witness := by
  let p := formedProbe formation comparison
  let e := licence.output
  let sq := licensedSquare b N oldA4 receiving formation comparison licence
  have extract {U : c.Domain} {x : Presentation (originalSource b) U}
      {j k : b.Label} {f : Expr (originalSource b) (b.localType U) j}
      {g : Expr (originalSource b) (b.localType U) k}
      (left : QueryOccurrence (originalSource b) x f) (right : QueryOccurrence (originalSource b) x g) :
      initialExtraction b left = initialExtraction b right :=
    (AASC.SMOriginalAssignedFibre151.functionExtraction_unique (b.functions U) x _).trans
      (AASC.SMOriginalAssignedFibre151.functionExtraction_unique (b.functions U) x _).symm
  refine ⟨extract sq.startChange.admitted.target sq.rightEdge.admitted.source,
    extract sq.finishChange.admitted.target sq.rightEdge.admitted.target,?_,?_,
    (p.gauge.adjustment e).preserves,p.gauge.adjustmentSupported e⟩
  · exact AASC.SMOriginalRestrictionJointDiagram116.output_native_source_arrow b N oldA4 receiving
      (comparisonLegs formation comparison).1 licence
  · exact AASC.SMOriginalAddressJoint114.generated_joint_is_original_output b N oldA4 receiving
      (comparisonLegs formation comparison).2 e

theorem right_restriction_at_same_edge
    (rightLicence : RestrictionLicence (comparisonLegs formation comparison).2)
    (edge : rightLicence.output = licence.output) :
    HEq (restrictedNative (originalSource b) N oldA4 receiving (comparisonLegs formation comparison).2 rightLicence)
      (licensedSquare b N oldA4 receiving formation comparison licence).rightEdge := by
  let right := (comparisonLegs formation comparison).2
  have equal := AASC.SMOriginalRestrictionJointDiagram116.same_restricted_native_output
    b N oldA4 receiving right rightLicence
  have transported : HEq (generatedJoint b N oldA4 receiving right rightLicence.output).native
      (generatedJoint b N oldA4 receiving right licence.output).native :=
    Eq.rec (motive := fun i _ => HEq (generatedJoint b N oldA4 receiving right rightLicence.output).native
      (generatedJoint b N oldA4 receiving right i).native) (by rfl) edge
  exact (heq_of_eq equal).trans transported

variable (P : Primitives (originalSource b) N)
  (calls : ReframeCalls P (licensedSquare b N oldA4 receiving formation comparison licence))

/-- The last original primitive supplies the new raw map and Ω. Its two
    endpoint extractions are exactly the original right edge's attained
    local input packets, even when the operated query codes differ. -/
theorem reframed_native_payload :
    let sq := licensedSquare b N oldA4 receiving formation comparison licence
    let g := reframe P sq calls
    let reversed := inverse (originalSource b) N P sq.startChange calls.reverse
    let first := composeAt (originalSource b) N P reversed sq.leftEdge calls.first calls.firstOK
    let final := P.compose first sq.finishChange calls.last
    g.raw.rawMap = final.rawMap ∧ g.admitted.omega = final.omega ∧
      g.admitted.source.result = final.source ∧ g.admitted.target.result = final.target ∧
      initialExtraction b g.admitted.source = initialExtraction b sq.rightEdge.admitted.source ∧
      initialExtraction b g.admitted.target = initialExtraction b sq.rightEdge.admitted.target := by
  have same := formed_edge_compatibility b N oldA4 receiving formation comparison licence
  exact ⟨rfl,rfl,rfl,rfl,same.1,same.2.1⟩

/-- A law asserted for every possible quotient structure on the 113 interface
    would already require literal equality of these complete native arrows.
    This tests that universal quantifier on the very same endpoint fibre. -/
theorem all_quotients_agree_iff_native_equal (owner : b.Representative b.value receiving.target) :
    let sq := licensedSquare b N oldA4 receiving formation comparison licence
    let g := reframe P sq calls
    (∀ q : OriginalArrowQuotient b N oldA4 receiving owner,
      arrowClass b N oldA4 receiving owner q
          (liftOriginal b N oldA4 receiving owner (g.sourceArrow (originalSource b) N oldA4)) =
        arrowClass b N oldA4 receiving owner q
          (liftOriginal b N oldA4 receiving owner (sq.rightEdge.sourceArrow (originalSource b) N oldA4))) ↔
      g = sq.rightEdge := by
  let sq := licensedSquare b N oldA4 receiving formation comparison licence
  let g := reframe P sq calls
  constructor
  · intro every
    let literal : OriginalArrowQuotient b N oldA4 receiving owner :=
      ⟨fun _ _ => ⟨Eq,⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩⟩
    have pointed := Quotient.exact (every literal)
    have old : g.sourceArrow (originalSource b) N oldA4 = sq.rightEdge.sourceArrow (originalSource b) N oldA4 :=
      liftOriginal_injective b N oldA4 receiving owner pointed
    exact congrArg (recoverNative (originalSource b) N oldA4 receiving) old
  · intro same q
    exact congrArg (fun v => arrowClass b N oldA4 receiving owner q (liftOriginal b N oldA4 receiving owner
      (Arrow.sourceArrow (originalSource b) N oldA4 v))) same

end Original
end AASC.SMOriginalReframedEdge154

#check AASC.SMOriginalReframedEdge154.compAdm_iff_guard
#print axioms AASC.SMOriginalReframedEdge154.compAdm_iff_guard
#check AASC.SMOriginalReframedEdge154.admit_same_selector
#print axioms AASC.SMOriginalReframedEdge154.admit_same_selector
#check AASC.SMOriginalReframedEdge154.comparisonLegs
#print axioms AASC.SMOriginalReframedEdge154.comparisonLegs
#check AASC.SMOriginalReframedEdge154.formedProbe
#print axioms AASC.SMOriginalReframedEdge154.formedProbe
#check AASC.SMOriginalReframedEdge154.licensedSquare
#print axioms AASC.SMOriginalReframedEdge154.licensedSquare
#check AASC.SMOriginalReframedEdge154.formed_edge_compatibility
#print axioms AASC.SMOriginalReframedEdge154.formed_edge_compatibility
#check AASC.SMOriginalReframedEdge154.right_restriction_at_same_edge
#print axioms AASC.SMOriginalReframedEdge154.right_restriction_at_same_edge
#check AASC.SMOriginalReframedEdge154.reframed_native_payload
#print axioms AASC.SMOriginalReframedEdge154.reframed_native_payload
#check AASC.SMOriginalReframedEdge154.all_quotients_agree_iff_native_equal
#print axioms AASC.SMOriginalReframedEdge154.all_quotients_agree_iff_native_equal
