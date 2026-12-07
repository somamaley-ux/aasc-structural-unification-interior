import SSMOriginalTransition141Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalGauge142

open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMA4Origin
open AASC.SMLatticeResidual AASC.SMOriginalContinuationSite
open AASC.SMOriginalNativeSourceBinding
open AASC.SMOriginalCodecComparison059 AASC.SMOriginal687NativeOccurrence065
open AASC.SMOriginalSourceAssemblyNative066 AASC.SMOriginalQualifiedPhaseInterpreter072
open AASC.SMOriginalTransition141 AASC.SMOriginalWitness140

variable {I : Type} {D : I} {y : OriginalYD I D}
  {d : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d.particles}

/-- Lift an actually formed thin arrow using exactly its old witness fibre.
    The interface, continuation, support and seven-class proof come from the arrow. -/
def liftOriginal {U V : y.roles.Domain} {p : y.a1.Presentation U} {q : y.a1.Presentation V}
    (thin : A1SourceArrow (canonicalSite y) U V p q)
    (omega : y.a1.BoundaryWitness thin.interface thin.continuation p q) :
    A1SourceArrow y.a1 U V p q :=
  ⟨thin.interface,thin.continuation,thin.supported,omega,thin.preserves⟩

theorem lift_readback {U V : y.roles.Domain} {p : y.a1.Presentation U} {q : y.a1.Presentation V}
    (thin : A1SourceArrow (canonicalSite y) U V p q)
    (omega : y.a1.BoundaryWitness thin.interface thin.continuation p q) :
    receiveOriginalArrow y.a1 (liftOriginal (y := y) thin omega) = thin ∧
      (liftOriginal (y := y) thin omega).omega = omega := by
  exact ⟨canonical_arrow_ext (y := y) _ _ rfl rfl,rfl⟩

/-- The fibre criterion applies also to the actual output of a native CompD.
    Forward inversion reads the old omega from the original lift itself. -/
theorem original_lift_iff {U V : y.roles.Domain} {p : y.a1.Presentation U} {q : y.a1.Presentation V}
    (thin : A1SourceArrow (canonicalSite y) U V p q) :
    (∃ g : A1SourceArrow y.a1 U V p q, receiveOriginalArrow y.a1 g = thin) ↔
      Nonempty (y.a1.BoundaryWitness thin.interface thin.continuation p q) := by
  constructor
  · rintro ⟨g,eqn⟩
    rw [← eqn]
    exact ⟨g.omega⟩
  · rintro ⟨omega⟩
    exact ⟨liftOriginal (y := y) thin omega,(lift_readback (y := y) thin omega).1⟩

/-- Reindex both ends of one issued arrow along equalities of the actual test
    vertices. This retains its entire old-site witness. -/
def closeEdge {t : OriginalFiniteTest y} (s : OriginalAssembly t)
    {i j n : Fin t.localCount}
    (g : A1SourceArrow y.a1 (t.region i) (t.region j) (s.presentation i) (s.presentation j))
    (startAt : i = n) (finishAt : j = n) :
    A1SourceArrow y.a1 (t.region n) (t.region n) (s.presentation n) (s.presentation n) := by
  subst i
  subst j
  exact g

theorem close_edge_omega {t : OriginalFiniteTest y} (s : OriginalAssembly t)
    {i j n : Fin t.localCount}
    (g : A1SourceArrow y.a1 (t.region i) (t.region j) (s.presentation i) (s.presentation j))
    (startAt : i = n) (finishAt : j = n) :
    HEq (closeEdge s g startAt finishAt).omega g.omega := by
  subst i
  subst j
  rfl

/-- Transport at the literal original presentation. -/
def atPresentation {U : y.roles.Domain} {p q : y.a1.Presentation U} (same : p = q)
    (g : A1SourceArrow y.a1 U U p p) : A1SourceArrow y.a1 U U q q := by
  cases same
  exact g

/-- Alternative source routes at a vertex of the actual generated test.
    One fixed 677 operand is shared across all nodes. Native identity and
    inverse/composition have their own operation domains. A loop edge
    carries an existing full arrow with no categorical identity claim. -/
inductive NodeSource {owner : AASC.SMOriginal687NativeOccurrence065.SourceOwner d o}
    (L : PSM1Operand y) (u : GeneratedUse owner) (n : Fin u.test.localCount) : Type where
  | loopEdge (e : Fin u.test.edgeCount) (startAt : u.test.start e = n)
      (finishAt : u.test.finish e = n)
  | identity (r : L.Representative L.value (u.test.region n))
      (present : L.presentation _ r = u.assembly.presentation n) (native : L.IdentityDomain r)
  | roundTrip (e : Fin u.test.edgeCount) (startAt : u.test.start e = n)
      (r : L.Representative L.value (u.test.region n))
      (s : L.Representative L.value (u.test.region (u.test.finish e)))
      (present : L.presentation _ r = u.assembly.presentation n) (g : L.Arrow r s)
      (issued : HEq (L.sourceArrow g) (u.arrow e)) (inv : L.InverseDomain g)
      (comp : L.ComposeDomain g (L.inverse g inv))
  | restricted (e : Fin u.test.edgeCount) (j : y.a1.Interface (u.test.region n) (u.test.region n))
      (k : y.roles.continuation (u.test.region n) (u.test.region n))
      (native : owner.operations.ResD (u.arrow e).interface (u.arrow e).continuation
        (u.assembly.presentation (u.test.start e)) (u.assembly.presentation (u.test.finish e))
        j k (u.assembly.presentation n) (u.assembly.presentation n))
      (omega : y.a1.BoundaryWitness j k (u.assembly.presentation n) (u.assembly.presentation n))

def nodeArrow {owner : AASC.SMOriginal687NativeOccurrence065.SourceOwner d o}
    {L : PSM1Operand y} {u : GeneratedUse owner} {n : Fin u.test.localCount} (node : NodeSource L u n) :
    A1SourceArrow y.a1 (u.test.region n) (u.test.region n)
      (u.assembly.presentation n) (u.assembly.presentation n) := by
  cases node with
  | loopEdge e startAt finishAt => exact closeEdge u.assembly (u.arrow e) startAt finishAt
  | identity r present native => exact atPresentation (y := y) present (L.sourceArrow (L.identity r native))
  | roundTrip _e _startAt _r _s present g _issued inv comp =>
    exact atPresentation (y := y) present (L.sourceArrow (L.compose g (L.inverse g inv) comp))
  | restricted e j k native omega =>
    exact liftOriginal (y := y)
      (restrictArrow owner.operations (receiveOriginalArrow y.a1 (u.arrow e)) native) omega

/-- The directed comparison, actual interface and continuation come from
    this assembly. Adjustment support belongs to this particular witness. -/
def EdgeAdjustment {t : OriginalFiniteTest y} (s : OriginalAssembly t) (e : Fin t.edgeCount) :=
  {z : y.AdjustmentWitness (t.region (t.start e)) (t.region (t.finish e)) (s.comparison e) (s.comparison e) //
    y.adjustmentSupport _ _ (t.interface e) (t.continuation e) (t.transition e)
      (s.comparison e) (s.comparison e) z}

def diagonalGauge {owner : AASC.SMOriginal687NativeOccurrence065.SourceOwner d o}
    {L : PSM1Operand y} (u : GeneratedUse owner) (nodes : ∀ n, NodeSource L u n)
    (edges : ∀ e, EdgeAdjustment u.assembly e) : OriginalGaugeFamily u.assembly u.assembly where
  localChange := fun n => nodeArrow (nodes n)
  adjustment := fun e => ⟨(edges e).val,(y.comparisonEq _ _).refl _⟩
  adjustmentSupported := fun e => (edges e).property

/-- 567 actually supplies this reduction occurrence at the original
    preparation. 554 fixes the full input load and reduced load there. -/
theorem prepared_loads (p : OriginalPreparation y) :
    p.formation.2.load = y.baselineLoad ∧
      p.reduction.afterLoad p.actual.vacuum.context.profile p.formation
        p.actual.representation p.actual.charge p.actual.witness = y.baselineLoad :=
  p.admitted.sameDomain p.actual.occurrence

/-- Same law at a generated formation indexed by the independent original
    vacuum, representation, charge and br graph receipt in ReductionAt. -/
theorem generated_loads {owner : AASC.SMOriginal687NativeOccurrence065.SourceOwner d o}
    (u : GeneratedUse owner) (red : ReductionAt d.reduction u.formation) :
    u.assembly.load = y.baselineLoad ∧
      d.reduction.afterLoad red.vacuum.context.profile u.formation red.representation red.charge
        red.witness = y.baselineLoad :=
  d.admitted.sameDomain red.occurrence

variable (w : CurrentOwner d o) {L : PSM1Operand y}

/-- Assemble the full 583 record on one attained raw leg. The raw
    application, entry, local test, support and encoder are source projections. -/
def diagonalComparison {a : RawApplication (latticeProgramme w.base)} (pair : MatchedEntries w a)
    (nodes : ∀ n, NodeSource L (rawGeneratedUse w pair) n)
    (edges : ∀ e, EdgeAdjustment (rawGeneratedUse w pair).assembly e)
    (red : ReductionAt d.reduction (rawGeneratedUse w pair).formation) : FrameComparison w.base.base := by
  let f := (encoding w.base).frame (outputPoint w a).1 (outputPoint w a).2
    pair.occurrence.role pair.occurrence.probe
  have load := (generated_loads (rawGeneratedUse w pair) red).1
  exact { left := a, right := a, original := {
    role := pair.occurrence.role
    leftQuery := pair.occurrence.probe
    rightQuery := pair.occurrence.probe
    test := f.test
    leftSupport := f.support
    rightSupport := f.support
    beta := f.beta
    leftEncode := f.encode
    rightEncode := f.encode
    leftRespects := f.respects
    rightRespects := f.respects
    leftFrame := rfl
    rightFrame := rfl
    gauge := diagonalGauge (rawGeneratedUse w pair) nodes edges
    sameDomain := ⟨load,load⟩
    leftEntry := pair.raw
    rightEntry := pair.raw } }

/-- Both original 710 graph computations preserve the entire actual entry
    on this diagonal. No independent second execution is claimed. -/
theorem diagonal_graph_readback
    (operations : AASC.SMOriginalContextAttachment.OriginalOperations (AASC.SMCharacterOperation.graphs o))
    {a : RawApplication (latticeProgramme w.base)} (pair : MatchedEntries w a)
    (nodes : ∀ n, NodeSource L (rawGeneratedUse w pair) n)
    (edges : ∀ e, EdgeAdjustment (rawGeneratedUse w pair).assembly e)
    (red : ReductionAt d.reduction (rawGeneratedUse w pair).formation) :
    comparisonEndpointGraphs w operations (diagonalComparison w pair nodes edges red) =
      (endpointGraph w operations pair.raw,endpointGraph w operations pair.raw) := rfl

/-- The key includes the entire raw application and the actual role/query. -/
def keyLoad (key : RawApplication (latticeProgramme w.base) × (Σ r, (programme w.base).AD r)) :=
  (AASC.SMLatticeComparison.frameAssembly (programme w.base) (state w.base)
    ((encoding w.base).frame (outputPoint w key.1).1 (outputPoint w key.1).2 key.2.1 key.2.2)).load

theorem comparison_key_loads (c : FrameComparison w.base.base) :
    keyLoad w (c.left,⟨c.original.role,c.original.leftQuery⟩) = y.baselineLoad ∧
    keyLoad w (c.right,⟨c.original.role,c.original.rightQuery⟩) = y.baselineLoad := by
  constructor
  · exact (congrArg (fun f : AASC.SMLatticeComparison.FrameCode (programme w.base) (state w.base)
      c.leftIndex c.leftInput c.original.role c.original.leftQuery =>
      (AASC.SMLatticeComparison.frameAssembly (programme w.base) (state w.base) f).load)
      c.original.leftFrame).trans c.original.sameDomain.1
  · exact (congrArg (fun f : AASC.SMLatticeComparison.FrameCode (programme w.base) (state w.base)
      c.rightIndex c.rightInput c.original.role c.original.rightQuery =>
      (AASC.SMLatticeComparison.frameAssembly (programme w.base) (state w.base) f).load)
      c.original.rightFrame).trans c.original.sameDomain.2

/-- A measured nonbaseline value would exclude either leg at this exact
    key, even for a nondiagonal comparison. No such discrepancy is asserted. -/
theorem nonbaseline_excludes_either_leg {a : RawApplication (latticeProgramme w.base)}
    (pair : MatchedEntries w a) (drift : (rawGeneratedUse w pair).assembly.load ≠ y.baselineLoad) :
    ¬ ∃ c : FrameComparison w.base.base,
      (c.left,(⟨c.original.role,c.original.leftQuery⟩ : Σ r, (programme w.base).AD r)) =
        (a,⟨pair.occurrence.role,pair.occurrence.probe⟩) ∨
      (c.right,(⟨c.original.role,c.original.rightQuery⟩ : Σ r, (programme w.base).AD r)) =
        (a,⟨pair.occurrence.role,pair.occurrence.probe⟩) := by
  rintro ⟨c,left | right⟩
  · exact drift ((congrArg (keyLoad w) left).symm.trans (comparison_key_loads w c).1)
  · exact drift ((congrArg (keyLoad w) right).symm.trans (comparison_key_loads w c).2)

end AASC.SMOriginalGauge142

#check AASC.SMOriginalGauge142.liftOriginal
#print axioms AASC.SMOriginalGauge142.liftOriginal
#check AASC.SMOriginalGauge142.lift_readback
#print axioms AASC.SMOriginalGauge142.lift_readback
#check AASC.SMOriginalGauge142.original_lift_iff
#print axioms AASC.SMOriginalGauge142.original_lift_iff
#check AASC.SMOriginalGauge142.closeEdge
#print axioms AASC.SMOriginalGauge142.closeEdge
#check AASC.SMOriginalGauge142.close_edge_omega
#print axioms AASC.SMOriginalGauge142.close_edge_omega
#check AASC.SMOriginalGauge142.atPresentation
#print axioms AASC.SMOriginalGauge142.atPresentation
#check AASC.SMOriginalGauge142.NodeSource
#print axioms AASC.SMOriginalGauge142.NodeSource
#check AASC.SMOriginalGauge142.nodeArrow
#print axioms AASC.SMOriginalGauge142.nodeArrow
#check AASC.SMOriginalGauge142.EdgeAdjustment
#print axioms AASC.SMOriginalGauge142.EdgeAdjustment
#check AASC.SMOriginalGauge142.diagonalGauge
#print axioms AASC.SMOriginalGauge142.diagonalGauge
#check AASC.SMOriginalGauge142.prepared_loads
#print axioms AASC.SMOriginalGauge142.prepared_loads
#check AASC.SMOriginalGauge142.generated_loads
#print axioms AASC.SMOriginalGauge142.generated_loads
#check AASC.SMOriginalGauge142.diagonalComparison
#print axioms AASC.SMOriginalGauge142.diagonalComparison
#check AASC.SMOriginalGauge142.diagonal_graph_readback
#print axioms AASC.SMOriginalGauge142.diagonal_graph_readback
#check AASC.SMOriginalGauge142.keyLoad
#print axioms AASC.SMOriginalGauge142.keyLoad
#check AASC.SMOriginalGauge142.comparison_key_loads
#print axioms AASC.SMOriginalGauge142.comparison_key_loads
#check AASC.SMOriginalGauge142.nonbaseline_excludes_either_leg
#print axioms AASC.SMOriginalGauge142.nonbaseline_excludes_either_leg
