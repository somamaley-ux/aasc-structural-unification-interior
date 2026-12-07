import SSMOriginalAlgebraImage

/-! Source-native A6 receiving (A6Defs5.6–5.9/Th12.1).
RepRaw below is CONSTRUCTED as actual native application/alpha data, not an
opaque type plus a free interpretation map. One original partial Programme
family retains the original Formation domain; the physical-site carrier is
shared across formations. No universal positive response/realization is assumed.
The primitive vacuum/charge response graph and every A6 effect/admission law
remain ORIGINAL conditional source inputs. Carrier substitution does not prove
physical authority, full RedRep, independent rho, comparison coverage or Mraw.
-/
namespace AASC.SMNativeA6Incidence
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMOriginalAlgebraImage
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}

abbrev Programmes (R : ResponseGraphs k) := (f : Formation y) → Programme R f

def SourceSite (src : Programmes R) :=
  {site : LocalSite k // ∃ f : Formation y, UsedSite (src f) site}

def embedSite (src : Programmes R) (f : Formation y) (site : Site (src f)) : SourceSite src :=
  ⟨site.val,⟨f,site.property⟩⟩

/-- Same physical (U,pi) across preparations, not a new carrier per request. -/
structure NativeFamily (src : Programmes R) where
  Algebra : Type
  V : Algebra → SourceSite src → Type
  alpha : (a : Algebra) → (site : SourceSite src) →
    R.E site.val.1 site.val.2 → V a site → Type

variable {src : Programmes R} (G : NativeFamily src)

/-- Only the actual formation's ORIGINAL whole output/independent reader law
is needed for a615 receiving view; no global reader or output existence gate. -/
structure ReaderAt (f : Formation y) (out : OriginalOutput (src f)) where
  read : (a : G.Algebra) → (i : ParticleIndex k f) →
    G.V a (embedSite src f (inputSite (src f) i)) →
    (role : LedgerRole) → (q : (src f).AD role) → (src f).RawAnswer role q
  preserves : ∀ a i e v, G.alpha a (embedSite src f (inputSite (src f) i)) e v → ∀ role q,
    ((src f).answerEq role q).r (originalRead (src f) out i e role q) (read a i v role q)

def localView (f : Formation y) (out : OriginalOutput (src f)) (reader : ReaderAt G f out) :
    LocalAlgRef (src f) out where
  Algebra := G.Algebra
  V := fun a site => G.V a (embedSite src f site)
  alpha := fun a site e v => G.alpha a (embedSite src f site) e v
  inputRead := reader.read
  inputPreserves := reader.preserves

/-- Actual native source/result/alpha/application, BEFORE vacuum support/q.
No target value is selected from an arbitrary relation. -/
structure NativeRep (G : NativeFamily src) where
  formation : Formation y
  algebra : G.Algebra
  index : ParticleIndex k formation
  source : NativeE R index
  role : LedgerRole
  query : (src formation).AD role
  inputRealized : G.V algebra (embedSite src formation (inputSite (src formation) index))
  entry : ApplicationEntry (src formation) index source role query
  outputRealized : G.V algebra (embedSite src formation (resultSite entry))
  inputRealization : G.alpha algebra
    (embedSite src formation (inputSite (src formation) index)) source inputRealized
  outputRealization : G.alpha algebra (embedSite src formation (resultSite entry))
    entry.result.response outputRealized

def fromImage {f : Formation y} {out : OriginalOutput (src f)} {reader : ReaderAt G f out}
    {a : G.Algebra} {i : ParticleIndex k f} {e : NativeE R i} {role : LedgerRole}
    {q : (src f).AD role} {v : G.V a (embedSite src f (inputSite (src f) i))}
    (image : ApplicationImage (localView G f out reader) a i e role q v) : NativeRep G where
  formation := f
  algebra := a
  index := i
  source := e
  role := role
  query := q
  inputRealized := v
  entry := image.1
  outputRealized := image.2.1
  inputRealization := image.2.2.1
  outputRealization := image.2.2.2

def toImage (r : NativeRep G) (out : OriginalOutput (src r.formation))
    (reader : ReaderAt G r.formation out) :
    ApplicationImage (localView G r.formation out reader) r.algebra r.index r.source
      r.role r.query r.inputRealized :=
  ⟨r.entry,r.outputRealized,r.inputRealization,r.outputRealization⟩

theorem same_physical_site_does_not_duplicate_the_carrier
    (a : G.Algebra) (f g : Formation y) (site : Site (src f)) (other : Site (src g))
    (same : site.val = other.val) :
    G.V a (embedSite src f site) = G.V a (embedSite src g other) := by
  have eqSite : embedSite src f site = embedSite src g other := Subtype.ext same
  exact congrArg (G.V a) eqSite

theorem native_receiving_recovers_original_application (r : NativeRep G)
    (out : OriginalOutput (src r.formation)) (reader : ReaderAt G r.formation out) :
    (toImage G r out reader).1 = r.entry := rfl

theorem from_image_preserves_actual_source_formation
    {f : Formation y} {out : OriginalOutput (src f)} {reader : ReaderAt G f out}
    {a : G.Algebra} {i : ParticleIndex k f} {e : NativeE R i} {role : LedgerRole}
    {q : (src f).AD role} {v : G.V a (embedSite src f (inputSite (src f) i))}
    (image : ApplicationImage (localView G f out reader) a i e role q v) :
    (fromImage G image).formation = f := rfl

variable {b : BaselineTypes y} {vs : VacuumSchema y b} {vac : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}

/-- The ORIGINAL native partial response receipt is retained, indexed by the
specified vacuum/profile/charge and exact native entry. Formation match is
constructed in this graph, independently for each native operand. -/
def scopedResponse {ChargeRaw : Type}
    (nativeResponse : VacuumFamily y b → NativeRep G → ChargeRaw → Type)
    (profile : VacuumFamily y b) (formation : Formation y) (rep : NativeRep G) (charge : ChargeRaw) : Type :=
  PLift (formation = rep.formation) × nativeResponse profile rep charge

/-- Original A6 primitive fields on the actual native carrier. There is NO
RepRaw field or free native interpretation callback. The primitive response,
effects and their physical source meanings are inputs, not proved authority.
Each original comparison/choice endpoint retains its OWN source formation. -/
structure SourceInputs (G : NativeFamily src) (b : BaselineTypes y)
    (s : VacuumSchema y b) (v : VacuumContext s)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target) where
  ChargeRaw : Type
  TransitionRaw : Type
  TransportRaw : Type
  LoopRaw : Type
  DeformationRaw : Type
  RestorationRaw : Type
  ChargeQuery : Type
  ChargeAnswer : ChargeQuery → Type
  chargeEq : (q : ChargeQuery) → Setoid (ChargeAnswer q)
  chargeRead : ChargeRaw → (q : ChargeQuery) → ChargeAnswer q
  nativeResponse : VacuumFamily y b → NativeRep G → ChargeRaw → Type
  transition : (profile : VacuumFamily y b) → (f : Formation y) → (r : NativeRep G) → (c : ChargeRaw) →
    scopedResponse G nativeResponse profile f r c → TransitionRaw
  transport : (profile : VacuumFamily y b) → (f : Formation y) → (r : NativeRep G) → (c : ChargeRaw) →
    scopedResponse G nativeResponse profile f r c → TransportRaw
  loop : (profile : VacuumFamily y b) → (f : Formation y) → (r : NativeRep G) → (c : ChargeRaw) → scopedResponse G nativeResponse profile f r c → LoopRaw
  deformation : (profile : VacuumFamily y b) → (f : Formation y) → (r : NativeRep G) → (c : ChargeRaw) →
    scopedResponse G nativeResponse profile f r c → DeformationRaw
  restoration : (profile : VacuumFamily y b) → (f : Formation y) → (r : NativeRep G) → (c : ChargeRaw) →
    scopedResponse G nativeResponse profile f r c → RestorationRaw
  afterLoad : (profile : VacuumFamily y b) → (f : Formation y) → (r : NativeRep G) → (c : ChargeRaw) → scopedResponse G nativeResponse profile f r c →
    OriginalLoad y.Degree y.Bulk y.BoundaryLoad y.Counterterm y.Measure
  TransitionSupported : Formation y → NativeRep G → ChargeRaw → TransitionRaw → Type
  TransportSupported : Formation y → NativeRep G → ChargeRaw → TransportRaw → Type
  LoopSupported : Formation y → NativeRep G → ChargeRaw → LoopRaw → Type
  ChargeSupported : (f : Formation y) → y.roles.charge y.target → ChargeRaw → Type
  deformationRelation : DeformationRaw → b.Deformation y.target → Prop
  restorationRelation : RestorationRaw → b.Restoration y.target → Prop
  Branch : Type
  branchEq : Setoid Branch
  branch : (profile : VacuumFamily y b) → (f : Formation y) → (r : NativeRep G) → (c : ChargeRaw) →
    scopedResponse G nativeResponse profile f r c → Branch
  comparison : (lv rv : VacuumPresentation v) → (p : OriginalProbe y) →
    (lr : NativeRep G) → (lc : ChargeRaw) → scopedResponse G nativeResponse lv.context.profile ⟨p.test,p.left⟩ lr lc →
    (rr : NativeRep G) → (rc : ChargeRaw) → scopedResponse G nativeResponse rv.context.profile ⟨p.test,p.right⟩ rr rc → Type
  originalChoice : SourceChoiceKind → (lv rv : VacuumPresentation v) → (p : OriginalProbe y) →
    (lr : NativeRep G) → (lc : ChargeRaw) → scopedResponse G nativeResponse lv.context.profile ⟨p.test,p.left⟩ lr lc →
    (rr : NativeRep G) → (rc : ChargeRaw) → scopedResponse G nativeResponse rv.context.profile ⟨p.test,p.right⟩ rr rc → Type

  choiceComparison : ∀ (k : SourceChoiceKind) (lv rv : VacuumPresentation v) (p : OriginalProbe y)
    (lr : NativeRep G) (lc : ChargeRaw) (lw : scopedResponse G nativeResponse lv.context.profile ⟨p.test,p.left⟩ lr lc)
    (rr : NativeRep G) (rc : ChargeRaw) (rw : scopedResponse G nativeResponse rv.context.profile ⟨p.test,p.right⟩ rr rc),
    originalChoice k lv rv p lr lc lw rr rc rw → comparison lv rv p lr lc lw rr rc rw
  choiceBranch : ∀ (k : SourceChoiceKind) (lv rv : VacuumPresentation v) (p : OriginalProbe y)
    (lr : NativeRep G) (lc : ChargeRaw) (lw : scopedResponse G nativeResponse lv.context.profile ⟨p.test,p.left⟩ lr lc)
    (rr : NativeRep G) (rc : ChargeRaw) (rw : scopedResponse G nativeResponse rv.context.profile ⟨p.test,p.right⟩ rr rc),
    originalChoice k lv rv p lr lc lw rr rc rw → branchEq.r
      (branch lv.context.profile ⟨p.test,p.left⟩ lr lc lw)
      (branch rv.context.profile ⟨p.test,p.right⟩ rr rc rw)

def reduction (n : SourceInputs G b vs vac assemble) : ReductionData y b vs vac assemble where
  RepRaw := NativeRep G
  response := scopedResponse G n.nativeResponse
  ChargeRaw := n.ChargeRaw
  TransitionRaw := n.TransitionRaw
  TransportRaw := n.TransportRaw
  LoopRaw := n.LoopRaw
  DeformationRaw := n.DeformationRaw
  RestorationRaw := n.RestorationRaw
  ChargeQuery := n.ChargeQuery
  ChargeAnswer := n.ChargeAnswer
  chargeEq := n.chargeEq
  chargeRead := n.chargeRead
  transition := n.transition
  transport := n.transport
  loop := n.loop
  deformation := n.deformation
  restoration := n.restoration
  afterLoad := n.afterLoad
  TransitionSupported := n.TransitionSupported
  TransportSupported := n.TransportSupported
  LoopSupported := n.LoopSupported
  ChargeSupported := n.ChargeSupported
  deformationRelation := n.deformationRelation
  restorationRelation := n.restorationRelation
  Branch := n.Branch
  branchEq := n.branchEq
  branch := n.branch
  comparison := n.comparison
  originalChoice := n.originalChoice
  choiceComparison := n.choiceComparison
  choiceBranch := n.choiceBranch

variable (n : SourceInputs G b vs vac assemble)

def receiveOccurrence (vp : VacuumPresentation vac) (rep : NativeRep G) (charge : n.ChargeRaw)
    (support : n.nativeResponse vp.context.profile rep charge) : Occurrence (reduction G n) where
  vacuum := vp
  input := rep.formation
  representation := rep
  charge := charge
  witness := ⟨⟨rfl⟩,support⟩

def receiveAt (vp : VacuumPresentation vac) (rep : NativeRep G) (charge : n.ChargeRaw)
    (support : n.nativeResponse vp.context.profile rep charge) :
    ReductionAt (reduction G n) rep.formation where
  vacuum := vp
  representation := rep
  charge := charge
  witness := ⟨⟨rfl⟩,support⟩

def primitiveResponse (o : Occurrence (reduction G n)) :
    n.nativeResponse o.vacuum.context.profile o.representation o.charge := o.witness.2

/-- Type-valued original native receipts, not claimed as all A6 effects. -/
def originalAction (o : Occurrence (reduction G n)) :
    actionGraph R ((src o.representation.formation).call o.representation.index
      o.representation.source o.representation.role o.representation.query
      o.representation.entry.domain) o.representation.source o.representation.entry.result.response :=
  o.representation.entry.action

def originalExtraction (o : Occurrence (reduction G n)) :
    (src o.representation.formation).boundaryExtraction o.representation.index
      o.representation.source o.representation.role o.representation.query
      o.representation.entry.domain o.representation.entry.result o.representation.entry.boundary :=
  o.representation.entry.extraction

def originalOutputRealization (o : Occurrence (reduction G n)) :
    G.alpha o.representation.algebra
      (embedSite src o.representation.formation (resultSite o.representation.entry))
      o.representation.entry.result.response o.representation.outputRealized :=
  o.representation.outputRealization

theorem original_A6_representation_carrier_is_native : (reduction G n).RepRaw = NativeRep G := rfl

theorem every_occurrence_keeps_its_own_original_formation (o : Occurrence (reduction G n)) :
    o.input = o.representation.formation := o.witness.1.down

theorem received_occurrence_has_same_native_representation
    (vp : VacuumPresentation vac) (rep : NativeRep G) (charge : n.ChargeRaw)
    (support : n.nativeResponse vp.context.profile rep charge) :
    (receiveOccurrence G n vp rep charge support).representation = rep := rfl

theorem original_partial_response_receipt_is_retained
    (vp : VacuumPresentation vac) (rep : NativeRep G) (charge : n.ChargeRaw)
    (support : n.nativeResponse vp.context.profile rep charge) :
    primitiveResponse G n (receiveOccurrence G n vp rep charge support) = support := rfl

theorem actual_residual_image_keeps_whole_native_source
    (vp : VacuumPresentation vac) (rep : NativeRep G) (charge : n.ChargeRaw)
    (support : n.nativeResponse vp.context.profile rep charge) :
    (presentResidual (reduction G n) (receiveOccurrence G n vp rep charge support)).1.representation = rep := rfl

theorem source_effects_are_original_same_occurrence_operations (o : Occurrence (reduction G n)) :
    (reducedDatum (reduction G n) o).transition =
      n.transition o.vacuum.context.profile o.input o.representation o.charge o.witness ∧
    (reducedDatum (reduction G n) o).transport =
      n.transport o.vacuum.context.profile o.input o.representation o.charge o.witness ∧
    (reducedDatum (reduction G n) o).loop =
      n.loop o.vacuum.context.profile o.input o.representation o.charge o.witness ∧
    (reducedDatum (reduction G n) o).deformation =
      n.deformation o.vacuum.context.profile o.input o.representation o.charge o.witness ∧
    (reducedDatum (reduction G n) o).restoration =
      n.restoration o.vacuum.context.profile o.input o.representation o.charge o.witness :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The original admission/refinement hypotheses on THIS exact native source.
Original ResRef readback/exactness laws are EXPLICIT inputs, not newly derived.
No desired NEW native-to-A6/whole-source matching certificate, V or q is received. -/
structure PreparationInputs (vp : VacuumPresentation vac) (rep : NativeRep G)
    (charge : n.ChargeRaw) (support : n.nativeResponse vp.context.profile rep charge) where
  schema : ResidualSchema (reduction G n)
  laws : ReductionLaws (reduction G n) schema
  refinement : OriginalRefinementData (reduction G n) schema
  retained : refinement.Retained
    (presentResidual (reduction G n) (receiveOccurrence G n vp rep charge support))

def preparation (vp : VacuumPresentation vac) (rep : NativeRep G) (charge : n.ChargeRaw)
    (support : n.nativeResponse vp.context.profile rep charge)
    (out : OriginalOutput (src rep.formation)) (u : PreparationInputs G n vp rep charge support) :
    OriginalPreparation y where
  formation := rep.formation
  particles := k
  responses := responseFamily (src rep.formation) out
  baselineTypes := b
  vacuumSchema := vs
  vacuum := vac
  assemble := assemble
  reduction := reduction G n
  schema := u.schema
  admitted := constructAdmissibleReduction (reduction G n) u.schema u.laws
  refinement := u.refinement
  actual := receiveAt G n vp rep charge support
  retained := u.retained

section Prepared
variable (vp : VacuumPresentation vac) (rep : NativeRep G) (charge : n.ChargeRaw)
  (support : n.nativeResponse vp.context.profile rep charge)
  (out : OriginalOutput (src rep.formation)) (u : PreparationInputs G n vp rep charge support)

theorem preparation_formation_is_computed_from_native_source :
    (preparation G n vp rep charge support out u).formation = rep.formation := rfl

theorem preparation_actual_representation_is_native :
    (preparation G n vp rep charge support out u).actual.representation = rep := rfl

theorem preparation_candidate_retains_native_source_and_alpha :
    (candidate (preparation G n vp rep charge support out u)).val.1.representation = rep := rfl

/-- Existing615 fields feed the SAME newly constructed567 preparation/modules.
Its old opaque qualified points are not cast, equated or transferred. -/
theorem actual_modules_use_same_physical_site_family
    (reader : ReaderAt G rep.formation out)
    (m : OtherInputs (localView G rep.formation out reader))
    {Z : Type} {F : OriginalResidualCarriers (preparation G n vp rep charge support out u) Z}
    (V : OriginalFullV (preparation G n vp rep charge support out u) Z F)
    (a : G.Algebra) (i : ParticleIndex k rep.formation) :
    (modules V (moduleInputs (localView G rep.formation out reader) m)).V a i =
      G.V a (embedSite src rep.formation (inputSite (src rep.formation) i)) := rfl

end Prepared
end AASC.SMNativeA6Incidence
