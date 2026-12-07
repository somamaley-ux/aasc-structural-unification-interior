import SSMA5StandingComparison

/-! Original A1 continuation-site construction, Defs3.1/3.6--3.11,
Props5.3/5.6. Native restrictions are PARTIAL GRAPHS at actual presentations
and component occurrences. No total restriction or arbitrary extension is
assumed. The composite preservation witness and omega are constructed.

Original fixed-D site/readings/partial operations remain source inputs. This
does not certify an arbitrary schema as physical, change an old y.a1 fibre,
transport qualification, construct A4 response restrictions or conclude K1.
-/
namespace AASC.SMOriginalContinuationSite
open AASC.SMA5
set_option autoImplicit false

/-- Original component restriction graphs on one induced interface.
The laws apply ONLY to supplied graph occurrences; no domain is inhabited
and no result is selected. Strict classification/standing stay strict. -/
structure ReadingRestriction (v w : A1RoleValues) where
  fieldGraph : v.fieldCarrier → w.fieldCarrier → Type
  particleGraph : v.particle → w.particle → Type
  quotientGraph : v.quotient → w.quotient → Type
  transportGraph : v.transport → w.transport → Type
  boundaryGraph : v.boundary → w.boundary → Type
  classificationGraph : v.classification → w.classification → Type
  standingGraph : v.standing → w.standing → Type
  field_respects : ∀ a b x z, fieldGraph a x → fieldGraph b z →
    v.fieldEq.r a b → w.fieldEq.r x z
  particle_respects : ∀ a b x z, particleGraph a x → particleGraph b z →
    v.particleEq.r a b → w.particleEq.r x z
  quotient_respects : ∀ a b x z, quotientGraph a x → quotientGraph b z →
    v.quotientEq.r a b → w.quotientEq.r x z
  transport_respects : ∀ a b x z, transportGraph a x → transportGraph b z →
    v.transportEq.r a b → w.transportEq.r x z
  boundary_respects : ∀ a b x z, boundaryGraph a x → boundaryGraph b z →
    v.boundaryEq.r a b → w.boundaryEq.r x z
  classification_respects : ∀ a b x z, classificationGraph a x →
    classificationGraph b z → a = b → x = z
  standing_respects : ∀ a b x z, standingGraph a x → standingGraph b z → a = b → x = z

/-- The seven actual projections of ONE source-owned restriction occurrence. -/
structure RestrictedReading {v w : A1RoleValues} (f : ReadingRestriction v w)
    (a : A1Reading v) (b : A1Reading w) where
  fieldCarrier : f.fieldGraph a.fieldCarrier b.fieldCarrier
  particle : f.particleGraph a.particle b.particle
  quotient : f.quotientGraph a.quotient b.quotient
  transport : f.transportGraph a.transport b.transport
  boundary : f.boundaryGraph a.boundary b.boundary
  classification : f.classificationGraph a.classification b.classification
  standing : f.standingGraph a.standing b.standing

theorem restricted_preservation {v w : A1RoleValues} (f : ReadingRestriction v w)
    {a b : A1Reading v} {x z : A1Reading w}
    (left : RestrictedReading f a x) (right : RestrictedReading f b z)
    (h : A1Preserves v a b) : A1Preserves w x z :=
  ⟨f.field_respects _ _ _ _ left.fieldCarrier right.fieldCarrier h.1,
   f.particle_respects _ _ _ _ left.particle right.particle h.2.1,
   f.quotient_respects _ _ _ _ left.quotient right.quotient h.2.2.1,
   f.transport_respects _ _ _ _ left.transport right.transport h.2.2.2.1,
   f.boundary_respects _ _ _ _ left.boundary right.boundary h.2.2.2.2.1,
   f.classification_respects _ _ _ _ left.classification right.classification h.2.2.2.2.2.1,
   f.standing_respects _ _ _ _ left.standing right.standing h.2.2.2.2.2.2⟩

def InvariantTransitive (v : A1RoleValues) : Prop :=
  ∀ a b d : A1Reading v, A1Preserves v a b → A1Preserves v b d → A1Preserves v a d

theorem original_invariants_are_transitive (v : A1RoleValues) : InvariantTransitive v := by
  intro a b d h k
  exact ⟨v.fieldEq.trans h.1 k.1, v.particleEq.trans h.2.1 k.2.1,
    v.quotientEq.trans h.2.2.1 k.2.2.1, v.transportEq.trans h.2.2.2.1 k.2.2.2.1,
    v.boundaryEq.trans h.2.2.2.2.1 k.2.2.2.2.1,
    h.2.2.2.2.2.1.trans k.2.2.2.2.2.1,
    h.2.2.2.2.2.2.trans k.2.2.2.2.2.2⟩

/-- Original fixed-source on-interface data already received at553.
These observations have that original QUALIFIED scope. They do not assert
extractability of arbitrary raw presentations on every interface. -/
structure SiteInput (c : TargetContext) where
  Presentation : c.Domain → Type
  Interface : c.Domain → c.Domain → Type
  values : {U V : c.Domain} → Interface U V → A1RoleValues
  sourceReading : {U V : c.Domain} → (i : Interface U V) → Presentation U → A1Reading (values i)
  targetReading : {U V : c.Domain} → (i : Interface U V) → Presentation V → A1Reading (values i)
  supports : {U V : c.Domain} → Interface U V → c.continuation U V → Prop

variable {c : TargetContext} (s : SiteInput c)

/-- A1 Def3.10: construct a NEW source-defined witness fibre. No arbitrary
old y.a1 fibre is filled/changed and no old qualification is transferred. -/
def sourceSite : A1SourceSite c where
  Presentation := s.Presentation
  Interface := s.Interface
  values := s.values
  sourceReading := s.sourceReading
  targetReading := s.targetReading
  supports := s.supports
  BoundaryWitness := fun i _ p q => PLift (A1Preserves (s.values i)
    (s.sourceReading i p) (s.targetReading i q))

/-- Literal original-source receiving. Only the consumed on-interface data
are projected; the old arbitrary witness fibre is neither assumed canonical
nor overwritten. This input is an A1 primitive view, not a finished groupoid,
OriginalYD/A4 compatibility, SM survivor or Kernel license. -/
def originalSiteInput (g : A1SourceSite c) : SiteInput c where
  Presentation := g.Presentation
  Interface := g.Interface
  values := g.values
  sourceReading := g.sourceReading
  targetReading := g.targetReading
  supports := g.supports

/-- Receive an ACTUAL original elementary arrow. Its preservation supplies the
source-defined omega. Raw original arrows remain in OriginalCompositeUse. -/
def receiveOriginalArrow (g : A1SourceSite c) {U V : c.Domain}
    {p : g.Presentation U} {q : g.Presentation V} (a : A1SourceArrow g U V p q) :
    A1SourceArrow (sourceSite (originalSiteInput g)) U V p q where
  interface := a.interface
  continuation := a.continuation
  supported := a.supported
  omega := ⟨a.preserves⟩
  preserves := a.preserves

/-- Component projections of ONE native partial restriction. The native
operations below return this view AT their actual receipt, not beside it. -/
structure RestrictionView {U V A B : c.Domain}
    (i : s.Interface U V) (p : s.Presentation U) (q : s.Presentation V)
    (j : s.Interface A B) (a : s.Presentation A) (b : s.Presentation B) where
  components : ReadingRestriction (s.values i) (s.values j)
  source_occurrence : RestrictedReading components (s.sourceReading i p) (s.sourceReading j a)
  target_occurrence : RestrictedReading components (s.targetReading i q) (s.targetReading j b)

/-- Original CompD's four ACTUAL induced reading occurrences. There is no
final endpoint-preservation field and no total restriction operation. -/
structure CompositeView {U V W : c.Domain}
    (i : s.Interface U V) (j : s.Interface V W) (n : s.Interface U W)
    (p : s.Presentation U) (a b : s.Presentation V) (q : s.Presentation W) where
  leftRestriction : ReadingRestriction (s.values i) (s.values n)
  rightRestriction : ReadingRestriction (s.values j) (s.values n)
  leftMiddle : A1Reading (s.values n)
  rightMiddle : A1Reading (s.values n)
  left_source : RestrictedReading leftRestriction (s.sourceReading i p) (s.sourceReading n p)
  left_target : RestrictedReading leftRestriction (s.targetReading i a) leftMiddle
  right_source : RestrictedReading rightRestriction (s.sourceReading j b) rightMiddle
  right_target : RestrictedReading rightRestriction (s.targetReading j q) (s.targetReading n q)

/-- Original CD partial graphs and their literal source-owned projections.
ResD includes the actual presentation/extractability operands and outputs.
CompD remains domain-level; CompExtraction separately retains its ACTUAL
presentation-level extraction receipt, so no forall-p extraction is needed.
No native graph, extraction fibre or obstruction-zero guard is inhabited here.
No composite preservation/omega, full reader equality or source license input. -/
structure NativeOperations where
  ResD : {U V A B : c.Domain} → s.Interface U V → c.continuation U V →
    s.Presentation U → s.Presentation V → s.Interface A B → c.continuation A B →
    s.Presentation A → s.Presentation B → Type
  restriction_supported : ∀ {U V A B} {i : s.Interface U V} {k : c.continuation U V}
    {p : s.Presentation U} {q : s.Presentation V} {j : s.Interface A B}
    {l : c.continuation A B} {a : s.Presentation A} {b : s.Presentation B},
    ResD i k p q j l a b → s.supports i k → s.supports j l
  restrictionView : ∀ {U V A B} {i : s.Interface U V} {k : c.continuation U V}
    {p : s.Presentation U} {q : s.Presentation V} {j : s.Interface A B}
    {l : c.continuation A B} {a : s.Presentation A} {b : s.Presentation B},
    ResD i k p q j l a b → RestrictionView s i p q j a b
  CompD : {U V W : c.Domain} → s.Interface U V → c.continuation U V →
    s.Interface V W → c.continuation V W → s.Interface U W → c.continuation U W → Type
  composition_supported : ∀ {U V W} {i : s.Interface U V} {k : c.continuation U V}
    {j : s.Interface V W} {l : c.continuation V W} {n : s.Interface U W}
    {m : c.continuation U W}, CompD i k j l n m → s.supports n m
  CompExtraction : {U V W : c.Domain} →
    {p : s.Presentation U} → {a b : s.Presentation V} → {q : s.Presentation W} →
    (g : A1SourceArrow (sourceSite s) U V p a) →
    (h : A1SourceArrow (sourceSite s) V W b q) →
    {n : s.Interface U W} → {m : c.continuation U W} →
    CompD g.interface g.continuation h.interface h.continuation n m → Type
  compositeView : ∀ {U V W} {p : s.Presentation U} {a b : s.Presentation V}
    {q : s.Presentation W} (g : A1SourceArrow (sourceSite s) U V p a)
    (h : A1SourceArrow (sourceSite s) V W b q) {n : s.Interface U W}
    {m : c.continuation U W} (native : CompD g.interface g.continuation h.interface h.continuation n m),
    CompExtraction g h native → CompositeView s g.interface h.interface n p a b q
  Obstruction : Type
  zero : Obstruction
  boundaryObstruction : ∀ {U V W} {p : s.Presentation U} {a b : s.Presentation V}
    {q : s.Presentation W} (g : A1SourceArrow (sourceSite s) U V p a)
    (h : A1SourceArrow (sourceSite s) V W b q) {n : s.Interface U W}
    {m : c.continuation U W} (native : CompD g.interface g.continuation h.interface h.continuation n m),
    CompExtraction g h native → Obstruction

variable {s} (o : NativeOperations s)

/-- Restrict the actual elementary arrow using the native ResD result and
its OWN component occurrence view. No result or presentation is selected. -/
def restrictArrow {U V A B : c.Domain}
    {p : s.Presentation U} {q : s.Presentation V}
    (g : A1SourceArrow (sourceSite s) U V p q)
    {j : s.Interface A B} {l : c.continuation A B}
    {a : s.Presentation A} {b : s.Presentation B}
    (native : o.ResD g.interface g.continuation p q j l a b) :
    A1SourceArrow (sourceSite s) A B a b := by
  let view := o.restrictionView native
  have preserved := restricted_preservation view.components view.source_occurrence
    view.target_occurrence g.preserves
  exact ⟨j, l, o.restriction_supported native g.supported, ⟨preserved⟩, preserved⟩

theorem restricted_arrow_uses_native_interface {U V A B : c.Domain}
    {p : s.Presentation U} {q : s.Presentation V}
    (g : A1SourceArrow (sourceSite s) U V p q)
    {j : s.Interface A B} {l : c.continuation A B}
    {a : s.Presentation A} {b : s.Presentation B}
    (native : o.ResD g.interface g.continuation p q j l a b) :
    (restrictArrow o g native).interface = j ∧
      (restrictArrow o g native).continuation = l := ⟨rfl, rfl⟩

/-- Six original Def3.11 clauses at the SAME native CompD and extraction
receipts. Clause(v) is common-codomain transitivity, not final Preserve_R. -/
structure CompAdm {U V W : c.Domain}
    {p : s.Presentation U} {a b : s.Presentation V} {q : s.Presentation W}
    (g : A1SourceArrow (sourceSite s) U V p a)
    (h : A1SourceArrow (sourceSite s) V W b q)
    {n : s.Interface U W} {m : c.continuation U W}
    (native : o.CompD g.interface g.continuation h.interface h.continuation n m)
    (extraction : o.CompExtraction g h native) : Prop where
  middle : A1Preserves (s.values n)
    (o.compositeView g h native extraction).leftMiddle
    (o.compositeView g h native extraction).rightMiddle
  nativeAdmitted : Nonempty (o.CompD g.interface g.continuation h.interface h.continuation n m)
  fixation : (s.values n).boundaryEq.r
    (o.compositeView g h native extraction).leftMiddle.boundary
    (o.compositeView g h native extraction).rightMiddle.boundary
  commonQuotient : (s.values n).quotientEq.r
    (o.compositeView g h native extraction).leftMiddle.quotient
    (o.compositeView g h native extraction).rightMiddle.quotient
  invariantTransitivity : InvariantTransitive (s.values n)
  obstructionZero : o.boundaryObstruction g h native extraction = o.zero

/-- Derive fixation, common quotient and transitivity from the ORIGINAL
middle agreement in its actual induced codomains. Keep obstruction zero as
its original guard. This supplies no endpoint preservation. -/
def admitComposition {U V W : c.Domain}
    {p : s.Presentation U} {a b : s.Presentation V} {q : s.Presentation W}
    (g : A1SourceArrow (sourceSite s) U V p a)
    (h : A1SourceArrow (sourceSite s) V W b q)
    {n : s.Interface U W} {m : c.continuation U W}
    (native : o.CompD g.interface g.continuation h.interface h.continuation n m)
    (extraction : o.CompExtraction g h native)
    (middle : A1Preserves (s.values n)
      (o.compositeView g h native extraction).leftMiddle
      (o.compositeView g h native extraction).rightMiddle)
    (zero : o.boundaryObstruction g h native extraction = o.zero) :
    CompAdm o g h native extraction where
  middle := middle
  nativeAdmitted := ⟨native⟩
  fixation := middle.2.2.2.2.1
  commonQuotient := middle.2.2.1
  invariantTransitivity := original_invariants_are_transitive _
  obstructionZero := zero

theorem composite_preservation {U V W : c.Domain}
    {p : s.Presentation U} {a b : s.Presentation V} {q : s.Presentation W}
    (g : A1SourceArrow (sourceSite s) U V p a)
    (h : A1SourceArrow (sourceSite s) V W b q)
    {n : s.Interface U W} {m : c.continuation U W}
    (native : o.CompD g.interface g.continuation h.interface h.continuation n m)
    (extraction : o.CompExtraction g h native) (adm : CompAdm o g h native extraction) :
    A1Preserves (s.values n) (s.sourceReading n p) (s.targetReading n q) := by
  let view := o.compositeView g h native extraction
  have left := restricted_preservation view.leftRestriction view.left_source
    view.left_target g.preserves
  have right := restricted_preservation view.rightRestriction view.right_source
    view.right_target h.preserves
  exact adm.invariantTransitivity _ _ _
    (adm.invariantTransitivity _ _ _ left adm.middle) right

/-- Compute the original composite arrow/omega from the actual native
request. No Type-valued receipt is chosen from a mere existence proposition. -/
def compositeArrow {U V W : c.Domain}
    {p : s.Presentation U} {a b : s.Presentation V} {q : s.Presentation W}
    (g : A1SourceArrow (sourceSite s) U V p a)
    (h : A1SourceArrow (sourceSite s) V W b q)
    {n : s.Interface U W} {m : c.continuation U W}
    (native : o.CompD g.interface g.continuation h.interface h.continuation n m)
    (extraction : o.CompExtraction g h native) (adm : CompAdm o g h native extraction) :
    A1SourceArrow (sourceSite s) U W p q where
  interface := n
  continuation := m
  supported := o.composition_supported native
  omega := ⟨composite_preservation o g h native extraction adm⟩
  preserves := composite_preservation o g h native extraction adm

theorem composite_uses_original_native_pair {U V W : c.Domain}
    {p : s.Presentation U} {a b : s.Presentation V} {q : s.Presentation W}
    (g : A1SourceArrow (sourceSite s) U V p a)
    (h : A1SourceArrow (sourceSite s) V W b q)
    {n : s.Interface U W} {m : c.continuation U W}
    (native : o.CompD g.interface g.continuation h.interface h.continuation n m)
    (extraction : o.CompExtraction g h native) (adm : CompAdm o g h native extraction) :
    (compositeArrow o g h native extraction adm).interface = n ∧
      (compositeArrow o g h native extraction adm).continuation = m := ⟨rfl, rfl⟩

/-- One actual source invocation retains BOTH original component arrows,
including their original Type-valued omega payloads, plus the SAME native
CompD/extraction records. Its resulting arrow is COMPUTED, not a field.
This does not rewrite the old source's physical Call or grant its arbitrary
BoundaryWitness fibre a new inhabitant. A4 receiving remains a separate leg. -/
structure OriginalCompositeUse (g : A1SourceSite c)
    (operations : NativeOperations (originalSiteInput g))
    {U V W : c.Domain} (p : g.Presentation U) (a b : g.Presentation V)
    (q : g.Presentation W) where
  left : A1SourceArrow g U V p a
  right : A1SourceArrow g V W b q
  interface : g.Interface U W
  continuation : c.continuation U W
  native : operations.CompD left.interface left.continuation right.interface
    right.continuation interface continuation
  extraction : operations.CompExtraction (receiveOriginalArrow g left)
    (receiveOriginalArrow g right) native
  admitted : CompAdm operations (receiveOriginalArrow g left)
    (receiveOriginalArrow g right) native extraction

/-- Source-specific Prop5.3 receiving: the exact original elementary arrows
are bound to the source-defined instance before the composite is derived. -/
def originalCompositeArrow (g : A1SourceSite c)
    (operations : NativeOperations (originalSiteInput g))
    {U V W : c.Domain} {p : g.Presentation U} {a b : g.Presentation V}
    {q : g.Presentation W} (use : OriginalCompositeUse g operations p a b q) :
    A1SourceArrow (sourceSite (originalSiteInput g)) U W p q :=
  compositeArrow operations (receiveOriginalArrow g use.left)
    (receiveOriginalArrow g use.right) use.native use.extraction use.admitted

theorem original_composite_uses_its_actual_interface (g : A1SourceSite c)
    (operations : NativeOperations (originalSiteInput g))
    {U V W : c.Domain} {p : g.Presentation U} {a b : g.Presentation V}
    {q : g.Presentation W} (use : OriginalCompositeUse g operations p a b q) :
    (originalCompositeArrow g operations use).interface = use.interface ∧
      (originalCompositeArrow g operations use).continuation = use.continuation := ⟨rfl, rfl⟩

end AASC.SMOriginalContinuationSite
