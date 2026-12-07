import SSMWholeSourceReader

/-! Original PSM3 Th5.2 receiving; CSP-R Props2.2/2.4 attained reconstruction.
WV and its ORIGINAL licensed witness-preservation law are received, not proved
from a typed Protocol. The new construction is the two attained quotients,
their inverse comparison and actual current-output/module readbacks. No raw
alpha inverse, representative selector, arbitrary-G extension or global source
surjectivity is required. The fixed original classified context is retained.
Full action/domain descent additionally needs original post-operation contexts;
full residual RedRep additionally needs original PSM6 Res(Break) induction.
Neither those conclusions nor physical authority follow from this signature. -/
namespace AASC.SMContextAlgebraicReader
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R) (G : NativeFamily (programme p))

/-- The original independent WV at ONE original classified context. Its
input contains no native source e or selected alpha preimage. -/
abbrev AlgebraicRead (a : G.Algebra) (site : SourceSite (programme p)) :=
  G.V a site → (r : LedgerRole) → (q : p.AD r) → Reply p r q

/-- Received original PSM3 Th5.2 data ONLY on this actual context. No
qualified reader on every arbitrary classified context is required. -/
structure OriginalReader (a : G.Algebra) (site : SourceSite (programme p))
    (ctx : ClassifiedContext k site.val.1 site.val.2) where
  read : AlgebraicRead p G a site
  preserves : ∀ e v, G.alpha a site e v → ∀ r q,
    (replyEq p r q).r (AASC.SMWholeSourceReader.read p ⟨site.val.1,site.val.2,ctx,e⟩ r q) (read v r q)

/-- Actual realization receipts, before either quotient. Complete native source
and algebraic values are retained. No chosen inverse of alpha occurs. -/
structure Attainment (a : G.Algebra) (site : SourceSite (programme p))
    (_ctx : ClassifiedContext k site.val.1 site.val.2) where
  source : R.E site.val.1 site.val.2
  realized : G.V a site
  witness : G.alpha a site source realized

variable {p G} {a : G.Algebra} {site : SourceSite (programme p)}
  {ctx : ClassifiedContext k site.val.1 site.val.2}

variable (original : OriginalReader p G a site ctx)

def sourceSetoid : Setoid (Attainment p G a site ctx) where
  r := fun x z => ∀ r q, (replyEq p r q).r
    (read p ⟨site.val.1,site.val.2,ctx,x.source⟩ r q)
    (read p ⟨site.val.1,site.val.2,ctx,z.source⟩ r q)
  iseqv := ⟨fun _ _ _ => (replyEq p _ _).refl _,
    fun h r q => (replyEq p r q).symm (h r q),
    fun h g r q => (replyEq p r q).trans (h r q) (g r q)⟩

def algebraicSetoid : Setoid (Attainment p G a site ctx) where
  r := fun x z => ∀ r q, (replyEq p r q).r (original.read x.realized r q) (original.read z.realized r q)
  iseqv := ⟨fun _ _ _ => (replyEq p _ _).refl _,
    fun h r q => (replyEq p r q).symm (h r q),
    fun h g r q => (replyEq p r q).trans (h r q) (g r q)⟩


theorem attained_kernel_equivalence (x z : Attainment p G a site ctx) :
    (sourceSetoid (p := p) (G := G)).r x z ↔ (algebraicSetoid original).r x z := by
  constructor
  · intro h r q
    exact (replyEq p r q).trans ((replyEq p r q).symm (original.preserves x.source x.realized x.witness r q))
      ((replyEq p r q).trans (h r q) (original.preserves z.source z.realized z.witness r q))
  · intro h r q
    exact (replyEq p r q).trans (original.preserves x.source x.realized x.witness r q)
      ((replyEq p r q).trans (h r q) ((replyEq p r q).symm (original.preserves z.source z.realized z.witness r q)))

def toAlgebraic : Quotient (sourceSetoid (p := p) (G := G) (a := a) (site := site) (ctx := ctx)) →
    Quotient (algebraicSetoid (a := a) (site := site) (ctx := ctx) original) :=
  Quotient.map id (fun x z h => (attained_kernel_equivalence original x z).mp h)

def toSource : Quotient (algebraicSetoid (a := a) (site := site) (ctx := ctx) original) →
    Quotient (sourceSetoid (p := p) (G := G) (a := a) (site := site) (ctx := ctx)) :=
  Quotient.map id (fun x z h => (attained_kernel_equivalence original x z).mpr h)

theorem source_roundtrip (x : Quotient (sourceSetoid (p := p) (G := G) (a := a) (site := site) (ctx := ctx))) :
    toSource original (toAlgebraic original x) = x := by
  induction x using Quotient.inductionOn with | h x => rfl

theorem algebraic_roundtrip (x : Quotient (algebraicSetoid (a := a) (site := site) (ctx := ctx) original)) :
    toAlgebraic original (toSource original x) = x := by
  induction x using Quotient.inductionOn with | h x => rfl

/-- Canonical comparison of attained RESPONSE quotients, not bare source types. -/
def attainedEquiv : Quotient (sourceSetoid (p := p) (G := G) (a := a) (site := site) (ctx := ctx)) ≃
    Quotient (algebraicSetoid (a := a) (site := site) (ctx := ctx) original) where
  toFun := toAlgebraic original
  invFun := toSource original
  left_inv := source_roundtrip original
  right_inv := algebraic_roundtrip original

theorem comparison_on_actual_receipt (x : Attainment p G a site ctx) :
    attainedEquiv original (Quotient.mk _ x) = Quotient.mk _ x := rfl

include original in
theorem same_realized_value_has_same_source_class (x z : Attainment p G a site ctx)
    (same : x.realized = z.realized) :
    Quotient.mk (sourceSetoid (p := p) (G := G)) x = Quotient.mk _ z := by
  apply Quotient.sound
  apply (attained_kernel_equivalence original x z).mpr
  intro r q
  rw [same]
  exact (replyEq p r q).refl _

def sourceReadClass (r : LedgerRole) (q : p.AD r) :
    Quotient (sourceSetoid (p := p) (G := G) (a := a) (site := site) (ctx := ctx)) → Quotient (replyEq p r q) :=
  Quotient.lift (fun x => Quotient.mk _ (read p ⟨site.val.1,site.val.2,ctx,x.source⟩ r q))
    (fun _ _ h => Quotient.sound (h r q))

def algebraicReadClass (r : LedgerRole) (q : p.AD r) :
    Quotient (algebraicSetoid (a := a) (site := site) (ctx := ctx) original) → Quotient (replyEq p r q) :=
  Quotient.lift (fun x => Quotient.mk _ (original.read x.realized r q))
    (fun _ _ h => Quotient.sound (h r q))

theorem comparison_preserves_every_original_readback
    (x : Quotient (sourceSetoid (p := p) (G := G) (a := a) (site := site) (ctx := ctx)))
    (r : LedgerRole) (q : p.AD r) :
    sourceReadClass r q x = algebraicReadClass original r q (toAlgebraic original x) := by
  induction x using Quotient.inductionOn with
  | h x => exact Quotient.sound (original.preserves x.source x.realized x.witness r q)

variable (p G)

/-- Actual616 output alpha receipt supplies an attained point without any
target-in-formation, arbitrary all-E attainment or positive occupancy axiom. -/
def outputAttainment (rep : NativeRep G) : Attainment p G rep.algebra
    (embedSite (programme p) rep.formation (resultSite rep.entry)) rep.entry.result.context :=
  ⟨rep.entry.result.response,rep.outputRealized,rep.outputRealization⟩

def actualSourceClass (rep : NativeRep G) :=
  Quotient.mk (sourceSetoid (p := p) (G := G)) (outputAttainment p G rep)

def actualAlgebraicClass (rep : NativeRep G)
    (reader : OriginalReader p G rep.algebra
      (embedSite (programme p) rep.formation (resultSite rep.entry)) rep.entry.result.context) :=
  Quotient.mk (algebraicSetoid reader) (outputAttainment p G rep)

theorem actual_output_comparison_uses_same_native_receipt (rep : NativeRep G)
    (reader : OriginalReader p G rep.algebra
      (embedSite (programme p) rep.formation (resultSite rep.entry)) rep.entry.result.context) :
    toAlgebraic reader (actualSourceClass p G rep) = actualAlgebraicClass p G rep reader := rfl

/-- Only readers at ACTUAL output contexts are received. The original source
qualification of those readers is not synthesized by this port constructor. -/
def independentOutputPort
    (readers : (rep : NativeRep G) → OriginalReader p G rep.algebra
      (embedSite (programme p) rep.formation (resultSite rep.entry)) rep.entry.result.context) :
    AASC.SMWholeResidualClass.Port (NativeRep G) where
  Probe := Σ r, p.AD r
  Answer := fun q => Reply p q.1 q.2
  answerEq := fun q => replyEq p q.1 q.2
  read := fun rep q => (readers rep).read rep.outputRealized q.1 q.2

theorem actual_output_port_agrees_with_computed_source
    (readers : (rep : NativeRep G) → OriginalReader p G rep.algebra
      (embedSite (programme p) rep.formation (resultSite rep.entry)) rep.entry.result.context)
    (rep : NativeRep G) (r : LedgerRole) (q : p.AD r) :
    (sourceWitnessPort p G).reply rep ⟨r,q⟩ = (independentOutputPort p G readers).reply rep ⟨r,q⟩ :=
  Quotient.sound ((readers rep).preserves
    rep.entry.result.response rep.outputRealized rep.outputRealization r q)

def readerAt (f : Formation y)
    (readers : (a : G.Algebra) → (i : ParticleIndex k f) →
      OriginalReader p G a (embedSite (programme p) f (inputSite (programme p f) i)) (actualOrigin i)) :
    ReaderAt G f (output p f) where
  read := fun a i v r q => (readers a i).read v r q
  preserves := fun a i e v h r q => (readers a i).preserves e v h r q

theorem actual_input_reader_is_original_WV (f : Formation y)
    (readers : (a : G.Algebra) → (i : ParticleIndex k f) →
      OriginalReader p G a (embedSite (programme p) f (inputSite (programme p f) i)) (actualOrigin i))
    (a : G.Algebra) (i : ParticleIndex k f)
    (v : G.V a (embedSite (programme p) f (inputSite (programme p f) i)))
    (r : LedgerRole) (q : p.AD r) :
    (readerAt p G f readers).read a i v r q = (readers a i).read v r q := rfl

end AASC.SMContextAlgebraicReader
