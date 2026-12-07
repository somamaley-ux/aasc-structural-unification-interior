import SSMContextAlgebraicReader

/-! Same-source relational transition -> contextual response action (CSP-R Lem2.3).
Original licensed functional rho, actual same-g native graph-domain reception
and pointwise Eq3 post-witness law are received. The native ActG graph stays
relational: no raw native output evaluator or representative selector is received
or constructed. We construct its canonical partial RESPONSE value, prove its
graph equals the native receipt image, and construct contextual quotient descent.
Original before/status replies remain whole. Absent domain is not a classified
failure or zero. Operation-specific diagnostics, full target coverage, RedRep,
Mraw and physical authority remain open. The completed one-use target is not
identified with the narrower618 kernel. -/
namespace AASC.SMContextActionDescent
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMContextAlgebraicReader
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R) (G : NativeFamily (programme p))

/-- Partial VALUE with no decidability or outcome selector. -/
structure PartialReply (B : Type) where
  domain : Prop
  value : domain → B

abbrev ResponseRecord := (r : LedgerRole) → (q : p.AD r) → Quotient (replyEq p r q)

def sourceRecord (s : SourceFrame R) : ResponseRecord p :=
  fun r q => Quotient.mk (replyEq p r q) (read p s r q)

variable {f0 f1 : Formation y} (i : ParticleIndex k f0) (j : ParticleIndex k f1)
  (a : G.Algebra)

def transitionCall (g : A1SourceArrow y.a1 (localDomain i) (localDomain j)
    (f0.2.presentation i.1) (f1.2.presentation j.1)) :
    Call R.OriginalTest (localDomain i) (localParticle i) (actualOrigin i)
      (localDomain j) (localParticle j) :=
  .transition (f0.2.presentation i.1) (f1.2.presentation j.1) g

variable (outReader : OriginalReader p G a
  (embedSite (programme p) f1 (inputSite (programme p f1) j)) (actualOrigin j))

/-- Original licensed rho use with SAME-g native graph reception. The original
rho evaluator, domain law and pointwise Eq3 law are received, never a finished
quotient action or response-congruence certificate. No raw native evaluator or
literal output-alpha is required. Physical authority is not proved by this type. -/
structure TransitionData (g : A1SourceArrow y.a1 (localDomain i) (localDomain j)
    (f0.2.presentation i.1) (f1.2.presentation j.1)) where
  rhoDomain : G.V a (embedSite (programme p) f0 (inputSite (programme p f0) i)) → Prop
  rho : (v : G.V a (embedSite (programme p) f0 (inputSite (programme p f0) i))) →
    rhoDomain v → G.V a (embedSite (programme p) f1 (inputSite (programme p f1) j))
  domainComparison : ∀ e v,
    G.alpha a (embedSite (programme p) f0 (inputSite (programme p f0) i)) e v →
    (rhoDomain v ↔ Nonempty (Σ eout : NativeE R j, actionGraph R (transitionCall i j g) e eout))
  postWitness : ∀ e v,
    G.alpha a (embedSite (programme p) f0 (inputSite (programme p f0) i)) e v →
    ∀ hv eout, actionGraph R (transitionCall i j g) e eout → ∀ r q,
      (replyEq p r q).r (read p (inputFrame R j eout) r q) (outReader.read (rho v hv) r q)

variable {i j a outReader}
  {g : A1SourceArrow y.a1 (localDomain i) (localDomain j)
    (f0.2.presentation i.1) (f1.2.presentation j.1)}
  (op : TransitionData p G i j a outReader g)

abbrev Input := Attainment p G a
  (embedSite (programme p) f0 (inputSite (programme p f0) i)) (actualOrigin i)

variable {p G}

/-- Complete original SAME-call native graph, not a selected native output. -/
abbrev NativeReceipt (e : NativeE R i) (eout : NativeE R j) :=
  actionGraph R (transitionCall i j g) e eout

/-- Response-valued action computed from the ORIGINAL licensed rho. -/
def postResponse (x : Input p G (i := i) (a := a)) : PartialReply (ResponseRecord p) where
  domain := op.rhoDomain x.realized
  value := fun h r q => Quotient.mk (replyEq p r q) (outReader.read (op.rho x.realized h) r q)

theorem original_native_readback (x : Input p G (i := i) (a := a))
    (hv : op.rhoDomain x.realized) (eout : NativeE R j)
    (w : NativeReceipt (i := i) (j := j) (g := g) x.source eout) :
    sourceRecord p (inputFrame R j eout) = (postResponse op x).value hv :=
  funext (fun r => funext (fun q => Quotient.sound (op.postWitness _ _ x.witness hv eout w r q)))

theorem response_graph_is_exact_original_native_image (x : Input p G (i := i) (a := a))
    (record : ResponseRecord p) :
    (∃ h : op.rhoDomain x.realized, (postResponse op x).value h = record) ↔
    Nonempty (Σ eout : NativeE R j,
      NativeReceipt (i := i) (j := j) (g := g) x.source eout ×
        PLift (sourceRecord p (inputFrame R j eout) = record)) := by
  constructor
  · rintro ⟨hv,heq⟩
    obtain ⟨eout,w⟩ := (op.domainComparison _ _ x.witness).mp hv
    exact ⟨eout,w,⟨(original_native_readback op x hv eout w).trans heq⟩⟩
  · rintro ⟨eout,w,heq⟩
    have hv := (op.domainComparison _ _ x.witness).mpr ⟨eout,w⟩
    exact ⟨hv,(original_native_readback op x hv eout w).symm.trans heq.down⟩

include op in
theorem original_native_results_have_same_response (x : Input p G (i := i) (a := a))
    (eout eout' : NativeE R j)
    (w : NativeReceipt (i := i) (j := j) (g := g) x.source eout)
    (w' : NativeReceipt (i := i) (j := j) (g := g) x.source eout') :
    sourceRecord p (inputFrame R j eout) = sourceRecord p (inputFrame R j eout') := by
  have hv := (op.domainComparison _ _ x.witness).mpr ⟨eout,w⟩
  exact (original_native_readback op x hv eout w).trans (original_native_readback op x hv eout' w').symm

variable (inReader : OriginalReader p G a
  (embedSite (programme p) f0 (inputSite (programme p f0) i)) (actualOrigin i))

def nativeContext (x : Input p G (i := i) (a := a)) : ResponseRecord p × PartialReply (ResponseRecord p) :=
  ⟨sourceRecord p (inputFrame R i x.source),postResponse op x⟩

def algebraicContext (x : Input p G (i := i) (a := a)) : ResponseRecord p × PartialReply (ResponseRecord p) :=
  ⟨fun r q => Quotient.mk (replyEq p r q) (inReader.read x.realized r q),postResponse op x⟩

theorem paired_context_records_equal (x : Input p G (i := i) (a := a)) :
    nativeContext op x = algebraicContext op inReader x := by
  apply Prod.ext
  · exact funext (fun r => funext (fun q => Quotient.sound (inReader.preserves _ _ x.witness r q)))
  · rfl

def nativeContextSetoid : Setoid (Input p G (i := i) (a := a)) where
  r := fun x z => nativeContext op x = nativeContext op z
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩

def algebraicContextSetoid : Setoid (Input p G (i := i) (a := a)) where
  r := fun x z => algebraicContext op inReader x = algebraicContext op inReader z
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩

theorem context_kernel_equivalence (x z : Input p G (i := i) (a := a)) :
    (nativeContextSetoid op).r x z ↔ (algebraicContextSetoid op inReader).r x z := by
  change nativeContext op x = nativeContext op z ↔ algebraicContext op inReader x = algebraicContext op inReader z
  rw [paired_context_records_equal op inReader x,paired_context_records_equal op inReader z]

def toAlgebraicContext : Quotient (nativeContextSetoid op) → Quotient (algebraicContextSetoid op inReader) :=
  Quotient.map id (fun x z h => (context_kernel_equivalence op inReader x z).mp h)

def toNativeContext : Quotient (algebraicContextSetoid op inReader) → Quotient (nativeContextSetoid op) :=
  Quotient.map id (fun x z h => (context_kernel_equivalence op inReader x z).mpr h)

theorem context_native_roundtrip (x : Quotient (nativeContextSetoid op)) :
    toNativeContext op inReader (toAlgebraicContext op inReader x) = x := by
  induction x using Quotient.inductionOn with | h x => rfl

theorem context_algebraic_roundtrip (x : Quotient (algebraicContextSetoid op inReader)) :
    toAlgebraicContext op inReader (toNativeContext op inReader x) = x := by
  induction x using Quotient.inductionOn with | h x => rfl

def contextEquiv : Quotient (nativeContextSetoid op) ≃ Quotient (algebraicContextSetoid op inReader) where
  toFun := toAlgebraicContext op inReader
  invFun := toNativeContext op inReader
  left_inv := context_native_roundtrip op inReader
  right_inv := context_algebraic_roundtrip op inReader

/-- Partial native RESPONSE action derived from the original licensed rho and
proved native-graph image; no raw native result is selected. -/
def descendedNative : Quotient (nativeContextSetoid op) → PartialReply (ResponseRecord p) :=
  Quotient.lift (postResponse op) (fun _ _ h => congrArg Prod.snd h)

def descendedAlgebraic : Quotient (algebraicContextSetoid op inReader) → PartialReply (ResponseRecord p) :=
  Quotient.lift (postResponse op) (fun _ _ h => congrArg Prod.snd h)

theorem descended_action_intertwines (x : Quotient (nativeContextSetoid op)) :
    descendedNative op x = descendedAlgebraic op inReader (toAlgebraicContext op inReader x) := by
  induction x using Quotient.inductionOn with
  | h x => exact congrArg Prod.snd (paired_context_records_equal op inReader x)

theorem native_domain_is_exact_original (x : Input p G (i := i) (a := a)) :
    (descendedNative op (Quotient.mk _ x)).domain ↔
      Nonempty (Σ eout : NativeE R j, NativeReceipt (i := i) (j := j) (g := g) x.source eout) :=
  op.domainComparison _ _ x.witness

theorem native_readback_is_actual_source (x : Input p G (i := i) (a := a))
    (hv : op.rhoDomain x.realized) (eout : NativeE R j)
    (w : NativeReceipt (i := i) (j := j) (g := g) x.source eout)
    (r : LedgerRole) (q : p.AD r) :
    (descendedNative op (Quotient.mk _ x)).value hv r q =
      Quotient.mk (replyEq p r q) (read p (inputFrame R j eout) r q) :=
  (congrArg (fun z : ResponseRecord p => z r q) (original_native_readback op x hv eout w)).symm

theorem completed_domain_agrees (x : Quotient (nativeContextSetoid op)) :
    (descendedNative op x).domain ↔
      (descendedAlgebraic op inReader (toAlgebraicContext op inReader x)).domain :=
  Iff.of_eq (congrArg PartialReply.domain (descended_action_intertwines op inReader x))

/-- Restriction to the narrower618 record, not an inverse or completeness claim. -/
def forgetBefore : Quotient (nativeContextSetoid op) →
    Quotient (AASC.SMContextAlgebraicReader.sourceSetoid (p := p) (G := G)
      (a := a) (site := embedSite (programme p) f0 (inputSite (programme p f0) i)) (ctx := actualOrigin i)) :=
  Quotient.map id (fun _ _ h r q => Quotient.exact
    (congrArg (fun z : ResponseRecord p × PartialReply (ResponseRecord p) => z.1 r q) h))

theorem restriction_keeps_every_before_reply (x : Input p G (i := i) (a := a))
    (r : LedgerRole) (q : p.AD r) :
    sourceReadClass r q (forgetBefore op (Quotient.mk _ x)) =
      Quotient.mk (replyEq p r q) (read p (inputFrame R i x.source) r q) := rfl

end AASC.SMContextActionDescent
