import SSMOriginalPreparedSource

/-! SR4 Th20.1 / PSM6 Th11.1, ratio-specific original residual readout.
The original E-only programme P is fixed BEFORE the whole residual object and
qualification. Its original raw RedCh port is the actual RedCh slot, not an
external callback on an arbitrary opaque slot. Original probe/domain/closure,
query/extraction incidence and remaining complete source data are inputs under
the original A6/PSM6 hypotheses. No NF comparison, status or survival is a field.
The NF readout and its raw comparison are DERIVED. Full collapse means agreement
over this original complete admitted family; a single equality is only local.
No classifier, selector, unconditional port existence, whole Kres/SR4/root. -/
namespace AASC.SMResidualRatio
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment AASC.SMAbelianAction
  AASC.SMAuthoritativeRatio AASC.SMPreparedSource
set_option autoImplicit false
variable {I : Type} {D : I} {y : OriginalYD I D}

/-- Actual original E operations, independent of native residual/qualification.
Every application retains its actual admitted domain; no positive test selects it. -/
structure OriginalProgramme (d : OriginalPreparation y) where
  Probe : Type
  admission : Probe → Type
  outputIndex : Probe → ParticleIndex d.particles d.formation
  Domain : (k : Probe) → (i j : ParticleIndex d.particles d.formation) →
    d.responses.E i → d.responses.E j → Type
  operation : (k : Probe) → (i j : ParticleIndex d.particles d.formation) →
    (e : d.responses.E i) → (f : d.responses.E j) → Domain k i j e f →
    d.responses.E (outputIndex k)
  Change : (k : Probe) → (i j i' j' : ParticleIndex d.particles d.formation) →
    (e : d.responses.E i) → (f : d.responses.E j) →
    (e' : d.responses.E i') → (f' : d.responses.E j') →
    Domain k i j e f → Domain k i' j' e' f' → Type

variable {d : OriginalPreparation y}
structure OriginalApplication (P : OriginalProgramme d) (k : P.Probe) where
  i : ParticleIndex d.particles d.formation
  j : ParticleIndex d.particles d.formation
  left : d.responses.E i
  right : d.responses.E j
  admission : P.admission k
  domain : P.Domain k i j left right

def originalOutput {P : OriginalProgramme d} {k : P.Probe} (a : OriginalApplication P k) :=
  P.operation k a.i a.j a.left a.right a.domain

structure OriginalVariation (P : OriginalProgramme d) where
  probe : P.Probe
  actual : OriginalApplication P probe
  varied : OriginalApplication P probe
  change : P.Change probe actual.i actual.j varied.i varied.j
    actual.left actual.right varied.left varied.right actual.domain varied.domain

/-- Fixed original source signature. Probe is the ORIGINAL complete admitted
residual comparison family for the exact source variation at x, including its
original domain/support receipts. It is not a freely truncated successful list.
Remaining retains all other original RedCh data/operations/statuses. Completeness
and source interpretation are received upstream, not proved by arbitrary Types. -/
structure OriginalRedChSignature (d : OriginalPreparation y) (P : OriginalProgramme d) where
  Probe : ResidualImage d.reduction → OriginalVariation P → Type
  Answer : (x : ResidualImage d.reduction) → (w : OriginalVariation P) → Probe x w → Type
  answerEq : (x : ResidualImage d.reduction) → (w : OriginalVariation P) →
    (t : Probe x w) → Setoid (Answer x w t)
  Remaining : (r : OriginalRefinementData d.reduction d.schema) →
    (x : ResidualImage d.reduction) → r.Retained x → Type

/-- Whole original RedCh role object in its explicit native source presentation.
These are its RAW actual/varied charge-probe operations, not NF operations.
All remaining original fields stay whole. This specializes the source interface;
no conversion from an arbitrary old opaque RedCh carrier is claimed. -/
structure OriginalRedCh {P : OriginalProgramme d} (R : OriginalRedChSignature d P)
    (r : OriginalRefinementData d.reduction d.schema)
    (x : ResidualImage d.reduction) (h : r.Retained x) where
  remaining : R.Remaining r x h
  actualQuery : (w : OriginalVariation P) → R.Probe x w → d.reduction.ChargeQuery
  variedQuery : (w : OriginalVariation P) → R.Probe x w → d.reduction.ChargeQuery
  actualExtract : (w : OriginalVariation P) → (t : R.Probe x w) →
    d.reduction.ChargeAnswer (actualQuery w t) → R.Answer x w t
  variedExtract : (w : OriginalVariation P) → (t : R.Probe x w) →
    d.reduction.ChargeAnswer (variedQuery w t) → R.Answer x w t
  actualRespects : ∀ w t a b, (d.reduction.chargeEq (actualQuery w t)).r a b →
    (R.answerEq x w t).r (actualExtract w t a) (actualExtract w t b)
  variedRespects : ∀ w t a b, (d.reduction.chargeEq (variedQuery w t)).r a b →
    (R.answerEq x w t).r (variedExtract w t a) (variedExtract w t b)

/-- The other full original source slots. No existing RedCh value is replaced
postqualification; the actual source type is installed before V and C exist. -/
structure OtherResidualCarriers (d : OriginalPreparation y) (Z : Type) where
  Unbr : ResidualImage d.reduction → Type
  RedRep : (r : OriginalRefinementData d.reduction d.schema) →
    (x : ResidualImage d.reduction) → r.Retained x → Type
  ResAnom : Z → ResidualImage d.reduction → Type

def sourceCarriers {P : OriginalProgramme d} {Z : Type}
    (R : OriginalRedChSignature d P) (o : OtherResidualCarriers d Z) :
    OriginalResidualCarriers d Z where
  Unbr := o.Unbr
  RedRep := o.RedRep
  RedCh := OriginalRedCh R
  ResAnom := o.ResAnom

variable {P : OriginalProgramme d} {Z : Type} {R : OriginalRedChSignature d P}
  {o : OtherResidualCarriers d Z}
  {V : OriginalFullV d Z (sourceCarriers R o)}
  {a : OriginalModuleInputs (source d)} {c : OriginalCoreInputs (modules V a)}

/-- Original licensed native half of that SAME source programme. Per-application
PSM3 realization/retention/product receipts remain those of565, not total laws. -/
structure OriginalNativeProgramme (V : OriginalFullV d Z (sourceCarriers R o))
    (a : OriginalModuleInputs (source d)) (c : OriginalCoreInputs (modules V a)) where
  Domain : (k : P.Probe) → (i j : ParticleIndex d.particles d.formation) →
    (modules V a).V c.A.val i → (modules V a).V c.A.val j → Type
  operation : (k : P.Probe) → (i j : ParticleIndex d.particles d.formation) →
    (v : (modules V a).V c.A.val i) → (w : (modules V a).V c.A.val j) →
    Domain k i j v w → (modules V a).V c.A.val (P.outputIndex k)

def programme (n : OriginalNativeProgramme V a c) : SourceRatioProgramme (core V a c) where
  Probe := P.Probe
  originalAdmission := P.admission
  outputIndex := P.outputIndex
  SourceDomain := P.Domain
  sourceOperation := P.operation
  NativeDomain := n.Domain
  nativeOperation := n.operation
  SourceRelativeChange := P.Change

variable {n : OriginalNativeProgramme V a c}

def forgetApplication {k : P.Probe} (u : SourceApplication (programme n) k) :
    OriginalApplication P k :=
  ⟨u.i,u.j,u.original.left.original,u.original.right.original,u.original.admission,u.original.sourceDomain⟩

def forgetVariation (w : OriginalRatioWitness (programme n)) : OriginalVariation P :=
  ⟨w.probe,forgetApplication w.actual,forgetApplication w.varied,w.variation⟩

theorem forgotten_application_output_is_original_computation {k : P.Probe}
    (u : SourceApplication (programme n) k) : originalOutput (forgetApplication u) = sourceOutput u := rfl

variable {g : OriginalQualifications (modules V a)}
  {rest : OriginalChargeRest (modules V a).chargeSite}

/-- Exact original token: both entire inner applications and variation remain
attached. They are NOT replaced by representatives of outer charge classes. -/
def sourceVariationOf (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) := forgetVariation u.witnessed.val

def ResidualProbe (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) := R.Probe (candidate d).val (sourceVariationOf q u)

def actualDecode {r : OriginalRefinementData d.reduction d.schema}
    {x : ResidualImage d.reduction} {h : r.Retained x}
    (s : OriginalRedCh R r x h) (w : OriginalVariation P) (t : R.Probe x w) :
    Quotient (d.reduction.chargeEq (s.actualQuery w t)) → Quotient (R.answerEq x w t) :=
  Quotient.lift (fun b => Quotient.mk (R.answerEq x w t) (s.actualExtract w t b))
    (fun b e eq => Quotient.sound (s.actualRespects w t b e eq))

def variedDecode {r : OriginalRefinementData d.reduction d.schema}
    {x : ResidualImage d.reduction} {h : r.Retained x}
    (s : OriginalRedCh R r x h) (w : OriginalVariation P) (t : R.Probe x w) :
    Quotient (d.reduction.chargeEq (s.variedQuery w t)) → Quotient (R.answerEq x w t) :=
  Quotient.lift (fun b => Quotient.mk (R.answerEq x w t) (s.variedExtract w t b))
    (fun b e eq => Quotient.sound (s.variedRespects w t b e eq))

/-- Source raw reduced replies are computed from the SAME RedCh operations and
actual retained residual charge class. No raw representative is selected. -/
def rawActual (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) (t : ResidualProbe q u) :=
  actualDecode V.redCh (sourceVariationOf q u) t
    (chargeReadClass d.reduction (V.redCh.actualQuery (sourceVariationOf q u) t) (candidate d).val.1.charge)

def rawVaried (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) (t : ResidualProbe q u) :=
  variedDecode V.redCh (sourceVariationOf q u) t
    (chargeReadClass d.reduction (V.redCh.variedQuery (sourceVariationOf q u) t) (candidate d).val.1.charge)

/-- Native residual replies actively consume the original RedCh slot of THIS
qualified point, together with its own computed NF. No new C/V or NF bridge. -/
def nativeActual (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) (t : ResidualProbe q u) :=
  actualDecode (receivePoint q).parent.val.V.redCh (sourceVariationOf q u) t
    (normalChargeReply d ((receivePoint q).parent.val.V.redCh.actualQuery (sourceVariationOf q u) t)
      (nfProjection (receivePoint q).parent.val.V))

def nativeVaried (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) (t : ResidualProbe q u) :=
  variedDecode (receivePoint q).parent.val.V.redCh (sourceVariationOf q u) t
    (normalChargeReply d ((receivePoint q).parent.val.V.redCh.variedQuery (sourceVariationOf q u) t)
      (nfProjection (receivePoint q).parent.val.V))

theorem native_actual_is_original_raw_reply (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) (t : ResidualProbe q u) : nativeActual q u t = rawActual q u t := by
  change actualDecode V.redCh (sourceVariationOf q u) t
      (normalChargeReply d (V.redCh.actualQuery (sourceVariationOf q u) t) (residual d)) = _
  exact congrArg (actualDecode V.redCh (sourceVariationOf q u) t)
    (d.refinement.chargeReadback (candidate d).val (candidate d).property
      (V.redCh.actualQuery (sourceVariationOf q u) t))

theorem native_varied_is_original_raw_reply (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) (t : ResidualProbe q u) : nativeVaried q u t = rawVaried q u t := by
  change variedDecode V.redCh (sourceVariationOf q u) t
      (normalChargeReply d (V.redCh.variedQuery (sourceVariationOf q u) t) (residual d)) = _
  exact congrArg (variedDecode V.redCh (sourceVariationOf q u) t)
    (d.refinement.chargeReadback (candidate d).val (candidate d).property
      (V.redCh.variedQuery (sourceVariationOf q u) t))

/-- Full original admitted comparison family. Neither status is assumed or
selected, and no total classifier is claimed. A witness keeps its actual probe. -/
def RawDistinction (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) := {t : ResidualProbe q u // rawActual q u t ≠ rawVaried q u t}

def NativeDistinction (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) := {t : ResidualProbe q u // nativeActual q u t ≠ nativeVaried q u t}

def RawCollapse (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) : Prop := ∀ t : ResidualProbe q u, rawActual q u t = rawVaried q u t

def NativeCollapse (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) : Prop := ∀ t : ResidualProbe q u, nativeActual q u t = nativeVaried q u t

def receiveDistinction (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) (w : RawDistinction q u) : NativeDistinction q u :=
  ⟨w.1,by simpa only [native_actual_is_original_raw_reply q u w.1,
    native_varied_is_original_raw_reply q u w.1] using w.2⟩

def recoverDistinction (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) (w : NativeDistinction q u) : RawDistinction q u :=
  ⟨w.1,by simpa only [native_actual_is_original_raw_reply q u w.1,
    native_varied_is_original_raw_reply q u w.1] using w.2⟩

theorem residual_distinction_iff_original_raw_distinction
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q)) :
    Nonempty (NativeDistinction q u) ↔ Nonempty (RawDistinction q u) :=
  ⟨fun ⟨w⟩ => ⟨recoverDistinction q u w⟩,fun ⟨w⟩ => ⟨receiveDistinction q u w⟩⟩

theorem residual_collapse_iff_all_original_raw_probes_agree
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q)) :
    NativeCollapse q u ↔ RawCollapse q u := by
  unfold NativeCollapse RawCollapse
  simp only [native_actual_is_original_raw_reply,native_varied_is_original_raw_reply]

theorem received_distinguishing_probe_is_exact_original_probe
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q))
    (w : RawDistinction q u) : (receiveDistinction q u w).1 = w.1 := rfl

theorem native_distinction_excludes_full_collapse
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q))
    (w : NativeDistinction q u) : ¬ NativeCollapse q u := fun h => w.2 (h w.1)

theorem source_variation_retains_original_inner_operands
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q)) :
    (sourceVariationOf q u).actual.left = u.witnessed.val.actual.original.left.original ∧
    (sourceVariationOf q u).actual.right = u.witnessed.val.actual.original.right.original ∧
    (sourceVariationOf q u).varied.left = u.witnessed.val.varied.original.left.original ∧
    (sourceVariationOf q u).varied.right = u.witnessed.val.varied.original.right.original := ⟨rfl,rfl,rfl,rfl⟩

theorem original_probe_family_is_not_filtered_by_status
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q)) :
    ResidualProbe q u = R.Probe (candidate d).val (forgetVariation u.witnessed.val) := rfl

theorem qualified_point_retains_whole_original_RedCh
    (q : OriginalSourceQualification g rest (programme n)) :
    (receivePoint q).parent.val.V.redCh = V.redCh := rfl

def ratioResidualReadout (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) :=
  (u,(receivePoint q).parent.val.V,sourceVariationOf q u,
    fun t : ResidualProbe q u => (nativeActual q u t,nativeVaried q u t))

theorem readout_retains_same_authoritative_token_and_full_V
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q)) :
    (ratioResidualReadout q u).1 = u ∧ (ratioResidualReadout q u).2.1 = V := ⟨rfl,rfl⟩

end AASC.SMResidualRatio
