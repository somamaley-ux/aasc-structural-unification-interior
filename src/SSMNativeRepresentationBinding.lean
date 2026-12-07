import SSMResidualSourceAttachment

/-! Original PSM6 representation-reader binding on a FRESH source-owned schema.
The supplied Protocol is the original residual representation-response family;
its physical authority/full-family meaning is an ORIGINAL conditional input.
The actual residual component is reducedDatum.representation of616's native
reduction. NativeRep.entry is NOT asserted to execute the A6 vacuum reduction.
Real original before ports are retained, never replaced by Empty or invented
pre/post matching. The literal representation query computes617 reply classes.
Native reply fidelity then follows by query inclusion, not a new bridge field.
Normal forms below are FIXED original classified-context fibres, not a global
classification of original representation objects. The intrinsic key is a sort
index; no raw context/history identity probe or quotient preimage is constructed.
Fresh reduction laws are required; old-w qualification is not transferred.
PSM3 WV comparison is pointwise at actual output alpha and is reply-only:
620 request-availability equality, full rho/actions, global RedRep/Mraw/root
and physical authority do not follow from these constructions. -/
namespace AASC.SMNativeRepresentationBinding
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMContextAlgebraicReader
set_option autoImplicit false
set_option maxHeartbeats 1500000

inductive ResidualQuery (B N : LedgerRole → Type) : LedgerRole → Type where
  | original (r : LedgerRole) (q : B r) : ResidualQuery B N r
  | representation (r : LedgerRole) (q : N r) : ResidualQuery B N .representation

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R) (G : NativeFamily (programme p))

abbrev ReplyClass (r : LedgerRole) (q : p.AD r) := Quotient (replyEq p r q)

def sourceRepRead (rep : NativeRep G) (r : LedgerRole) (q : p.AD r) : ReplyClass p r q :=
  Quotient.mk (replyEq p r q) (outputRead p G rep r q)

/-- Real ORIGINAL pre-query domains/readers, if provided at this target.
No after-reader, normalization, final square, qualification or kernel is a field.
Their original physical-source interpretation is received, not certified by type. -/
structure OriginalBeforePorts where
  Domain : Formation y → (r : LedgerRole) → p.AD r → Type
  read : (f : Formation y) → (r : LedgerRole) → (q : p.AD r) → Domain f r q → ReplyClass p r q

/-- The original intrinsic classified-context fibre, WITHOUT response/history. -/
abbrev ContextKey (k : OriginalParticleInputs y) :=
  Σ U : y.roles.Domain, Σ pi : k.ParticleClass U, ClassifiedContext k U pi

def outputContext (rep : NativeRep G) : ContextKey k :=
  let frame := outputFrame p G rep
  ⟨frame.region,frame.particle,frame.context⟩

variable {b : BaselineTypes y} {s : VacuumSchema y b} {v : VacuumContext s}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  (n : SourceInputs G b s v assemble) (base : ResidualSchema (reduction G n))
  (before : OriginalBeforePorts p)

abbrev P := reduction G n

/-- Constructed BEFORE quotient formation. The source branch is unchanged;
the representation branch is the actual residual native component/617 reader.
The received before ports stay verbatim. No old admission is asserted here. -/
def freshSchema : ResidualSchema (P p G n) where
  Query := ResidualQuery base.Query p.AD
  Answer := fun _ q => match q with
    | .original r q => base.Answer r q
    | .representation r q => ReplyClass p r q
  answerEq := fun _ q => match q with
    | .original r q => base.answerEq r q
    | .representation r q => AASC.SMOriginalBoundaryAttachment.equalitySetoid (ReplyClass p r q)
  read := fun d _ q => match q with
    | .original r q => base.read d r q
    | .representation r q => sourceRepRead p G d.representation r q
  BeforeDomain := fun f _ q => match q with
    | .original r q => base.BeforeDomain f r q
    | .representation r q => before.Domain f r q
  beforeRead := fun f _ q => match q with
    | .original r q => base.beforeRead f r q
    | .representation r q => before.read f r q

theorem literal_representation_reader (x : ResidualDatum (P p G n))
    (r : LedgerRole) (q : p.AD r) :
    (freshSchema p G n base before).read x .representation (.representation r q) =
      (sourceWitnessPort p G).reply x.representation ⟨r,q⟩ := rfl

theorem original_before_domain_retained (f : Formation y) (r : LedgerRole) (q : p.AD r) :
    (freshSchema p G n base before).BeforeDomain f .representation (.representation r q) =
      before.Domain f r q := rfl

theorem original_before_read_retained (f : Formation y) (r : LedgerRole) (q : p.AD r)
    (d : before.Domain f r q) :
    (freshSchema p G n base before).beforeRead f .representation (.representation r q) d =
      before.read f r q d := rfl

/-- This was the missing reader-fidelity leg: it is now a PROJECTION of the
literal ORIGINAL representation-query branch, not a supplied comparison law. -/
theorem representation_witness_fidelity (x z : ResidualDatum (P p G n))
    (h : ResidualStanding (P p G n) (freshSchema p G n base before) x z)
    (r : LedgerRole) (q : p.AD r) :
    sourceRepRead p G x.representation r q = sourceRepRead p G z.representation r q :=
  h .representation (.representation r q)

theorem original_branch_fidelity (x z : ResidualDatum (P p G n))
    (h : ResidualStanding (P p G n) (freshSchema p G n base before) x z) :
    ResidualStanding (P p G n) base x z := fun r q => h r (.original r q)

variable (key : ContextKey k)

abbrev SourceFibre :=
  { x : ResidualImage (P p G n) // outputContext p G x.1.representation = key }

/-- Actual representation projection image, retaining its WHOLE source witness.
The context condition is intrinsic typing, not an additional observable. -/
structure RepresentationImage where
  value : NativeRep G
  source : ResidualImage (P p G n)
  represents : source.1.representation = value
  inContext : outputContext p G value = key

def representationImage (x : SourceFibre p G n key) : RepresentationImage p G n key :=
  ⟨x.val.1.representation,x.val,rfl,x.property⟩

theorem representation_image_retains_source_graph (x : SourceFibre p G n key) :
    (representationImage p G n key x).source.2.val = x.val.2.val := rfl

def representationSetoid : Setoid (RepresentationImage p G n key) where
  r := fun x z => ∀ r q, sourceRepRead p G x.value r q = sourceRepRead p G z.value r q
  iseqv := ⟨fun _ _ _ => rfl,fun h r q => (h r q).symm,fun h h' r q => (h r q).trans (h' r q)⟩

abbrev RepNF := Quotient (representationSetoid p G n key)

def normalizeRep (x : SourceFibre p G n key) : RepNF p G n key :=
  Quotient.mk (representationSetoid p G n key) (representationImage p G n key x)

def normalRepRead (r : LedgerRole) (q : p.AD r) : RepNF p G n key → ReplyClass p r q :=
  Quotient.lift (fun x => sourceRepRead p G x.value r q) (fun _ _ h => h r q)

theorem representation_readback (x : SourceFibre p G n key) (r : LedgerRole) (q : p.AD r) :
    normalRepRead p G n key r q (normalizeRep p G n key x) =
      sourceRepRead p G x.val.1.representation r q := rfl

theorem representation_normal_form_exact (x z : SourceFibre p G n key) :
    normalizeRep p G n key x = normalizeRep p G n key z ↔
      ∀ r q, sourceRepRead p G x.val.1.representation r q =
        sourceRepRead p G z.val.1.representation r q :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

def sourceSetoid : Setoid (SourceFibre p G n key) where
  r := fun x z => ResidualStanding (P p G n) (freshSchema p G n base before) x.val.1 z.val.1
  iseqv := ⟨fun x => (originalStandingSetoid (freshSchema p G n base before).answerEq
      (freshSchema p G n base before).read).refl x.val.1,
    fun h => (originalStandingSetoid (freshSchema p G n base before).answerEq
      (freshSchema p G n base before).read).symm h,
    fun h h' => (originalStandingSetoid (freshSchema p G n base before).answerEq
      (freshSchema p G n base before).read).trans h h'⟩

abbrev SourceNF := Quotient (sourceSetoid p G n base before key)

/-- Derived fixed-fibre residual-source -> representation projection.
No source/occurrence is recovered from RepNF, and no global NF is lifted to a fibre. -/
def sourceToRepresentation : SourceNF p G n base before key → RepNF p G n key :=
  Quotient.lift (normalizeRep p G n key) (fun x z h => Quotient.sound
    (fun r q => representation_witness_fidelity p G n base before x.val.1 z.val.1 h r q))

theorem source_projection_readback (x : SourceFibre p G n key) :
    sourceToRepresentation p G n base before key (Quotient.mk _ x) = normalizeRep p G n key x := rfl

theorem projected_reader_is_same_native_reply (x : SourceFibre p G n key)
    (r : LedgerRole) (q : p.AD r) :
    normalRepRead p G n key r q
      (sourceToRepresentation p G n base before key (Quotient.mk _ x)) =
      (sourceWitnessPort p G).reply x.val.1.representation ⟨r,q⟩ := rfl

/-- Forgetters only. Neither is a source reconstruction or inverse. -/
def forgetToFreshNormalForm : SourceNF p G n base before key →
    ResidualNormalForm (P p G n) (freshSchema p G n base before) :=
  Quotient.lift (fun x => normalizeResidual (P p G n) (freshSchema p G n base before) x.val)
    (fun _ _ h => (residual_normal_form_exact (P p G n) (freshSchema p G n base before) _ _).mpr h)

def forgetToOriginalNormalForm : SourceNF p G n base before key → ResidualNormalForm (P p G n) base :=
  Quotient.lift (fun x => normalizeResidual (P p G n) base x.val)
    (fun x z h => (residual_normal_form_exact (P p G n) base _ _).mpr
      (original_branch_fidelity p G n base before x.val.1 z.val.1 h))

theorem original_reader_retained (x : SourceFibre p G n key)
    (r : LedgerRole) (q : base.Query r) :
    residualRead (P p G n) base r q
      (forgetToOriginalNormalForm p G n base before key (Quotient.mk _ x)) =
      Quotient.mk (base.answerEq r q) (base.read x.val.1 r q) := rfl

/-- Fresh original A6 admission, not a transfer of628 old-w qualification. -/
theorem original_source_choice_representation_readback
    (physicalAdmission : OriginalAssemblyStanding y assemble)
    (laws : ReductionLaws (P p G n) (freshSchema p G n base before))
    (c : SourceChoiceChange (P p G n)) (r : LedgerRole) (q : p.AD r) :
    sourceRepRead p G (leftOccurrence c.probe).representation r q =
      sourceRepRead p G (rightOccurrence c.probe).representation r q :=
  representation_witness_fidelity p G n base before _ _
    (laws.quotientStable c.probe (physicalAdmission c.source)) r q

/-- Literal same-fibre witnesses are supplied where this fibre statement is used;
we do not claim an arbitrary lawful change keeps the context key literally fixed. -/
theorem original_same_fibre_choice_normal_form
    (physicalAdmission : OriginalAssemblyStanding y assemble)
    (laws : ReductionLaws (P p G n) (freshSchema p G n base before))
    (c : SourceChoiceChange (P p G n))
    (hl : outputContext p G (leftOccurrence c.probe).representation = key)
    (hr : outputContext p G (rightOccurrence c.probe).representation = key) :
    normalizeRep p G n key ⟨presentResidual (P p G n) (leftOccurrence c.probe),hl⟩ =
      normalizeRep p G n key ⟨presentResidual (P p G n) (rightOccurrence c.probe),hr⟩ :=
  (representation_normal_form_exact p G n key _ _).mpr
    (original_source_choice_representation_readback p G n base before physicalAdmission laws c)

/-- Original618 PSM3 WV law only at this ACTUAL output alpha. This proves
reply-class compatibility, not availability or whole-context action equality. -/
theorem actual_output_WV_readback (x : SourceFibre p G n key)
    (reader : OriginalReader p G x.val.1.representation.algebra
      (embedSite (programme p) x.val.1.representation.formation (resultSite x.val.1.representation.entry))
      x.val.1.representation.entry.result.context)
    (r : LedgerRole) (q : p.AD r) :
    normalRepRead p G n key r q (normalizeRep p G n key x) =
      Quotient.mk (replyEq p r q) (reader.read x.val.1.representation.outputRealized r q) :=
  Quotient.sound (reader.preserves x.val.1.representation.entry.result.response
    x.val.1.representation.outputRealized x.val.1.representation.outputRealization r q)

end AASC.SMNativeRepresentationBinding
