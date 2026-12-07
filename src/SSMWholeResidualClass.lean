import SSMOriginalCommonLatticeAdmission

/-! A conditional WHOLE residual-port class on one original source context.
This evaluates actual stored RedCh queries/extractors and whole primitive ports,
then constructs their joint quotient. The original port inventory, partial-domain,
status/failure and source authority remain ORIGINAL conditional data. Arbitrary
functions do not obtain physical authority by inhabiting Port. This is not yet
PSM6 whole-source completeness, original SR4 ~ch, Mraw, or qualification transfer.
The source context d/P/R/other is fixed; no arbitrary cross-programme map occurs.
No whole-class comparison, NF/full-output identity, or survival certificate is input.
-/
namespace AASC.SMWholeResidualClass
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMAbelianAction AASC.SMAuthoritativeRatio AASC.SMResidualRatio
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {d : OriginalPreparation y} {Z : Type} {P : OriginalProgramme d}
  {R : OriginalRedChSignature d P} {other : OtherResidualCarriers d Z}

/-- Original primitive whole-answer operation on a source-owned payload.
Probe/Answer must retain its original pre-use domain/status/authority inventory;
no result selector, finished equivalence or exactness law is a field. -/
structure Port (Input : Type) where
  Probe : Type
  Answer : Probe → Type
  answerEq : (q : Probe) → Setoid (Answer q)
  read : Input → (q : Probe) → Answer q

def Port.reply {Input : Type} (port : Port Input) (x : Input) (q : port.Probe) :=
  Quotient.mk (port.answerEq q) (port.read x q)

/-- The previously opaque whole slots, at their actual dependent source types.
The joint sourceZ/ResAnom input preserves the original dependency on sourceZ.
These original operations are not claimed constructed or physically licensed here.
Actual RedCh query/extractor operations below come from V itself, NOT this record. -/
structure Ports (R : OriginalRedChSignature d P) (other : OtherResidualCarriers d Z) where
  sourceZ : Port Z
  unbr : Port (other.Unbr (candidate d).val)
  redRep : Port (other.RedRep d.refinement (candidate d).val (candidate d).property)
  remaining : Port (R.Remaining d.refinement (candidate d).val (candidate d).property)
  resAnom : Port (Σ z : Z, other.ResAnom z (candidate d).val)

/-- All supplied original whole ports plus the actual A6/PSM6 and complete RedCh
variation/probe families. No success filtering or finite selected sample. -/
inductive Query (ports : Ports R other) where
  | normalForm
  | vacuumSource (t : OriginalFiniteTest y) (r : VacuumRole) (q : d.vacuumSchema.Query t r)
  | vacuum (t : OriginalFiniteTest y) (r : VacuumRole) (q : d.vacuumSchema.Query t r)
  | residual (r : LedgerRole) (q : d.schema.Query r)
  | charge (q : d.reduction.ChargeQuery)
  | representation (q : d.refinement.RepProbe)
  | lie (q : d.refinement.LieProbe)
  | anomaly (q : RefinedAnomalyProbe d.reduction d.schema d.refinement)
  | sourceZ (q : ports.sourceZ.Probe)
  | unbr (q : ports.unbr.Probe)
  | redRep (q : ports.redRep.Probe)
  | remaining (q : ports.remaining.Probe)
  | resAnom (q : ports.resAnom.Probe)
  | actual (w : OriginalVariation P) (q : R.Probe (candidate d).val w)
  | varied (w : OriginalVariation P) (q : R.Probe (candidate d).val w)

def Answer (ports : Ports R other) : Query ports → Type
  | .normalForm => RefinedNormalForm d.reduction d.schema d.refinement
  | .vacuumSource t r q => Quotient (d.vacuumSchema.answerEq t r q)
  | .vacuum t r q => Quotient (d.vacuumSchema.answerEq t r q)
  | .residual r q => Quotient (d.schema.answerEq r q)
  | .charge q => Quotient (d.reduction.chargeEq q)
  | .representation q => Quotient (d.refinement.repEq q)
  | .lie q => Quotient (d.refinement.lieEq q)
  | .anomaly _ => Quotient d.refinement.anomalyEq
  | .sourceZ q => Quotient (ports.sourceZ.answerEq q)
  | .unbr q => Quotient (ports.unbr.answerEq q)
  | .redRep q => Quotient (ports.redRep.answerEq q)
  | .remaining q => Quotient (ports.remaining.answerEq q)
  | .resAnom q => Quotient (ports.resAnom.answerEq q)
  | .actual w q => Quotient (R.answerEq (candidate d).val w q)
  | .varied w q => Quotient (R.answerEq (candidate d).val w q)

/-- Execute the stored source query and extraction on its SAME reduced charge.
No RedCh is replaced by NF and no raw charge representative is chosen. -/
def actualReply (V : OriginalFullV d Z (sourceCarriers R other))
    (w : OriginalVariation P) (q : R.Probe (candidate d).val w) :=
  actualDecode V.redCh w q
    (chargeReadClass d.reduction (V.redCh.actualQuery w q) (candidate d).val.1.charge)

def variedReply (V : OriginalFullV d Z (sourceCarriers R other))
    (w : OriginalVariation P) (q : R.Probe (candidate d).val w) :=
  variedDecode V.redCh w q
    (chargeReadClass d.reduction (V.redCh.variedQuery w q) (candidate d).val.1.charge)

/-- The evaluator is a construction from actual operations and source values.
The independent whole slots are inspected, unlike nfProjection alone. -/
def evaluate (ports : Ports R other) (V : OriginalFullV d Z (sourceCarriers R other)) :
    (q : Query ports) → Answer ports q
  | .normalForm => nfProjection V
  | .vacuumSource t r q => Quotient.mk (d.vacuumSchema.answerEq t r q)
      (d.vacuumSchema.sourceRead t r q)
  | .vacuum t r q => Quotient.mk (d.vacuumSchema.answerEq t r q)
      (d.vacuumSchema.vacuumRead d.vacuum.profile t r q)
  | .residual r q => Quotient.mk (d.schema.answerEq r q)
      (d.schema.read (candidate d).val.1 r q)
  | .charge q => chargeReadClass d.reduction q (candidate d).val.1.charge
  | .representation q => Quotient.mk (d.refinement.repEq q)
      (d.refinement.sourceRepRead (candidate d).val.1.representation q)
  | .lie q => Quotient.mk (d.refinement.lieEq q)
      (d.refinement.sourceLieRead (candidate d).val.1 q)
  | .anomaly q => Quotient.mk d.refinement.anomalyEq
      (d.refinement.anomalyCoordinate q.source q.coordinateDomain)
  | .sourceZ q => ports.sourceZ.reply V.sourceZ q
  | .unbr q => ports.unbr.reply V.unbr q
  | .redRep q => ports.redRep.reply V.redRep q
  | .remaining q => ports.remaining.reply V.redCh.remaining q
  | .resAnom q => ports.resAnom.reply ⟨V.sourceZ,V.resAnom⟩ q
  | .actual w q => actualReply V w q
  | .varied w q => variedReply V w q

def declaredSetoid (ports : Ports R other) :
    Setoid (OriginalFullV d Z (sourceCarriers R other)) where
  r V W := ∀ q, evaluate ports V q = evaluate ports W q
  iseqv := ⟨fun _ _ => rfl,fun h q => (h q).symm,fun h k q => (h q).trans (k q)⟩

abbrev DeclaredClass (ports : Ports R other) := Quotient (declaredSetoid ports)

def classify (ports : Ports R other) (V : OriginalFullV d Z (sourceCarriers R other)) :
    DeclaredClass ports := Quotient.mk (declaredSetoid ports) V

def readClass (ports : Ports R other) (x : DeclaredClass ports) (q : Query ports) : Answer ports q :=
  Quotient.lift (fun V => evaluate ports V q)
    (fun V W (h : (declaredSetoid ports).r V W) => h q) x

theorem constructed_class_recovers_every_declared_whole_answer (ports : Ports R other)
    (V : OriginalFullV d Z (sourceCarriers R other)) (q : Query ports) :
    readClass ports (classify ports V) q = evaluate ports V q := rfl

/-- Exact intersection of the ORIGINAL DECLARED whole-port kernels. Completeness
of these primitive ports for the original full source is not asserted here. -/
theorem constructed_class_kernel_is_exact (ports : Ports R other)
    (V W : OriginalFullV d Z (sourceCarriers R other)) :
    classify ports V = classify ports W ↔ ∀ q, evaluate ports V q = evaluate ports W q := by
  constructor
  · exact @Quotient.exact _ (declaredSetoid ports) V W
  · exact @Quotient.sound _ (declaredSetoid ports) V W

theorem class_equality_preserves_both_actual_RedCh_operation_families (ports : Ports R other)
    (V W : OriginalFullV d Z (sourceCarriers R other)) (same : classify ports V = classify ports W) :
    ∀ w q, actualReply V w q = actualReply W w q ∧ variedReply V w q = variedReply W w q := by
  have all := (constructed_class_kernel_is_exact ports V W).mp same
  exact fun w q => ⟨all (.actual w q),all (.varied w q)⟩

theorem class_equality_preserves_all_whole_payload_ports (ports : Ports R other)
    (V W : OriginalFullV d Z (sourceCarriers R other)) (same : classify ports V = classify ports W) :
    (∀ q, ports.sourceZ.reply V.sourceZ q = ports.sourceZ.reply W.sourceZ q) ∧
    (∀ q, ports.unbr.reply V.unbr q = ports.unbr.reply W.unbr q) ∧
    (∀ q, ports.redRep.reply V.redRep q = ports.redRep.reply W.redRep q) ∧
    (∀ q, ports.remaining.reply V.redCh.remaining q = ports.remaining.reply W.redCh.remaining q) ∧
    (∀ q, ports.resAnom.reply ⟨V.sourceZ,V.resAnom⟩ q = ports.resAnom.reply ⟨W.sourceZ,W.resAnom⟩ q) := by
  have all := (constructed_class_kernel_is_exact ports V W).mp same
  exact ⟨fun q => all (.sourceZ q),fun q => all (.unbr q),fun q => all (.redRep q),
    fun q => all (.remaining q),fun q => all (.resAnom q)⟩

theorem class_equality_preserves_computed_normal_view (ports : Ports R other)
    (V W : OriginalFullV d Z (sourceCarriers R other)) (same : classify ports V = classify ports W) :
    nfProjection V = nfProjection W :=
  (constructed_class_kernel_is_exact ports V W).mp same .normalForm

section QualifiedSource
variable (ports : Ports R other) (V : OriginalFullV d Z (sourceCarriers R other))
  {a : OriginalModuleInputs (source d)} {c : OriginalCoreInputs (modules V a)}
  {s : SourceRatioProgramme (core V a c)} {g : OriginalQualifications (modules V a)}
  {rest : OriginalChargeRest (modules V a).chargeSite}

def receivedClass (q : OriginalSourceQualification g rest s) : DeclaredClass ports :=
  classify ports (receivePoint q).parent.val.V

/-- The CURRENT original constructor retains the SAME full V. This applies to
611's freshly qualified bound source, without equating older qualified points. -/
theorem qualified_receiver_has_same_constructed_whole_class
    (q : OriginalSourceQualification g rest s) :
    receivedClass ports V q = classify ports V := rfl

theorem qualified_receiver_recovers_every_original_declared_port
    (q : OriginalSourceQualification g rest s) (query : Query ports) :
    readClass ports (receivedClass ports V q) query = evaluate ports V query := rfl
end QualifiedSource
end AASC.SMWholeResidualClass
