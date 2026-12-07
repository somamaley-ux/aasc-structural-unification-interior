import SSMWholeResidualClass

/-! Source-derived pre/post residual comparison profile (PSM6 Prop9.1).
The original BeforeDomain is retained BEFORE any answer comparison. Available
and missing observations are propositions, never a selected Boolean status.
This constructs an Unbr-facing profile, not a proof that a sector is unbroken:
missing comparisons must not count as agreement. The source schema and its
original admissible scope remain original upstream inputs. Other whole ports,
full original Unbr classification, ~ch/Mraw and root closure remain open.
A new source family is constructed before FRESH qualification; no old point or
old opaque Unbr value is identified with it.
-/
namespace AASC.SMOriginalUnbrProfile
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMAbelianAction AASC.SMAuthoritativeRatio AASC.SMResidualRatio
open AASC.SMWholeResidualClass
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}

/-- Whole comparison graph on the ORIGINAL fixed pre-use domain. Empty domains
remain explicitly visible; no successful result or failure branch is selected. -/
structure Snapshot (Dom : Type) (A : Type) where
  available : Prop
  missing : Prop
  before : Dom → A
  after : A

abbrev SourceQuery (d : OriginalPreparation y) := Σ r : LedgerRole, d.schema.Query r

def SourceDomain (d : OriginalPreparation y) (x : ResidualImage d.reduction)
    (q : SourceQuery d) := d.schema.BeforeDomain x.2.val.input q.1 q.2

abbrev SourceAnswer (d : OriginalPreparation y) (q : SourceQuery d) :=
  Quotient (d.schema.answerEq q.1 q.2)

abbrev Profile (d : OriginalPreparation y) (x : ResidualImage d.reduction) :=
  (q : SourceQuery d) → Snapshot (SourceDomain d x q) (SourceAnswer d q)

/-- Compute the complete pre/post profile from the SAME actual source occurrence,
original before/after operations and their original answer quotient. -/
def sourceProfile (d : OriginalPreparation y) (x : ResidualImage d.reduction) : Profile d x :=
  fun q => {
    available := Nonempty (SourceDomain d x q)
    missing := ¬ Nonempty (SourceDomain d x q)
    before := fun dom => Quotient.mk (d.schema.answerEq q.1 q.2)
      (d.schema.beforeRead x.2.val.input q.1 q.2 dom)
    after := Quotient.mk (d.schema.answerEq q.1 q.2) (d.schema.read x.1 q.1 q.2) }

def snapshotSetoid {Dom A : Type} : Setoid (Snapshot Dom A) where
  r := Eq
  iseqv := ⟨Eq.refl,Eq.symm,Eq.trans⟩

/-- This port is CONSTRUCTED from the original source profile grammar, not
supplied as an arbitrary read callback. Its Answer keeps the whole domain graph. -/
def sourcePort (d : OriginalPreparation y) (x : ResidualImage d.reduction) :
    Port (Profile d x) where
  Probe := SourceQuery d
  Answer := fun q => Snapshot (SourceDomain d x q) (SourceAnswer d q)
  answerEq := fun _ => snapshotSetoid
  read := fun profile q => profile q

theorem source_profile_retains_definedness_and_missing_comparisons
    (d : OriginalPreparation y) (x : ResidualImage d.reduction) (q : SourceQuery d) :
    ((sourceProfile d x q).available ↔ Nonempty (SourceDomain d x q)) ∧
    ((sourceProfile d x q).missing ↔ ¬ Nonempty (SourceDomain d x q)) :=
  ⟨Iff.rfl,Iff.rfl⟩

theorem missing_original_comparison_excludes_a_domain_witness
    (d : OriginalPreparation y) (x : ResidualImage d.reduction) (q : SourceQuery d)
    (missing : (sourceProfile d x q).missing) (dom : SourceDomain d x q) : False :=
  missing ⟨dom⟩

theorem source_profile_before_is_original_whole_answer
    (d : OriginalPreparation y) (x : ResidualImage d.reduction) (q : SourceQuery d)
    (dom : SourceDomain d x q) :
    (sourceProfile d x q).before dom = Quotient.mk (d.schema.answerEq q.1 q.2)
      (d.schema.beforeRead x.2.val.input q.1 q.2 dom) := rfl

theorem source_profile_after_is_original_whole_answer
    (d : OriginalPreparation y) (x : ResidualImage d.reduction) (q : SourceQuery d) :
    (sourceProfile d x q).after = Quotient.mk (d.schema.answerEq q.1 q.2)
      (d.schema.read x.1 q.1 q.2) := rfl

/-- Agreement only at an ACTUAL original pre-use witness. This theorem adds
neither total before-definedness nor an unbroken classification on empty domains. -/
theorem actual_profile_agreement_iff_original_source_comparison
    (d : OriginalPreparation y) (x : ResidualImage d.reduction) (q : SourceQuery d)
    (dom : SourceDomain d x q) :
    (sourceProfile d x q).before dom = (sourceProfile d x q).after ↔
      (d.schema.answerEq q.1 q.2).r (d.schema.beforeRead x.2.val.input q.1 q.2 dom)
        (d.schema.read x.1 q.1 q.2) := by
  constructor
  · exact @Quotient.exact _ (d.schema.answerEq q.1 q.2) _ _
  · exact @Quotient.sound _ (d.schema.answerEq q.1 q.2) _ _

/-- Use the existing actual A6 order witness, retaining its OWN occurrence,
role, query and original domain. It need not equal d.actual. -/
theorem actual_A6_detection_exhibits_an_original_profile_change
    (d : OriginalPreparation y) :
    ∃ (x : ResidualImage d.reduction) (q : SourceQuery d) (dom : SourceDomain d x q),
      (sourceProfile d x q).before dom ≠ (sourceProfile d x q).after := by
  let w := d.admitted.detected
  let x := presentResidual d.reduction w.occurrence
  let q : SourceQuery d := ⟨w.role,w.query⟩
  refine ⟨x,q,w.beforeDomain,?_⟩
  intro same
  exact w.changed ((actual_profile_agreement_iff_original_source_comparison d x q w.beforeDomain).mp same)

section BoundWholeValue
variable {d : OriginalPreparation y} {Z : Type} {P : OriginalProgramme d}
  {R : OriginalRedChSignature d P} {other : OtherResidualCarriers d Z}

/-- Install the computed original profile carrier BEFORE V/new qualification.
The other ORIGINAL source payload types remain whole and unchanged. -/
def withSourceUnbrProfile (other : OtherResidualCarriers d Z) : OtherResidualCarriers d Z where
  Unbr := Profile d
  RedRep := other.RedRep
  ResAnom := other.ResAnom

def bindUnbr (V : OriginalFullV d Z (sourceCarriers R other)) :
    OriginalFullV d Z (sourceCarriers R (withSourceUnbrProfile other)) where
  sourceZ := V.sourceZ
  unbr := sourceProfile d (candidate d).val
  redRep := V.redRep
  redCh := V.redCh
  resAnom := V.resAnom

/-- Only the Unbr-facing port is now derived. All OTHER supplied 613 ports keep
their original unresolved physical interpretation/completeness boundary. -/
def bindPorts (ports : Ports R other) : Ports R (withSourceUnbrProfile other) where
  sourceZ := ports.sourceZ
  unbr := sourcePort d (candidate d).val
  redRep := ports.redRep
  remaining := ports.remaining
  resAnom := ports.resAnom

theorem new_source_family_retains_every_other_whole_payload
    (V : OriginalFullV d Z (sourceCarriers R other)) :
    (bindUnbr V).sourceZ = V.sourceZ ∧ (bindUnbr V).redRep = V.redRep ∧
      (bindUnbr V).redCh = V.redCh ∧ (bindUnbr V).resAnom = V.resAnom :=
  ⟨rfl,rfl,rfl,rfl⟩

def boundClass (ports : Ports R other) (V : OriginalFullV d Z (sourceCarriers R other)) :=
  classify (bindPorts ports) (bindUnbr V)

/-- Actual 613 quotient reading evaluates the source-derived whole profile.
Its domain/available/missing/before/after data have not been supplied as a
finished comparison or replaced by a selected success flag. -/
theorem bound_class_Unbr_port_is_actual_original_source_profile
    (ports : Ports R other) (V : OriginalFullV d Z (sourceCarriers R other))
    (q : SourceQuery d) :
    readClass (bindPorts ports) (boundClass ports V) (.unbr q) =
      Quotient.mk snapshotSetoid (sourceProfile d (candidate d).val q) := rfl

theorem bound_class_keeps_both_original_RedCh_operation_families
    (ports : Ports R other) (V : OriginalFullV d Z (sourceCarriers R other))
    (w : OriginalVariation P) (q : R.Probe (candidate d).val w) :
    readClass (bindPorts ports) (boundClass ports V) (.actual w q) = actualReply V w q ∧
    readClass (bindPorts ports) (boundClass ports V) (.varied w q) = variedReply V w q :=
  ⟨rfl,rfl⟩

section FreshQualification
variable (ports : Ports R other) (V : OriginalFullV d Z (sourceCarriers R other))
  {a : OriginalModuleInputs (source d)} {c : OriginalCoreInputs (modules (bindUnbr V) a)}
  {s : SourceRatioProgramme (core (bindUnbr V) a c)}
  {g : OriginalQualifications (modules (bindUnbr V) a)}
  {rest : OriginalChargeRest (modules (bindUnbr V) a).chargeSite}

/-- Fresh qualification is an ORIGINAL explicit input on the source family
AFTER its profile was constructed. No old qualification is transferred. -/
theorem fresh_source_qualification_reads_the_constructed_original_profile
    (q : OriginalSourceQualification g rest s) (probe : SourceQuery d) :
    readClass (bindPorts ports) (receivedClass (bindPorts ports) (bindUnbr V) q) (.unbr probe) =
      Quotient.mk snapshotSetoid (sourceProfile d (candidate d).val probe) := rfl
end FreshQualification
end BoundWholeValue
end AASC.SMOriginalUnbrProfile
