import SSMOriginalAdmittedReader
import SSMOriginalSourceMetricTask

/-! Actual A4/PSM3 consumer installation on the canonical admitted source.
The original request/status carrier precedes successful observations. All
ClassifiedResult contexts remain in its graph. A positive occurrence supplies
its actual classified context; no raw-result selector is constructed.

The same AlgRef carrier/alpha is installed through615/616, with its ORIGINAL
input-reader law and other module primitives. Retention is then constructed
through576 before fresh qualification. No old qualified point, finished SR4
bundle, source sound region or Kernel licence is received. -/
namespace AASC.SMOriginalConsumerAssembly
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader
  AASC.SMOriginalPSM3ActionBinding
open AASCMetricityOriginalAssembly AASC.KernelReference
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}

section OriginalAdmission
variable (p : Protocol R) (f : Formation y)
  (J : OriginalSourceRelations (programme p f))

abbrev admittedProtocol := AASC.SMOriginalAdmittedReader.received p f J

def originalFrame (t : ProbeFrame (programme (admittedProtocol p f J) f)) :
    ProbeFrame (programme p f) :=
  ⟨t.input, t.role, t.probe, t.target, t.targetParticle, t.call⟩

/-- Literal source-relation reception; no native comparison equation is added. -/
def admittedRelations : OriginalSourceRelations (programme (admittedProtocol p f J) f) where
  Domain := fun t => J.Domain (originalFrame p f J t)
  probeAdmission := fun t => J.probeAdmission (originalFrame p f J t)
  boundaryExtraction := fun t => J.boundaryExtraction (originalFrame p f J t)
  particleCorrespondence := J.particleCorrespondence
  inputComparison := fun kind a b =>
    J.inputComparison kind (originalFrame p f J a) (originalFrame p f J b)
  probeCorrespondence := fun kind a b =>
    J.probeCorrespondence kind (originalFrame p f J a) (originalFrame p f J b)
  boundaryComparison := fun kind a b =>
    J.boundaryComparison kind (originalFrame p f J a) (originalFrame p f J b)

def originalObservation
    (w : OriginalObservation (programme (admittedProtocol p f J) f) (admittedRelations p f J)) :
    OriginalObservation (programme p f) J where
  frame := originalFrame p f J w.frame
  domain := w.domain
  probeAuthority := w.probeAuthority
  result := w.result
  action := w.action
  boundary := w.boundary
  extraction := w.extraction
  persistence := w.persistence

variable {p f J}

/-- The canonical application of THIS original admitted occurrence. -/
def admittedEntry {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r}
    {entry : ApplicationEntry (programme p f) i e r q}
    (admission : SourceAdmission (programme p f) J entry) :
    ApplicationEntry (programme (admittedProtocol p f J) f) i e r q :=
  AASC.SMWholeSourceReader.fromApplication (admittedProtocol p f J)
    (AASC.SMOriginalAdmittedReader.toApplication p f J
      (AASC.SMOriginalAdmittedReader.receiveOriginal p f J
        (AASC.SMA4Retention.originalObservation (programme p f) J admission)))

/-- Admission is derived at the constructed occurrence, before fresh module
qualification. Arbitrary receiving applications need no receipt equality. -/
def admittedEntryAdmission {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r}
    {entry : ApplicationEntry (programme p f) i e r q}
    (admission : SourceAdmission (programme p f) J entry) :
    SourceAdmission (programme (admittedProtocol p f J) f) (admittedRelations p f J)
      (admittedEntry admission) where
  originalDomain := admission.originalDomain
  probeAuthority := admission.probeAuthority
  boundaryAuthority := admission.boundaryAuthority
  persistence := admission.persistence
  compatible := fun kind other comparison probes =>
    admission.compatible kind (originalObservation p f J other) comparison probes

theorem admitted_entry_keeps_actual_classified_result {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r}
    {entry : ApplicationEntry (programme p f) i e r q}
    (admission : SourceAdmission (programme p f) J entry) :
    (admittedEntry admission).result = entry.result := rfl

end OriginalAdmission

section RequestCoverage
variable (p : Protocol R) (f : Formation y)

/-- Full original request index, including requests without a domain or result. -/
abbrev Query := Σ i : ParticleIndex k f, Σ _e : NativeE R i, Σ r : LedgerRole, p.AD r

def requestApplications (q : Query p f) :=
  ApplicationEntry (programme p f) q.1 q.2.1 q.2.2.1 q.2.2.2

def requestStatuses (q : Query p f) :=
  StatusEntry (programme p f) q.1 q.2.1 q.2.2.1 q.2.2.2

theorem original_status_is_reported_without_active_result (q : Query p f)
    (s : requestStatuses p f q) :
    (read p (inputFrame R q.1 q.2.1) q.2.2.1 q.2.2.2).status s.status :=
  actual_source_status_is_reported p _ _ _ ⟨s.status, s.witness⟩

end RequestCoverage

section ActionReceiving

/-- This selects the three original PSM3 action clauses, not success or failure.
Other original probes remain in Query and the complete reader. -/
def IsAction {U : y.roles.Domain} {pi : k.ParticleClass U}
    {ctx : ClassifiedContext k U pi} {V : y.roles.Domain} {pj : k.ParticleClass V}
    (call : Call R.OriginalTest U pi ctx V pj) : Prop :=
  match call with
  | .transition _ _ _ => True
  | .transport _ _ => True
  | .loop _ => True
  | .sourceTest _ => False

def receiveActionUse (p : Protocol R) {U : y.roles.Domain} {pi : k.ParticleClass U}
    (ctx : ClassifiedContext k U pi) {V : y.roles.Domain} {pj : k.ParticleClass V}
    (call : Call R.OriginalTest U pi ctx V pj)
    (input : ∃ f : Formation y, UsedSite (programme p f) ⟨U, pi⟩)
    (target : ∃ f : Formation y, UsedSite (programme p f) ⟨V, pj⟩)
    (action : IsAction call) :
    OriginalUse p ⟨⟨U, pi⟩, input⟩ ⟨⟨V, pj⟩, target⟩ := by
  cases call with
  | transition left right arrow => exact .transition left right arrow
  | transport c particle => exact OriginalUse.transport (p := p) (input := ⟨⟨U, pi⟩, input⟩) c particle target
  | loop residue => exact .loop residue
  | sourceTest t => exact False.elim action

theorem received_action_is_literal_original_call (p : Protocol R)
    {U : y.roles.Domain} {pi : k.ParticleClass U} (ctx : ClassifiedContext k U pi)
    {V : y.roles.Domain} {pj : k.ParticleClass V}
    (call : Call R.OriginalTest U pi ctx V pj)
    (input : ∃ f : Formation y, UsedSite (programme p f) ⟨U, pi⟩)
    (target : ∃ f : Formation y, UsedSite (programme p f) ⟨V, pj⟩)
    (action : IsAction call) :
    nativeCall p ctx (receiveActionUse p ctx call input target action) = call := by
  cases call with
  | transition left right arrow => rfl
  | transport c particle => rfl
  | loop residue => rfl
  | sourceTest t => exact False.elim action

/-- The original role warrant at the actual action: A1's full seven invariant
clauses, A2's admitted interface/comparison, or the original A3 residue. These
are received source witnesses, not newly forced physical roles. -/
def OriginalRoleReceipt {U : y.roles.Domain} {pi : k.ParticleClass U}
    {ctx : ClassifiedContext k U pi} {V : y.roles.Domain} {pj : k.ParticleClass V}
    (call : Call R.OriginalTest U pi ctx V pj) : Prop :=
  match call with
  | .transition left right g => A1Preserves (y.a1.values g.interface)
      (y.a1.sourceReading g.interface left) (y.a1.targetReading g.interface right)
  | .transport c _ => y.a1.supports c.interface c.continuation ∧
      y.comparisonSupport U c.target c.interface c.continuation c.transition c.comparison
  | .loop w => y.omega U w.loop = some w.residue
  | .sourceTest _ => True

theorem original_role_receipt_at_action {U : y.roles.Domain} {pi : k.ParticleClass U}
    {ctx : ClassifiedContext k U pi} {V : y.roles.Domain} {pj : k.ParticleClass V}
    (call : Call R.OriginalTest U pi ctx V pj) (action : IsAction call) :
    OriginalRoleReceipt call := by
  cases call with
  | transition left right g => exact g.preserves
  | transport c particle => exact ⟨c.interfaceSupported, c.comparisonSupported⟩
  | loop w => exact w.isOriginalOmega
  | sourceTest t => exact False.elim action

variable (p : Protocol R) (f : Formation y)
  {i : ParticleIndex k f} {e : NativeE R i} {r : LedgerRole} {q : p.AD r}
  (entry : ApplicationEntry (programme p f) i e r q)
  (action : IsAction ((programme p f).call i e r q entry.domain))

def actualAct : AASC.SMOriginalSourceMetricTask.NativeAct p where
  input := embedSite (programme p) f (inputSite (programme p f) i)
  inputContext := actualOrigin i
  source := e
  target := embedSite (programme p) f (resultSite entry)
  use := receiveActionUse p (actualOrigin i) ((programme p f).call i e r q entry.domain)
    (embedSite (programme p) f (inputSite (programme p f) i)).property
    (embedSite (programme p) f (resultSite entry)).property action
  outputContext := entry.result.context

theorem actual_act_retains_source_call :
    nativeCall p (actualAct p f entry action).inputContext (actualAct p f entry action).use =
      (programme p f).call i e r q entry.domain :=
  received_action_is_literal_original_call p _ _ _ _ action

theorem installed_consumer_keeps_original_role_receipt :
    OriginalRoleReceipt
      (nativeCall p (actualAct p f entry action).inputContext (actualAct p f entry action).use) := by
  rw [actual_act_retains_source_call]
  exact original_role_receipt_at_action _ action

def actual_receipt_is_retained :
    AASC.SMOriginalSourceMetricTask.NativeReceipt p (actualAct p f entry action)
      entry.result.response := by
  change actionGraph R
    (nativeCall p (actualAct p f entry action).inputContext
      (actualAct p f entry action).use) e entry.result.response
  rw [actual_act_retains_source_call]
  exact entry.action

variable (m : ReceivedModule p) (a : m.carrier.Algebra)
  (license : (AASC.SMOriginalSourceMetricTask.rawOperation p m (actualAct p f entry action) a).License)
  (value : m.carrier.V a (actualAct p f entry action).input)
  (alpha : m.carrier.alpha a (actualAct p f entry action).input e value)

def actualPresentation : AASC.SMOriginalSourceMetricTask.Presentation p m :=
  ⟨actualAct p f entry action, a, license, value, alpha⟩

theorem availability_is_derived_from_actual_source_action :
    AASC.SMOriginalSourceMetricTask.sourceDomain p m
      (actualPresentation p f entry action m a license value alpha) :=
  (AASC.SMOriginalSourceMetricTask.source_domain_exact p m _).mpr
    ⟨⟨entry.result.response, actual_receipt_is_retained p f entry action⟩⟩

theorem actual_classified_use_has_kernel_and_license :
    AASC.Instances.KernelPaper.Manuscript.DerivedKernelRoles
      (ObjecthoodNecessity.canonicalRegime
        (AASCMetricityOriginalAssembly.originalIncidence (AASC.SMOriginalSourceMetricTask.task p m))) ∧
    AASCMetricityOriginalAssembly.constructedLicensing (AASC.SMOriginalSourceMetricTask.task p m)
      (actualPresentation p f entry action m a license value alpha) (actualAct p f entry action) ∧
    AASCMetricityOriginalAssembly.FiveLicensingConclusions (AASC.SMOriginalSourceMetricTask.task p m) :=
  AASC.SMOriginalSourceMetricTask.actual_source_kernel_and_licensing p m _
    (availability_is_derived_from_actual_source_action p f entry action m a license value alpha)

/-- Original literal composition of two actual classified-use occurrences.
The second domain is DERIVED from its own action receipt, never supplied as
a next-qualification field. This is not a theorem about all physical futures. -/
def actualContinuation {g : Formation y} {j : ParticleIndex k g} {e' : NativeE R j}
    {r' : LedgerRole} {q' : p.AD r'}
    (next : ApplicationEntry (programme p g) j e' r' q')
    (nextAction : IsAction ((programme p g).call j e' r' q' next.domain))
    (nextAlgebra : m.carrier.Algebra)
    (nextLicense : (AASC.SMOriginalSourceMetricTask.rawOperation p m
      (actualAct p g next nextAction) nextAlgebra).License)
    (nextValue : m.carrier.V nextAlgebra (actualAct p g next nextAction).input)
    (nextAlpha : m.carrier.alpha nextAlgebra (actualAct p g next nextAction).input e' nextValue)
    (sameSource : resultFrame (programme p f) entry = inputFrame R j e') :
    AASC.SMOriginalSourceMetricTask.Continuation p m
      (actualPresentation p f entry action m a license value alpha)
      (actualPresentation p g next nextAction m nextAlgebra nextLicense nextValue nextAlpha) where
  result := entry.result.response
  receipt := actual_receipt_is_retained p f entry action
  sameSourceFrame := sameSource
  nextDomain := availability_is_derived_from_actual_source_action p g next nextAction m
    nextAlgebra nextLicense nextValue nextAlpha

end ActionReceiving

section SameSourceModule
variable (d : OriginalPreparation y) {R : ResponseGraphs d.particles}
  (p : Protocol R) (J : OriginalSourceRelations (programme p d.formation))
  (m : ReceivedModule (admittedProtocol p d.formation J))
  (reader : ReaderAt m.carrier d.formation (output (admittedProtocol p d.formation J) d.formation))

def actualLocalAlg := localView m.carrier d.formation
  (output (admittedProtocol p d.formation J) d.formation) reader

variable (other : OtherInputs (actualLocalAlg d p J m reader))

def actualModuleInputs := moduleInputs (actualLocalAlg d p J m reader) other

variable (sectors : other.SectorLedger) (product : other.ProductStatus sectors)
  (coupled : other.CoupledLedger sectors)

def actualRetainedInputs := AASC.SMA4Retention.sourceInputs (d := d)
  (programme (admittedProtocol p d.formation J) d.formation)
  (output (admittedProtocol p d.formation J) d.formation)
  (admittedRelations p d.formation J) (actualModuleInputs d p J m reader other)
  sectors product coupled

theorem actual_module_carrier_is_same (a : m.carrier.Algebra)
    (i : ParticleIndex d.particles d.formation) :
    (actualRetainedInputs d p J m reader other sectors product coupled).V a i =
      m.carrier.V a (embedSite (programme (admittedProtocol p d.formation J)) d.formation
        (inputSite (programme (admittedProtocol p d.formation J) d.formation) i)) := rfl

theorem actual_module_alpha_is_same (a : m.carrier.Algebra)
    (i : ParticleIndex d.particles d.formation) (e : NativeE R i)
    (v : m.carrier.V a (embedSite (programme (admittedProtocol p d.formation J)) d.formation
      (inputSite (programme (admittedProtocol p d.formation J) d.formation) i))) :
    (actualRetainedInputs d p J m reader other sectors product coupled).alpha a i e v =
      m.carrier.alpha a (embedSite (programme (admittedProtocol p d.formation J)) d.formation
        (inputSite (programme (admittedProtocol p d.formation J) d.formation) i)) e v := rfl

def actualCore {Z : Type}
    {F : OriginalResidualCarriers
      (sourcePreparation d (programme (admittedProtocol p d.formation J) d.formation)
        (output (admittedProtocol p d.formation J) d.formation)) Z}
    (V : OriginalFullV
      (sourcePreparation d (programme (admittedProtocol p d.formation J) d.formation)
        (output (admittedProtocol p d.formation J) d.formation)) Z F)
    (A : {a : m.carrier.Algebra // other.algebraQualified a}) (baseline : other.DefBase) :=
  AASC.SMA4Retention.sourceCore (d := d)
    (programme (admittedProtocol p d.formation J) d.formation)
    (output (admittedProtocol p d.formation J) d.formation)
    (admittedRelations p d.formation J) (actualModuleInputs d p J m reader other)
    sectors product coupled V A baseline

/- The following receipt is the SAME original occurrence used by576 retention,
including its product-role/incidence witness. It is not a detached new use. -/
variable (A : {a : m.carrier.Algebra // other.algebraQualified a})
  (z : NativeResponse
    (responseSource (programme (admittedProtocol p d.formation J) d.formation)
      (output (admittedProtocol p d.formation J) d.formation))
    ((actualModuleInputs d p J m reader other).V A.val)
    ((actualModuleInputs d p J m reader other).alpha A.val))
  (w : OriginalOccurrence (d := d)
    (programme (admittedProtocol p d.formation J) d.formation)
    (output (admittedProtocol p d.formation J) d.formation)
    (admittedRelations p d.formation J) (actualModuleInputs d p J m reader other)
    sectors product coupled A.val z)

include w in
theorem actual_consumer_is_retained_before_qualification :
    (actualRetainedInputs d p J m reader other sectors product coupled).retainedResponse A.val z :=
  AASC.SMA4Retention.every_original_occurrence_is_retained (d := d) _ _ _ _ _ _ _ w

variable
  (action : IsAction ((programme (admittedProtocol p d.formation J) d.formation).call
    z.index z.original w.role w.probe w.entry.domain))
  (license : (AASC.SMOriginalSourceMetricTask.rawOperation (admittedProtocol p d.formation J) m
    (actualAct (admittedProtocol p d.formation J) d.formation w.entry action) A.val).License)

/-- Concrete source-to-Kernel installation at the actual retained original
entry and its literal carrier/alpha. The classified-use readout context is the
original occurrence's context; all request graphs remain separately retained. -/
theorem retained_source_consumer_has_kernel_and_license :
    AASC.Instances.KernelPaper.Manuscript.DerivedKernelRoles
      (ObjecthoodNecessity.canonicalRegime
        (originalIncidence (AASC.SMOriginalSourceMetricTask.task (admittedProtocol p d.formation J) m))) ∧
    constructedLicensing (AASC.SMOriginalSourceMetricTask.task (admittedProtocol p d.formation J) m)
      (actualPresentation (admittedProtocol p d.formation J) d.formation w.entry action m A.val
        license z.realized z.realization)
      (actualAct (admittedProtocol p d.formation J) d.formation w.entry action) ∧
    FiveLicensingConclusions (AASC.SMOriginalSourceMetricTask.task (admittedProtocol p d.formation J) m) :=
  actual_classified_use_has_kernel_and_license (admittedProtocol p d.formation J) d.formation
    w.entry action m A.val license z.realized z.realization

theorem actual_same_source_consumer_assembly :
    (actualRetainedInputs d p J m reader other sectors product coupled).retainedResponse A.val z ∧
    Nonempty (Σ role : other.ProductRole sectors product coupled,
      (actualModuleInputs d p J m reader other).productIncidence sectors product coupled A.val z role) ∧
    AASC.Instances.KernelPaper.Manuscript.DerivedKernelRoles
      (ObjecthoodNecessity.canonicalRegime
        (originalIncidence (AASC.SMOriginalSourceMetricTask.task (admittedProtocol p d.formation J) m))) ∧
    constructedLicensing (AASC.SMOriginalSourceMetricTask.task (admittedProtocol p d.formation J) m)
      (actualPresentation (admittedProtocol p d.formation J) d.formation w.entry action m A.val
        license z.realized z.realization)
      (actualAct (admittedProtocol p d.formation J) d.formation w.entry action) ∧
    FiveLicensingConclusions (AASC.SMOriginalSourceMetricTask.task (admittedProtocol p d.formation J) m) :=
  ⟨actual_consumer_is_retained_before_qualification d p J m reader other sectors product coupled A z w,
    ⟨⟨w.productRole, w.productWitness⟩⟩,
    retained_source_consumer_has_kernel_and_license d p J m reader other sectors product coupled
      A z w action license⟩

end SameSourceModule

end AASC.SMOriginalConsumerAssembly
