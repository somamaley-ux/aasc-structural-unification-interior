import SSMOriginalA4SourceOrigin

/-! Source-first A4/PSM3 admission image -> native retention -> actual SR4 use.
The ORIGINAL source admission/response-comparison relations are inputs, fixed
on actual R operators, domains, Fix/chi/beta extraction and particle contexts.
Their compatibility laws are original boundary-answer comparisons, never native
Q/standing/Kwit equations. No old retainedResponse or old q is transported.
Retention is the comprehension of ALL original admitted occurrences on the same
source/product context, not a separately chosen positive subset. -/
namespace AASC.SMA4Retention
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMAbelianAction AASC.SMAuthoritativeRatio AASC.SMAuthoritativeNormalization
  AASC.SMResidualRatio AASC.SMSourceChargeInput AASC.SMA4Origin
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {f : Formation y} {R : ResponseGraphs k}
  (p : Programme R f) (out : OriginalOutput p)

/-- Actual global response/context frame. No global E->presentation realizer. -/
structure SourceFrame (R : ResponseGraphs k) where
  region : y.roles.Domain
  particle : k.ParticleClass region
  context : ClassifiedContext k region particle
  response : R.E region particle

structure SourceStep (a b : SourceFrame R) where
  call : Call R.OriginalTest a.region a.particle a.context b.region b.particle
  action : actionGraph R call a.response b.response

def inputFrame (R : ResponseGraphs k) (i : ParticleIndex k f) (e : NativeE R i) : SourceFrame R :=
  ⟨localDomain i,localParticle i,actualOrigin i,e⟩

def resultFrame {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {probe : p.AD r} (entry : ApplicationEntry p i e r probe) : SourceFrame R :=
  ⟨p.target i e r probe entry.domain,p.targetParticle i e r probe entry.domain,
    entry.result.context,entry.result.response⟩

def actualStep {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {probe : p.AD r} (entry : ApplicationEntry p i e r probe) :
    SourceStep (inputFrame R i e) (resultFrame p entry) :=
  ⟨p.call i e r probe entry.domain,entry.action⟩

/-- Original compatibility families; these tags do not enumerate AD probes. -/
inductive ComparisonKind where | redescription | transition | transport | loop

/-- An original request BEFORE evaluating its result. Input, probe, domain
scope and actual R call may all differ between compared requests. This type
is global in source U/pi, not restricted to the prepared finite vertex set. -/
structure ProbeFrame (p : Programme R f) where
  input : SourceFrame R
  role : LedgerRole
  probe : p.AD role
  target : y.roles.Domain
  targetParticle : k.ParticleClass target
  call : Call R.OriginalTest input.region input.particle input.context target targetParticle

def localProbeFrame {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {probe : p.AD r} (entry : ApplicationEntry p i e r probe) : ProbeFrame p :=
  ⟨inputFrame R i e,r,probe,p.target i e r probe entry.domain,
    p.targetParticle i e r probe entry.domain,p.call i e r probe entry.domain⟩

/-- Original full source relations/operations. InputComparison and
probeCorrespondence are fixed on REQUEST frames/domains BEFORE results;
boundaryComparison is the ORIGINAL heterogeneous comparison recipe. No
output agreement or native Q/standing equation occurs in their premises.
Passive redescription is separate from a physical R action. Original
transition/transport/loop input/probe correspondence retains its native
source support under original hypotheses; this receiver does not rebuild it. -/
structure OriginalSourceRelations (p : Programme R f) where
  Domain : ProbeFrame p → Type
  probeAdmission : (frame : ProbeFrame p) → Domain frame → Type
  boundaryExtraction : (frame : ProbeFrame p) → (dom : Domain frame) →
    (result : ClassifiedResult R frame.target frame.targetParticle) →
    actionGraph R frame.call frame.input.response result.response →
    y.FixBoundary frame.target → p.BoundaryAnswer frame.role frame.probe → Type
  particleCorrespondence : (a b : SourceFrame R) → SourceStep a b → Type
  inputComparison : (kind : ComparisonKind) → (left right : ProbeFrame p) →
    Domain left → Domain right → Type
  probeCorrespondence : (kind : ComparisonKind) → (left right : ProbeFrame p) →
    (ld : Domain left) → (rd : Domain right) → inputComparison kind left right ld rd → Type
  boundaryComparison : (kind : ComparisonKind) → (left right : ProbeFrame p) →
    (ld : Domain left) → (rd : Domain right) →
    (comparison : inputComparison kind left right ld rd) →
    probeCorrespondence kind left right ld rd comparison →
    p.BoundaryAnswer left.role left.probe → p.BoundaryAnswer right.role right.probe → Prop

variable (J : OriginalSourceRelations p)

/-- ALL original active observation occurrences, including relevant source
counterparts outside the prepared finite formation. Nothing here assumes
that its boundary agrees with another observation. Every domain/admission,
actual R action, same-result extraction and particle receipt is retained. -/
structure OriginalObservation where
  frame : ProbeFrame p
  domain : J.Domain frame
  probeAuthority : J.probeAdmission frame domain
  result : ClassifiedResult R frame.target frame.targetParticle
  action : actionGraph R frame.call frame.input.response result.response
  boundary : p.BoundaryAnswer frame.role frame.probe
  extraction : J.boundaryExtraction frame domain result action (y.fixation _) boundary
  persistence : J.particleCorrespondence frame.input
    ⟨frame.target,frame.targetParticle,result.context,result.response⟩ ⟨frame.call,action⟩

/-- Original Criterion6.1 authority for THIS actual local entry. Its source
laws range over ALL original global counterpart observations with original
input/probe/domain correspondence. Evaluated boundary comparison is the
CONCLUSION, never a receipt membership condition. Heterogeneous probes and
source domains are allowed. No all-pairs, all-active or neutral-loop law. -/
structure SourceAdmission {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {probe : p.AD r} (entry : ApplicationEntry p i e r probe) where
  originalDomain : J.Domain (localProbeFrame p entry)
  probeAuthority : J.probeAdmission (localProbeFrame p entry) originalDomain
  boundaryAuthority : J.boundaryExtraction (localProbeFrame p entry) originalDomain
    entry.result entry.action (y.fixation _) entry.boundary
  persistence : J.particleCorrespondence (inputFrame R i e) (resultFrame p entry) (actualStep p entry)
  compatible : ∀ (kind : ComparisonKind) (other : OriginalObservation p J)
    (comparison : J.inputComparison kind (localProbeFrame p entry) other.frame originalDomain other.domain)
    (probes : J.probeCorrespondence kind (localProbeFrame p entry) other.frame originalDomain other.domain comparison),
    J.boundaryComparison kind (localProbeFrame p entry) other.frame originalDomain other.domain
      comparison probes entry.boundary other.boundary

/-- Canonical view of the local original occurrence in the GLOBAL source
observation family. Its full authority is retained without selecting a result. -/
def originalObservation {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {probe : p.AD r} {entry : ApplicationEntry p i e r probe}
    (admission : SourceAdmission p J entry) : OriginalObservation p J where
  frame := localProbeFrame p entry
  domain := admission.originalDomain
  probeAuthority := admission.probeAuthority
  result := entry.result
  action := entry.action
  boundary := entry.boundary
  extraction := admission.boundaryAuthority
  persistence := admission.persistence


section Prepared
variable {d : OriginalPreparation y} {R : ResponseGraphs d.particles}
  (p : Programme R d.formation) (out : OriginalOutput p)
  (J : OriginalSourceRelations p)
  (a : OriginalModuleInputs (source (sourcePreparation d p out)))
  (sectors : a.SectorLedger) (product : a.ProductStatus sectors) (coupled : a.CoupledLedger sectors)

/-- ALL source-admitted A4/PSM3 occurrences at the original fixed product
context. No finite probing, outcome choice or old opaque retained flag occurs.
Exact original E/V/alpha is supplied by z; product incidence is source data. -/
structure OriginalOccurrence (A : a.Algebra)
    (z : NativeResponse (source (sourcePreparation d p out)) (a.V A) (a.alpha A)) where
  role : LedgerRole
  probe : p.AD role
  entry : ApplicationEntry p z.index z.original role probe
  admission : SourceAdmission p J entry
  productRole : a.ProductRole sectors product coupled
  productWitness : a.productIncidence sectors product coupled A z productRole

/-- Source definition BEFORE modules/core/C/q. Its whole occurrence type is
an unrestricted comprehension under ORIGINAL source admission relations. -/
def sourceInputs : OriginalModuleInputs (source (sourcePreparation d p out)) :=
  { a with retainedResponse := fun A z => Nonempty (OriginalOccurrence p out J a sectors product coupled A z) }

theorem native_retention_is_exact_original_occurrence_image
    (A : a.Algebra)
    (z : NativeResponse (source (sourcePreparation d p out)) (a.V A) (a.alpha A)) :
    (sourceInputs p out J a sectors product coupled).retainedResponse A z ↔
      Nonempty (OriginalOccurrence p out J a sectors product coupled A z) := Iff.rfl

theorem every_original_occurrence_is_retained
    {A : a.Algebra}
    {z : NativeResponse (source (sourcePreparation d p out)) (a.V A) (a.alpha A)}
    (w : OriginalOccurrence p out J a sectors product coupled A z) :
    (sourceInputs p out J a sectors product coupled).retainedResponse A z := ⟨w⟩

/-- Derive original product coverage from the SAME source occurrence, not
from charge admission alone. No old core/old productCoverage is assumed. -/
def sourceCore {Z : Type} {F : OriginalResidualCarriers (sourcePreparation d p out) Z}
    (V : OriginalFullV (sourcePreparation d p out) Z F)
    (A : {A : a.Algebra // a.algebraQualified A}) (baseline : a.DefBase) :
    OriginalCoreInputs (modules V (sourceInputs p out J a sectors product coupled)) where
  sectors := sectors
  product := product
  coupled := coupled
  A := A
  baseline := baseline
  productCoverage := by
    intro z retained
    rcases retained with ⟨w⟩
    exact ⟨⟨w.productRole,w.productWitness⟩⟩

section ActualPoint
variable {P : OriginalProgramme (sourcePreparation d p out)} {Z : Type}
  {S : OriginalRedChSignature (sourcePreparation d p out) P}
  {o : OtherResidualCarriers (sourcePreparation d p out) Z}
  {V : OriginalFullV (sourcePreparation d p out) Z (sourceCarriers S o)}
  {A : {A : a.Algebra // a.algebraQualified A}} {baseline : a.DefBase}
  {n : OriginalNativeProgramme V (sourceInputs p out J a sectors product coupled)
    (sourceCore p out J a sectors product coupled V A baseline)}
  {g : OriginalQualifications (modules V (sourceInputs p out J a sectors product coupled))}
  (rest : OriginalChargeRest (modules V (sourceInputs p out J a sectors product coupled)).chargeSite)
  [Monoid rest.Q.Carrier] (baseCoupling : rest.Q.Carrier)

/-- Every actual native use/operand now yields an original admission occurrence
without accepting a new native Kwit certificate or selecting a source result. -/
theorem every_actual_operand_has_original_admission
    (q : QualifiedSource (g := g) rest baseCoupling (programme n))
    (feature : SourceFeature (receivePoint q)) (operand : SourceOperand feature) :
    Nonempty (OriginalOccurrence p out J a sectors product coupled A.val
      (operandUse feature operand).response) :=
  (operandUse feature operand).retained

/-- The formerly missing existential source entry is derived from native
retention, not a supplied hypothesis of this theorem. All four original feature
families and BOTH ratio operands are quantified without selecting a subset. -/
theorem every_actual_operand_has_admitted_source_support
    (q : QualifiedSource (g := g) rest baseCoupling (programme n))
    (feature : SourceFeature (receivePoint q)) (operand : SourceOperand feature) :
    ∃ (role : LedgerRole) (probe : p.AD role),
      ∃ entry : ApplicationEntry p (operandUse feature operand).response.index
        (operandUse feature operand).response.original role probe,
      Nonempty (SourceAdmission p J entry) ∧
      boundaryReadClass p role probe entry.boundary
        ((AASC.SR4Ancestry.candidate rest baseCoupling (programme n) q).C.Q.read
          ((AASC.SR4Ancestry.candidate rest baseCoupling (programme n) q).C.Q.Q
            (responseChargeClass (receivePoint q) (operandUse feature operand).response)) role probe) := by
  rcases every_actual_operand_has_original_admission p out J a sectors product coupled
    rest baseCoupling q feature operand with ⟨w⟩
  exact ⟨w.role,w.probe,w.entry,⟨⟨w.admission⟩,
    actual_point_reports_same_classified_application p out rest baseCoupling q feature operand w.role w.probe w.entry⟩⟩

/-- The actual native operand consumes the WHOLE original comparison law,
including changed inputs/probes and counterparts outside the finite patch.
The source comparison is concluded for the SAME extracted boundary that is
reported by its current coordinate. No output agreement is an input. -/
theorem every_actual_operand_retains_full_source_comparison_scope
    (q : QualifiedSource (g := g) rest baseCoupling (programme n))
    (feature : SourceFeature (receivePoint q)) (operand : SourceOperand feature) :
    ∃ w : OriginalOccurrence p out J a sectors product coupled A.val
      (operandUse feature operand).response,
      boundaryReadClass p w.role w.probe w.entry.boundary
        ((AASC.SR4Ancestry.candidate rest baseCoupling (programme n) q).C.Q.read
          ((AASC.SR4Ancestry.candidate rest baseCoupling (programme n) q).C.Q.Q
            (responseChargeClass (receivePoint q) (operandUse feature operand).response)) w.role w.probe) ∧
      ∀ (kind : ComparisonKind) (other : OriginalObservation p J)
        (comparison : J.inputComparison kind (localProbeFrame p w.entry) other.frame
          w.admission.originalDomain other.domain)
        (probes : J.probeCorrespondence kind (localProbeFrame p w.entry) other.frame
          w.admission.originalDomain other.domain comparison),
        J.boundaryComparison kind (localProbeFrame p w.entry) other.frame
          w.admission.originalDomain other.domain comparison probes w.entry.boundary other.boundary := by
  rcases every_actual_operand_has_original_admission p out J a sectors product coupled
    rest baseCoupling q feature operand with ⟨w⟩
  refine ⟨w,?_,?_⟩
  · exact actual_point_reports_same_classified_application p out rest baseCoupling q feature operand w.role w.probe w.entry
  · intro kind other comparison probes
    exact w.admission.compatible kind other comparison probes

/-- Pointwise original full-AD charge quotient only; this is not Mraw descent. -/
theorem actual_operand_full_probe_equivalence_is_one_charge
    (q : QualifiedSource (g := g) rest baseCoupling (programme n))
    (feature feature' : SourceFeature (receivePoint q))
    (operand : SourceOperand feature) (operand' : SourceOperand feature')
    (same : ∀ role (probe : p.AD role), (p.answerEq role probe).r
      (originalRead p out (operandUse feature operand).response.index
        (operandUse feature operand).response.original role probe)
      (originalRead p out (operandUse feature' operand').response.index
        (operandUse feature' operand').response.original role probe)) :
    responseChargeClass (receivePoint q) (operandUse feature operand).response =
      responseChargeClass (receivePoint q) (operandUse feature' operand').response :=
  (native_charge_equality_iff_original_full_AD p out
    ⟨(operandUse feature operand).response.index,(operandUse feature operand).response.original⟩
    ⟨(operandUse feature' operand').response.index,(operandUse feature' operand').response.original⟩).mpr same

end ActualPoint
end Prepared
end AASC.SMA4Retention
