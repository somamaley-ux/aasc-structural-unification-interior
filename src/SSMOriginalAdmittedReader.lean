import SSMWholeSourceReader

/-! The original A4 admitted-observation reader, computed from original source
requests, domains, probe authority, extraction and persistence. The full AD is
unchanged. Original global status is inherited literally from the SAME supplied
source protocol, independently of active admission. No new physical authority,
global availability, SourceAdmission, closure or Kernel licence is manufactured.

The extraction retains its own Type-valued action receipt. The surrounding
Application has another receipt; no equality of these receipts is asserted.
This constructs a reader and its source comparison binding, not whole K1. -/
namespace AASC.SMOriginalAdmittedReader
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMWholeSourceReader
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R) (f : Formation y)
  (J : OriginalSourceRelations (programme p f))

/-- Original operands and authority BEFORE the result is evaluated. -/
structure Request (s : SourceFrame R) (r : LedgerRole) (q : p.AD r) where
  target : y.roles.Domain
  particle : k.ParticleClass target
  call : Call R.OriginalTest s.region s.particle s.context target particle
  domain : J.Domain ⟨s, r, q, target, particle, call⟩
  authority : J.probeAdmission ⟨s, r, q, target, particle, call⟩ domain

def requestFrame {s : SourceFrame R} {r : LedgerRole} {q : p.AD r}
    (t : Request p f J s r q) : ProbeFrame (programme p f) :=
  ⟨s, r, q, t.target, t.particle, t.call⟩

/-- Same-result source extraction, with its actual native action and particle
receipt. This is not a finished equality or a chosen response. -/
structure Extraction {s : SourceFrame R} {r : LedgerRole} {q : p.AD r}
    (t : Request p f J s r q)
    (result : ClassifiedResult R t.target t.particle) (b : p.BoundaryAnswer r q) where
  action : actionGraph R t.call s.response result.response
  original : J.boundaryExtraction (requestFrame p f J t) t.domain result action
    (y.fixation _) b
  persistence : J.particleCorrespondence s
    ⟨t.target, t.particle, result.context, result.response⟩ ⟨t.call, action⟩

/-- Computed original-admitted operation graph. Status remains the original
global source primitive, not the negation of an application domain. -/
def received : Protocol R where
  AD := p.AD
  BoundaryAnswer := p.BoundaryAnswer
  boundaryEq := p.boundaryEq
  Status := p.Status
  statusEq := p.statusEq
  Domain := Request p f J
  target := fun _ _ _ t => t.target
  targetParticle := fun _ _ _ t => t.particle
  call := fun _ _ _ t => t.call
  extraction := fun _ _ _ t result b => Extraction p f J t result b
  StatusGraph := p.StatusGraph

/-- A dependent view of the original global observation at its actual input
and original role/probe. All fields are original source operands/receipts. -/
structure ObservationAt (s : SourceFrame R) (r : LedgerRole) (q : p.AD r) where
  request : Request p f J s r q
  result : ClassifiedResult R request.target request.particle
  boundary : p.BoundaryAnswer r q
  extraction : Extraction p f J request result boundary

def originalObservationAt {s : SourceFrame R} {r : LedgerRole} {q : p.AD r}
    (a : ObservationAt p f J s r q) : OriginalObservation (programme p f) J where
  frame := requestFrame p f J a.request
  domain := a.request.domain
  probeAuthority := a.request.authority
  result := a.result
  action := a.extraction.action
  boundary := a.boundary
  extraction := a.extraction.original
  persistence := a.extraction.persistence

def receiveOriginal (a : OriginalObservation (programme p f) J) :
    ObservationAt p f J a.frame.input a.frame.role a.frame.probe where
  request := ⟨a.frame.target, a.frame.targetParticle, a.frame.call, a.domain, a.probeAuthority⟩
  result := a.result
  boundary := a.boundary
  extraction := ⟨a.action, a.extraction, a.persistence⟩

theorem every_original_observation_is_retained (a : OriginalObservation (programme p f) J) :
    originalObservationAt p f J (receiveOriginal p f J a) = a := rfl

def fromApplication {s : SourceFrame R} {r : LedgerRole} {q : p.AD r}
    (a : Application (received p f J) s r q) : ObservationAt p f J s r q :=
  ⟨a.domain, a.result, a.boundary, a.extraction⟩

def toApplication {s : SourceFrame R} {r : LedgerRole} {q : p.AD r}
    (a : ObservationAt p f J s r q) : Application (received p f J) s r q :=
  ⟨a.request, a.result, a.extraction.action, a.boundary, a.extraction⟩

theorem receiving_keeps_the_original_observation
    {s : SourceFrame R} {r : LedgerRole} {q : p.AD r}
    (a : ObservationAt p f J s r q) :
    fromApplication p f J (toApplication p f J a) = a := rfl

/-- Complete original boundary graph at this original request index. -/
def originalBoundaryGraph (s : SourceFrame R) (r : LedgerRole) (q : p.AD r)
    (b : p.BoundaryAnswer r q) : Prop :=
  Nonempty (Σ a : ObservationAt p f J s r q, PLift ((p.boundaryEq r q).r a.boundary b))

theorem computed_boundary_graph_is_exact (s : SourceFrame R) (r : LedgerRole)
    (q : p.AD r) (b : p.BoundaryAnswer r q) :
    (read (received p f J) s r q).boundary b ↔ originalBoundaryGraph p f J s r q b := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨fromApplication p f J a, h⟩
  · rintro ⟨a, h⟩
    exact ⟨toApplication p f J a, h⟩

theorem entire_original_AD_is_unchanged : (received p f J).AD = p.AD := rfl

theorem original_global_status_graph_is_unchanged (s : SourceFrame R) (r : LedgerRole)
    (q : p.AD r) (status : p.Status r q) :
    (received p f J).StatusGraph s r q status = p.StatusGraph s r q status := rfl

theorem computed_status_support_is_exact (s : SourceFrame R) (r : LedgerRole)
    (q : p.AD r) (status : p.Status r q) :
    (read (received p f J) s r q).status status ↔ (read p s r q).status status := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨⟨a.status, a.witness⟩, h⟩
  · rintro ⟨a, h⟩
    exact ⟨⟨a.status, a.witness⟩, h⟩

theorem an_original_status_needs_no_active_admission (s : SourceFrame R)
    (r : LedgerRole) (q : p.AD r) (a : StatusReceipt p s r q) :
    (read (received p f J) s r q).status a.status :=
  (computed_status_support_is_exact p f J s r q a.status).mpr
    (actual_source_status_is_reported p s r q a)

/-- Transport the ORIGINAL local admission theorem to the computed global
reader. This derives comparison of its actual boundary output; it does not
qualify the counterpart or construct a future operation. -/
theorem original_admission_covers_every_computed_counterpart
    {i : ParticleIndex k f} {e : NativeE R i} {r : LedgerRole} {q : p.AD r}
    {entry : ApplicationEntry (programme p f) i e r q}
    (admission : SourceAdmission (programme p f) J entry)
    (kind : ComparisonKind) {s : SourceFrame R} {r' : LedgerRole} {q' : p.AD r'}
    (a : Application (received p f J) s r' q')
    (comparison : J.inputComparison kind (localProbeFrame (programme p f) entry)
      (originalObservationAt p f J (fromApplication p f J a)).frame
      admission.originalDomain (originalObservationAt p f J (fromApplication p f J a)).domain)
    (probes : J.probeCorrespondence kind (localProbeFrame (programme p f) entry)
      (originalObservationAt p f J (fromApplication p f J a)).frame
      admission.originalDomain (originalObservationAt p f J (fromApplication p f J a)).domain comparison) :
    J.boundaryComparison kind (localProbeFrame (programme p f) entry)
      (originalObservationAt p f J (fromApplication p f J a)).frame
      admission.originalDomain (originalObservationAt p f J (fromApplication p f J a)).domain
      comparison probes entry.boundary a.boundary :=
  admission.compatible kind (originalObservationAt p f J (fromApplication p f J a)) comparison probes

end AASC.SMOriginalAdmittedReader
