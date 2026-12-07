import SSMGenerationBoundaryReceipt

/-! FCGS-I, preferred primitive-standing edition, section3.3 and Def3.4,
PDF7-9. This is a CONDITIONAL original weak boundary-inventory input and
source-defined C/U/trace operation binding, not physical-source production.
The C-projectors are the charged-lepton boundary projectors, not quark roots.
Source-owned preparation/detection fibres and their original constructors
are received; no arbitrary weak label or final CN/OccN certificate is used.
Raw incidences are BEFORE the full rooted-signature duplicate quotient.
They are not asserted distinct physical roots or in bijection with I.
Original recorded status, diagnostics, history, authority and admission are
retained. A computed matrix trace attached to an unavailable/failure record
does not change that record or certify a successful physical answer.
-/
noncomputable section
namespace AASC.SMOriginalNeutralSourceRoot

open Matrix
open AASCKleinGordon.StructuralSM.GenerationPacket
set_option autoImplicit false

universe u v w x
variable {I : Type u} [Fintype I] [DecidableEq I]

/-- The ORIGINAL received source-owned neutral weak inventory at one target.
The endpoint-to-channel maps are the source's original weak preparation and
detection constructors on its C-intrinsic endpoints. They are not a license
or source-existence theorem. No matching with an independent reader is assumed. -/
structure OriginalWeakSource (I : Type u) [Fintype I] [DecidableEq I] where
  Domain : Type v
  domain : Domain
  Target : Domain → Type w
  target : Target domain
  NeutralPreparation : LeptonEndpoint I → Type x
  NeutralDetection : LeptonEndpoint I → Type x
  prepare : (endpoint : LeptonEndpoint I) → NeutralPreparation endpoint
  detect : (endpoint : LeptonEndpoint I) → NeutralDetection endpoint

/-- All raw source incidences are retained, including different original
realizations over one projector. No graph-of-a-chosen-label quotient. -/
structure RawIncidence (s : OriginalWeakSource I) where
  endpoint : LeptonEndpoint I
  preparation : s.NeutralPreparation endpoint
  detection : s.NeutralDetection endpoint

structure RootedSignature (s : OriginalWeakSource I) where
  target : s.Target s.domain
  endpoint : LeptonEndpoint I
  preparation : s.NeutralPreparation endpoint
  detection : s.NeutralDetection endpoint

def rootedSignature {s : OriginalWeakSource I} (r : RawIncidence s) : RootedSignature s :=
  ⟨s.target, r.endpoint, r.preparation, r.detection⟩

def originalIncidence (s : OriginalWeakSource I) (endpoint : LeptonEndpoint I) :
    RawIncidence s := ⟨endpoint, s.prepare endpoint, s.detect endpoint⟩

def originalRootMap (s : OriginalWeakSource I) (i : I) : RawIncidence s :=
  originalIncidence s (leptonEndpointEquiv i)

theorem rooted_signature_retains_all_incidence_data (s : OriginalWeakSource I) :
    Function.Injective (rootedSignature (s := s)) := by
  intro r q h
  have recovered := congrArg
    (fun z : RootedSignature s =>
      (⟨z.endpoint, z.preparation, z.detection⟩ : RawIncidence s)) h
  exact recovered

theorem original_incidence_uses_source_constructors (s : OriginalWeakSource I)
    (endpoint : LeptonEndpoint I) :
    rootedSignature (originalIncidence s endpoint) =
      ⟨s.target, endpoint, s.prepare endpoint, s.detect endpoint⟩ := rfl

theorem original_root_projector (s : OriginalWeakSource I) (i : I) :
    (originalRootMap s i).endpoint.projector = lineProjector i := rfl

theorem original_root_map_injective (s : OriginalWeakSource I) :
    Function.Injective (originalRootMap s) := by
  intro i j h
  have sameEndpoint := congrArg (fun r : RawIncidence s => r.endpoint) h
  exact leptonEndpointEquiv.injective sameEndpoint

/-- Actual source protocol operands. Times/history are uses, not root names. -/
structure Protocol (s : OriginalWeakSource I) where
  preparationRoot : RawIncidence s
  detectionRoot : RawIncidence s
  massScale : ℝ
  length : ℝ
  energy : ℝ

def originalProtocol (s : OriginalWeakSource I) (i j : I) (μ L E : ℝ) : Protocol s :=
  ⟨originalRootMap s i, originalRootMap s j, μ, L, E⟩

/-- C and U are the existing SAME constructed packet. No response callback. -/
def chargedBoundaryResponse (_s : OriginalWeakSource I) : Matrix I I ℂ := leptonResponse

def propagation {s : OriginalWeakSource I} (p : Protocol s) : Matrix I I ℂ :=
  neutralFlow (boundaryTime p.massScale p.length p.energy)

def nativeAction {s : OriginalWeakSource I} (p : Protocol s) : Matrix I I ℂ :=
  p.detectionRoot.endpoint.projector * propagation p *
    p.preparationRoot.endpoint.projector * star (propagation p)

def computedTrace {s : OriginalWeakSource I} (p : Protocol s) : ℂ :=
  (nativeAction p).trace

def MathematicalDomain {s : OriginalWeakSource I} (p : Protocol s) : Prop :=
  0 < p.massScale ∧ 0 < p.energy

theorem source_endpoints_are_C_intrinsic {s : OriginalWeakSource I} (p : Protocol s) :
    IntrinsicRoot (chargedBoundaryResponse s) p.preparationRoot.endpoint.projector ∧
    IntrinsicRoot (chargedBoundaryResponse s) p.detectionRoot.endpoint.projector :=
  ⟨p.preparationRoot.endpoint.intrinsic, p.detectionRoot.endpoint.intrinsic⟩

theorem actual_protocol_uses_same_packet {s : OriginalWeakSource I} (p : Protocol s) :
    nativeAction p = p.detectionRoot.endpoint.projector *
      neutralFlow (boundaryTime p.massScale p.length p.energy) *
      p.preparationRoot.endpoint.projector *
      star (neutralFlow (boundaryTime p.massScale p.length p.energy)) := rfl

/-- Original source-use relations at the ACTUAL protocol and full record.
Recorded and Admitted are independent source relations, not determined from
matrix evaluation or the negation of a mathematical-domain test. -/
structure OriginalUseSchema (s : OriginalWeakSource I) where
  Status : Type v
  Diagnostic : Type w
  History : Type x
  Authority : Type x
  Recorded : Protocol s → Status → List Diagnostic → History → Authority → Type x
  Admitted : Protocol s → Status → List Diagnostic → History → Authority → Prop

structure RecordedUse {s : OriginalWeakSource I} (k : OriginalUseSchema s)
    (p : Protocol s) where
  status : k.Status
  diagnostics : List k.Diagnostic
  history : k.History
  authority : k.Authority
  actualRecord : k.Recorded p status diagnostics history authority

def SourceAdmitted {s : OriginalWeakSource I} {k : OriginalUseSchema s}
    {p : Protocol s} (r : RecordedUse k p) : Prop :=
  k.Admitted p r.status r.diagnostics r.history r.authority

/-- Augmentation, not replacement, of the entire original source record. -/
structure ObservedUse {s : OriginalWeakSource I} (k : OriginalUseSchema s)
    (p : Protocol s) where
  original : RecordedUse k p
  scalar : ℂ

def observe {s : OriginalWeakSource I} {k : OriginalUseSchema s} {p : Protocol s}
    (r : RecordedUse k p) : ObservedUse k p := ⟨r, computedTrace p⟩

theorem observation_retains_entire_original_record {s : OriginalWeakSource I}
    {k : OriginalUseSchema s} {p : Protocol s} (r : RecordedUse k p) :
    (observe r).original = r := rfl

theorem observation_retains_original_admission {s : OriginalWeakSource I}
    {k : OriginalUseSchema s} {p : Protocol s} (r : RecordedUse k p) :
    SourceAdmitted (observe r).original ↔ SourceAdmitted r := Iff.rfl

theorem observation_retains_original_status_and_authority {s : OriginalWeakSource I}
    {k : OriginalUseSchema s} {p : Protocol s} (r : RecordedUse k p) :
    (observe r).original.status = r.status ∧
      (observe r).original.authority = r.authority ∧
      (observe r).original.history = r.history ∧
      (observe r).original.diagnostics = r.diagnostics := ⟨rfl, rfl, rfl, rfl⟩

/-- Only an originally admitted, mathematically well-typed use is a native
source readout. A total raw matrix expression supplies neither premise. -/
def NativeReadoutGraph {s : OriginalWeakSource I} {k : OriginalUseSchema s}
    {p : Protocol s} (r : RecordedUse k p) (z : ℂ) : Prop :=
  SourceAdmitted r ∧ MathematicalDomain p ∧ computedTrace p = z

theorem admitted_original_use_has_computed_readout {s : OriginalWeakSource I}
    {k : OriginalUseSchema s} {p : Protocol s} (r : RecordedUse k p)
    (admitted : SourceAdmitted r) (domain : MathematicalDomain p) :
    NativeReadoutGraph r (observe r).scalar := ⟨admitted, domain, rfl⟩

theorem no_readout_from_unadmitted_record {s : OriginalWeakSource I}
    {k : OriginalUseSchema s} {p : Protocol s} (r : RecordedUse k p)
    (notAdmitted : ¬ SourceAdmitted r) (z : ℂ) : ¬ NativeReadoutGraph r z := by
  intro h
  exact notAdmitted h.1

theorem no_readout_outside_mathematical_domain {s : OriginalWeakSource I}
    {k : OriginalUseSchema s} {p : Protocol s} (r : RecordedUse k p)
    (notInDomain : ¬ MathematicalDomain p) (z : ℂ) : ¬ NativeReadoutGraph r z := by
  intro h
  exact notInDomain h.2.1

/-- A mathematical readback of the actual source-constructed protocol, reusing
the accepted packet theorem. It does not produce a RecordedUse or admission. -/
theorem canonical_protocol_computed_trace (s : OriginalWeakSource I)
    (i j : I) (μ L E : ℝ) :
    computedTrace (originalProtocol s i j μ L E) =
      (neutralTransferProbability (boundaryTime μ L E) i j : ℂ) :=
  neutralTransferProbability_readout (boundaryTime μ L E) i j

/-- Original record existence and admission are explicit; no reader equality
or finished neutral receipt is an input. The value comes from the SAME C/U. -/
theorem actual_admitted_source_channel_readout (s : OriginalWeakSource I)
    (k : OriginalUseSchema s) (i j : I) (μ L E : ℝ)
    (r : RecordedUse k (originalProtocol s i j μ L E))
    (admitted : SourceAdmitted r) (hμ : 0 < μ) (hE : 0 < E) :
    NativeReadoutGraph r
      (neutralTransferProbability (boundaryTime μ L E) i j : ℂ) :=
  ⟨admitted, ⟨hμ, hE⟩, canonical_protocol_computed_trace s i j μ L E⟩

end AASC.SMOriginalNeutralSourceRoot
