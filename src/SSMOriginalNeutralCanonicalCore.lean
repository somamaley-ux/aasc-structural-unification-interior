import SSMOriginalNeutralBoundaryRecord

/-! P0 Theorem4.2/Proposition4.5 and FCGS-I Definition3.4/Theorem3.6:
the actual displayed canonical neutral boundary core. The source operation is
the original native leptonProjection, defined on C-intrinsic endpoints BEFORE
an index assignment. Its preparation/detection fibres are fibres of that
declared operator, not quotients of arbitrary physical realizations.
Source/type/role licences remain ORIGINAL inputs. Native leptonLeft typing is
not a physical-weak licence. The construction below exhausts this canonical
core and constructs jointly permitted B records on one fixed packet. It does
not establish the nonboundary original P0 duties, full JCN/CN/OccN, or N2.
-/
noncomputable section
namespace AASC.SMOriginalNeutralCanonicalCore

open Matrix
open scoped BigOperators
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASC.SMOriginalNeutralSourceRoot
open AASC.SMOriginalNeutralBoundaryUse
open AASC.SMOriginalNeutralBoundaryRecord
set_option autoImplicit false

universe u v
variable {I : Type u} [Fintype I] [DecidableEq I]

/-- The actual original native operation at an intrinsic charged-lepton
endpoint. It is not the graph of a chosen generation index. -/
def EndpointOperation (endpoint : LeptonEndpoint I) :=
  {g : OriginalFamilyGenerator I // g = .leptonProjection endpoint}

def endpointOperation (endpoint : LeptonEndpoint I) : EndpointOperation endpoint :=
  ⟨.leptonProjection endpoint, rfl⟩

/-- One actual displayed source: the common packet and native lepton-to-lepton
target are retained. This defines the canonical mathematical operator inventory;
it does not certify an arbitrary original physical permission family. -/
def canonicalSource (z : EdgePhases I) (p : OriginalFamilyParameters) :
    OriginalWeakSource I where
  Domain := EdgePhases I × OriginalFamilyParameters
  domain := (z, p)
  Target := fun _ => (EdgePhases I × OriginalFamilyParameters) × (FamilySpace × FamilySpace)
  target := ((z, p), (.leptonLeft, .leptonLeft))
  NeutralPreparation := EndpointOperation
  NeutralDetection := EndpointOperation
  prepare := endpointOperation
  detect := endpointOperation

/-- Formed from the native source inventory before defining an assignment.
No quotient of arbitrary664.RawIncidence or different packets is taken. -/
abbrev CanonicalCandidate (z : EdgePhases I) (p : OriginalFamilyParameters) :=
  RawIncidence (canonicalSource z p)

theorem endpoint_operation_actual_evaluation (z : EdgePhases I)
    (p : OriginalFamilyParameters) (endpoint : LeptonEndpoint I)
    (g : EndpointOperation endpoint) :
    evalOriginalFamilyUse z p (.generator g.val) =
      .ok (.arrow .leptonLeft .leptonLeft endpoint.projector) := by
  rw [g.property]
  rfl

theorem canonical_candidate_exhaustion (z : EdgePhases I)
    (p : OriginalFamilyParameters) (r : CanonicalCandidate z p) :
    r = originalIncidence (canonicalSource z p) r.endpoint := by
  rcases r with ⟨endpoint, ⟨g, hg⟩, ⟨f, hf⟩⟩
  cases hg
  cases hf
  rfl

/-- Source-exhaustive parametrization is PROVED, using the preexisting
C-intrinsic endpoint theorem. No CandN=image(assignment) definition is used. -/
def canonicalCandidateEquiv (z : EdgePhases I) (p : OriginalFamilyParameters) :
    I ≃ CanonicalCandidate z p where
  toFun := originalRootMap (canonicalSource z p)
  invFun := fun r => leptonEndpointEquiv.symm r.endpoint
  left_inv := fun i => leptonEndpointEquiv.symm_apply_apply i
  right_inv := fun r => by
    change originalIncidence (canonicalSource z p)
      (leptonEndpointEquiv (leptonEndpointEquiv.symm r.endpoint)) = r
    rw [leptonEndpointEquiv.apply_symm_apply]
    exact (canonical_candidate_exhaustion z p r).symm

theorem canonical_assignment_retains_source_target (z : EdgePhases I)
    (p : OriginalFamilyParameters) (i : I) :
    (rootedSignature (canonicalCandidateEquiv z p i)).target.2 =
      (.leptonLeft, .leptonLeft) := rfl

/-- The rooted signature retains the actual shared phase/mass/vacuum packet,
not only the native carrier tag. No cross-packet identification is derived. -/
theorem canonical_assignment_retains_packet (z : EdgePhases I)
    (p : OriginalFamilyParameters) (i : I) :
    (rootedSignature (canonicalCandidateEquiv z p i)).target.1 = (z, p) := rfl

theorem canonical_assignment_projector (z : EdgePhases I)
    (p : OriginalFamilyParameters) (i : I) :
    (canonicalCandidateEquiv z p i).endpoint.projector = lineProjector i := rfl

theorem canonical_assignment_orthogonal (z : EdgePhases I)
    (p : OriginalFamilyParameters) {i j : I} (h : i ≠ j) :
    (canonicalCandidateEquiv z p i).endpoint.projector *
      (canonicalCandidateEquiv z p j).endpoint.projector = 0 :=
  lineProjector_orthogonal h

theorem canonical_assignment_resolves_identity (z : EdgePhases I)
    (p : OriginalFamilyParameters) :
    (∑ i : I, (canonicalCandidateEquiv z p i).endpoint.projector) = 1 :=
  leptonEndpoint_complete

def canonicalBoundaryInput (z : EdgePhases I) (p : OriginalFamilyParameters)
    (i j : I) (L E : ℝ) : BoundaryInput (canonicalSource z p) :=
  ⟨leptonEndpointEquiv i, endpointOperation (leptonEndpointEquiv i),
   leptonEndpointEquiv j, endpointOperation (leptonEndpointEquiv j), L, E⟩

theorem canonical_input_uses_assignment (z : EdgePhases I)
    (p : OriginalFamilyParameters) (i j : I) (L E : ℝ) :
    receiveInput p (canonicalBoundaryInput z p i j L E) =
      ⟨canonicalCandidateEquiv z p i, canonicalCandidateEquiv z p j,
        p.massScale, L, E⟩ := rfl

theorem canonical_input_actual_trace (z : EdgePhases I)
    (p : OriginalFamilyParameters) (i j : I) (L E : ℝ) :
    computedTrace (receiveInput p (canonicalBoundaryInput z p i j L E)) =
      (neutralTransferProbability (boundaryTime p.massScale L E) i j : ℂ) :=
  canonical_protocol_computed_trace (canonicalSource z p) i j p.massScale L E

/-- ORIGINAL source permissions cover the stipulated boundary-call domain on
this ONE source. Permissions precede evaluation and contain neither a desired
readout nor JCN. They are not inferred from arbitrary free Auth fibres.
One common L supplies every off-diagonal positive channel, and actual appended
records are constructed for ALL calls at that same L, energy and packet.
This is the boundary part of the original assignment, not full JCN. -/
theorem constructed_complete_boundary_assignment [Nonempty I] (z : EdgePhases I)
    (p : OriginalFamilyParameters)
    {Auth : BoundaryInput (canonicalSource z p) → Type v}
    (licensed : ∀ (i j : I) (L E : ℝ), 0 < L → 0 < E →
      Auth (canonicalBoundaryInput z p i j L E))
    (history : OriginalFamilyHistory z p) (E : ℝ) (hE : 0 < E) :
    Nonempty (CanonicalCandidate z p) ∧
      Function.Bijective (canonicalCandidateEquiv z p) ∧
      (∑ i : I, (canonicalCandidateEquiv z p i).endpoint.projector) = 1 ∧
      (∀ i j : I, i ≠ j →
        (canonicalCandidateEquiv z p i).endpoint.projector *
          (canonicalCandidateEquiv z p j).endpoint.projector = 0) ∧
      ∃ (L : ℝ) (hL : 0 < L),
        (∀ i j : I, AASC.SMOriginalNeutralBoundaryUse.SourceAdmitted
          (nativeRecord z p history (canonicalBoundaryInput z p i j L E)
            (licensed i j L E hL hE))) ∧
        (∀ i j : I, i ≠ j →
          0 < neutralTransferProbability (boundaryTime p.massScale L E) i j) ∧
        (∀ i j : I,
          (nativeRecord z p history (canonicalBoundaryInput z p i j L E)
            (licensed i j L E hL hE)).status =
            .ok (.scalar
              (neutralTransferProbability (boundaryTime p.massScale L E) i j : ℂ))) := by
  obtain ⟨L, hL, positive⟩ := neutralBoundary_positive_transfer
    (I := I) p.massScale E p.massScale_pos hE
  refine ⟨Nonempty.map (canonicalCandidateEquiv z p) ‹Nonempty I›,
    (canonicalCandidateEquiv z p).bijective,
    canonical_assignment_resolves_identity z p,
    (fun _ _ h => canonical_assignment_orthogonal z p h),
    L, hL, (fun i j => native_record_admitted z p history
      (canonicalBoundaryInput z p i j L E) (licensed i j L E hL hE) hE), positive, ?_⟩
  intro i j
  rw [native_record_positive_reply z p history
    (canonicalBoundaryInput z p i j L E) (licensed i j L E hL hE) hE,
    canonical_input_actual_trace]

end AASC.SMOriginalNeutralCanonicalCore
