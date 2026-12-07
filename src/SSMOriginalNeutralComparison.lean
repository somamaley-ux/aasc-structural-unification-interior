import SSMOriginalNeutralCanonicalCore
import SSMGenerationLinkedNeutralBasis

/-! P0 Def2.1/section2.1 and Th4.2/Props4.3,4.5; FCGS-I Def3.5 and
Lemmas4.2-4.4. Transport the ORIGINAL quark comparison questions through the
proved canonical C-boundary root index. Quark A-projectors and lepton
C-projectors remain distinct typed operands. This is structural index transport,
not a physical quark/lepton pairing or an identification of comparison phases
with neutral-propagation phases. Full JCN/CN/OccN is not assumed or concluded.

The native seed actually evaluates the four shared charged/Weinberg maps and
pair/loop questions before appending an original boundary event. Original
permissions for the seed and boundary calls are retained, never inferred from
a matrix value. The live seed uses ONE newly constructed phase packet throughout.
The existing matrix grammar omits representation/gauge generators and general
tensor contractions; its complete histories are not the full nonmatrix P0 task.
-/
noncomputable section
namespace AASC.SMOriginalNeutralComparison

open Matrix
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASC.SMOriginalNeutralCanonicalCore
open AASC.SMOriginalNeutralBoundaryUse
open AASC.SMOriginalNeutralBoundaryRecord
set_option autoImplicit false

universe u v w
variable {I : Type u} [Fintype I] [DecidableEq I]

def rootIndex (z : EdgePhases I) (p : OriginalFamilyParameters)
    (r : CanonicalCandidate z p) : I := (canonicalCandidateEquiv z p).symm r

theorem root_index_apply (z : EdgePhases I) (p : OriginalFamilyParameters) (i : I) :
    rootIndex z p (canonicalCandidateEquiv z p i) = i :=
  (canonicalCandidateEquiv z p).symm_apply_apply i

/-- A structural index comparison. It licenses no physical transport between
arbitrary different phase packets. Faithful phase equivalence is proved below. -/
def candidateReindex (z w : EdgePhases I) (p : OriginalFamilyParameters) :
    CanonicalCandidate z p ≃ CanonicalCandidate w p :=
  (canonicalCandidateEquiv z p).symm.trans (canonicalCandidateEquiv w p)

theorem root_index_reindex (z w : EdgePhases I) (p : OriginalFamilyParameters)
    (r : CanonicalCandidate z p) :
    rootIndex w p (candidateReindex z w p r) = rootIndex z p r :=
  (canonicalCandidateEquiv w p).symm_apply_apply _

def quarkOperand (z : EdgePhases I) (p : OriginalFamilyParameters)
    (r : CanonicalCandidate z p) : QuarkRoot I := quarkRootEquiv (rootIndex z p r)

theorem quark_operand_projector (z : EdgePhases I) (p : OriginalFamilyParameters)
    (r : CanonicalCandidate z p) :
    (quarkOperand z p r).projector = lineProjector (rootIndex z p r) := rfl

def pairQuestion (z : EdgePhases I) (p : OriginalFamilyParameters)
    (r s : CanonicalCandidate z p) : OriginalFamilyUse I :=
  .generator (.pair (rootIndex z p r) (rootIndex z p s))

def loopQuestion (z : EdgePhases I) (p : OriginalFamilyParameters)
    (r s t : CanonicalCandidate z p) : OriginalFamilyUse I :=
  .generator (.triangle (rootIndex z p r) (rootIndex z p s) (rootIndex z p t))

def pairValue (z : EdgePhases I) (p : OriginalFamilyParameters)
    (r s : CanonicalCandidate z p) : ℂ :=
  ((quarkOperand z p r).projector * uniformChargedResponse z *
    (quarkOperand z p s).projector * uniformChargedResponse z).trace

def loopValue (z : EdgePhases I) (p : OriginalFamilyParameters)
    (r s t : CanonicalCandidate z p) : ℂ :=
  ((quarkOperand z p r).projector * uniformChargedResponse z *
    (quarkOperand z p s).projector * uniformChargedResponse z *
    (quarkOperand z p t).projector * uniformChargedResponse z).trace

theorem loop_value_indices (z : EdgePhases I) (p : OriginalFamilyParameters)
    (r s t : CanonicalCandidate z p) :
    loopValue z p r s t =
      (lineProjector (rootIndex z p r) * uniformChargedResponse z *
        lineProjector (rootIndex z p s) * uniformChargedResponse z *
        lineProjector (rootIndex z p t) * uniformChargedResponse z).trace := rfl

/-- Retains the TARGET packet w; only the indices are transported from z. -/
theorem loop_value_reindex (z w : EdgePhases I) (p : OriginalFamilyParameters)
    (r s t : CanonicalCandidate z p) :
    loopValue w p (candidateReindex z w p r) (candidateReindex z w p s)
      (candidateReindex z w p t) =
      (lineProjector (rootIndex z p r) * uniformChargedResponse w *
        lineProjector (rootIndex z p s) * uniformChargedResponse w *
        lineProjector (rootIndex z p t) * uniformChargedResponse w).trace := by
  rw [loop_value_indices, root_index_reindex, root_index_reindex, root_index_reindex]

theorem loop_value_on_assignment (z : EdgePhases I) (p : OriginalFamilyParameters)
    (i j k : I) :
    loopValue z p (canonicalCandidateEquiv z p i) (canonicalCandidateEquiv z p j)
      (canonicalCandidateEquiv z p k) =
      (lineProjector i * uniformChargedResponse z * lineProjector j *
        uniformChargedResponse z * lineProjector k * uniformChargedResponse z).trace := by
  rw [loop_value_indices, root_index_apply, root_index_apply, root_index_apply]

theorem pair_question_actual (z : EdgePhases I) (p : OriginalFamilyParameters)
    (r s : CanonicalCandidate z p) :
    evalOriginalFamilyUse z p (pairQuestion z p r s) = .ok (.scalar (pairValue z p r s)) := rfl

theorem pair_complete (z : EdgePhases I) (p : OriginalFamilyParameters)
    {r s : CanonicalCandidate z p} (h : r ≠ s) : pairValue z p r s = 1 :=
  uniform_pair_readout z ((canonicalCandidateEquiv z p).symm.injective.ne h)

theorem loop_question_actual (z : EdgePhases I) (p : OriginalFamilyParameters)
    (r s t : CanonicalCandidate z p) :
    evalOriginalFamilyUse z p (loopQuestion z p r s t) =
      .ok (.scalar (loopValue z p r s t)) := rfl

theorem loop_phase_actual (z : EdgePhases I) (p : OriginalFamilyParameters)
    {r s t : CanonicalCandidate z p} (hrs : r ≠ s) (hst : s ≠ t) (htr : t ≠ r) :
    loopValue z p r s t =
      trianglePhase z (rootIndex z p r) (rootIndex z p s) (rootIndex z p t) :=
  uniform_triangle_readout z ((canonicalCandidateEquiv z p).symm.injective.ne hrs)
    ((canonicalCandidateEquiv z p).symm.injective.ne hst)
    ((canonicalCandidateEquiv z p).symm.injective.ne htr)

/-- Only the specified original phase-question family is compared here.
No equality of full physical source signatures is asserted. -/
def SameLoopAnswers (z w : EdgePhases I) (p : OriginalFamilyParameters) : Prop :=
  ∀ r s t : CanonicalCandidate z p, r ≠ s → s ≠ t → t ≠ r →
    loopValue z p r s t = loopValue w p
      (candidateReindex z w p r) (candidateReindex z w p s) (candidateReindex z w p t)

theorem faithful_phase_quotient [Nonempty I] (z w : EdgePhases I)
    (p : OriginalFamilyParameters) (hz : ∀ i, z.value i i = 1)
    (hw : ∀ i, w.value i i = 1) :
    VertexGaugeEquivalent z w ↔ SameLoopAnswers z w p := by
  constructor
  · intro equivalent r s t hrs hst htr
    have same := (vertexGauge_iff_actual_triangle_readouts z w hz hw).mp equivalent
    calc
      loopValue z p r s t = _ := loop_value_indices z p r s t
      _ = _ := same (rootIndex z p r) (rootIndex z p s) (rootIndex z p t)
        ((canonicalCandidateEquiv z p).symm.injective.ne hrs)
        ((canonicalCandidateEquiv z p).symm.injective.ne hst)
        ((canonicalCandidateEquiv z p).symm.injective.ne htr)
      _ = _ := (loop_value_reindex z w p r s t).symm
  · intro same
    apply (vertexGauge_iff_actual_triangle_readouts z w hz hw).mpr
    intro i j k hij hjk hki
    have answers := same (canonicalCandidateEquiv z p i) (canonicalCandidateEquiv z p j)
      (canonicalCandidateEquiv z p k)
      ((canonicalCandidateEquiv z p).injective.ne hij)
      ((canonicalCandidateEquiv z p).injective.ne hjk)
      ((canonicalCandidateEquiv z p).injective.ne hki)
    calc
      _ = loopValue z p (canonicalCandidateEquiv z p i)
        (canonicalCandidateEquiv z p j) (canonicalCandidateEquiv z p k) :=
          (loop_value_on_assignment z p i j k).symm
      _ = _ := answers
      _ = _ := by
        rw [loop_value_reindex, root_index_apply, root_index_apply, root_index_apply]

/-- Temporary constructional witness on any independently supplied distinct
triple. This neither fixes a count nor selects an empirical marking. -/
def omegaPhases (i j : I) (hij : i ≠ j) : EdgePhases I :=
  singleEdgePhases i j hij Complex.I (by simp)

omit [Fintype I] in
theorem omega_phases_normalized (i j : I) (hij : i ≠ j) :
    ∀ a, (omegaPhases i j hij).value a a = 1 := by
  intro a
  change (if a = i ∧ a = j then Complex.I
    else if a = j ∧ a = i then star Complex.I else 1) = 1
  have first : ¬ (a = i ∧ a = j) := by
    rintro ⟨rfl, h⟩
    exact hij h
  have second : ¬ (a = j ∧ a = i) := by
    rintro ⟨rfl, h⟩
    exact hij h.symm
  rw [if_neg first, if_neg second]

theorem omega_loop_constructed (p : OriginalFamilyParameters) (i j k : I)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    loopValue (omegaPhases i j hij) p
      (canonicalCandidateEquiv (omegaPhases i j hij) p i)
      (canonicalCandidateEquiv (omegaPhases i j hij) p j)
      (canonicalCandidateEquiv (omegaPhases i j hij) p k) = Complex.I := by
  rw [loop_phase_actual (omegaPhases i j hij) p
    ((canonicalCandidateEquiv _ p).injective.ne hij)
    ((canonicalCandidateEquiv _ p).injective.ne hjk)
    ((canonicalCandidateEquiv _ p).injective.ne hki)]
  simpa only [rootIndex, Equiv.symm_apply_apply, trianglePhase, omegaPhases] using
    singleEdgePhases_triangle i j k hij hjk hki Complex.I (by simp)

theorem omega_not_weakCP (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    ¬ ResponseWeakCP (omegaPhases i j hij) := by
  letI : Nonempty I := ⟨i⟩
  intro cp
  have h := (responseWeakCP_iff_real_triangles (omegaPhases i j hij)
    (omega_phases_normalized i j hij)).mp cp i j k
  have phase : trianglePhase (omegaPhases i j hij) i j k = Complex.I :=
    singleEdgePhases_triangle i j k hij hjk hki Complex.I (by simp)
  rw [phase] at h
  norm_num at h

/-- Actual independent original M/F/Ω questions, before their permissions or
outcomes are received. No representation/gauge or tensor generator is invented. -/
def seedQuestions (z : EdgePhases I) (p : OriginalFamilyParameters)
    (r s t : CanonicalCandidate z p) : List (OriginalFamilyUse I) :=
  [.generator .up, .generator .down, .generator .chargedLepton, .generator .weinberg,
    pairQuestion z p r s, loopQuestion z p r s t]

def seedHistory (z : EdgePhases I) (p : OriginalFamilyParameters)
    (before : OriginalFamilyHistory z p) (r s t : CanonicalCandidate z p) :
    OriginalFamilyHistory z p :=
  (seedQuestions z p r s t).foldl OriginalFamilyHistory.append before

theorem seed_history_entries (z : EdgePhases I) (p : OriginalFamilyParameters)
    (before : OriginalFamilyHistory z p) (r s t : CanonicalCandidate z p) :
    originalFamilyEntries z p (seedHistory z p before r s t) =
      originalFamilyEntries z p before ++
        (seedQuestions z p r s t).map (evaluateOriginalFamilyEvent z p) := by
  simp [seedHistory, seedQuestions, originalFamilyEntries, List.append_assoc]

theorem seed_history_prefix (z : EdgePhases I) (p : OriginalFamilyParameters)
    (before : OriginalFamilyHistory z p) (r s t : CanonicalCandidate z p) :
    (originalFamilyEntries z p before).IsPrefix
      (originalFamilyEntries z p (seedHistory z p before r s t)) :=
  ⟨_, (seed_history_entries z p before r s t).symm⟩

/-- Reuses057's FULL existing-matrix-grammar history theorem, including any
next finite expression. No first-failure-index or different-packet claim. -/
theorem seed_any_next_transport (z : EdgePhases I) (p : OriginalFamilyParameters)
    (before : OriginalFamilyHistory z p) (r s t : CanonicalCandidate z p)
    (F : OriginalFamilyBasis I) (next : OriginalFamilyUse I) :
    originalFamilyEntriesInBasis z p F (.append (seedHistory z p before r s t) next) =
      (originalFamilyEntries z p (.append (seedHistory z p before r s t) next)).map
        (reexpressOriginalFamilyEvent F) :=
  original_fixed_history_linked_coordinate_square z p F _

theorem seed_next_failure_transport (z : EdgePhases I) (p : OriginalFamilyParameters)
    (F : OriginalFamilyBasis I) (next : OriginalFamilyUse I) (failure : FamilyFailure) :
    evalOriginalFamilyUseInBasis z p F.familyBasis next = .error failure ↔
      evalOriginalFamilyUse z p next = .error failure :=
  generated_family_failure_iff z F.familyBasis (originalUseFamily p next) failure

/-- Original pre-evaluation permissions for THIS specified seed, not a finished
source record, JCN, successful outcome or licence for an enlarged repertoire. -/
def SeedLicences (z : EdgePhases I) (p : OriginalFamilyParameters)
    (r s t : CanonicalCandidate z p) (Auth : OriginalFamilyUse I → Type v) :=
  (e : OriginalFamilyUse I) → e ∈ seedQuestions z p r s t → Auth e

/--666's actual record constructor retains both original seed permissions and
the boundary permission. No new free record or successful-value fields. -/
def seededBoundaryRecord (z : EdgePhases I) (p : OriginalFamilyParameters)
    (before : OriginalFamilyHistory z p) (r s t : CanonicalCandidate z p)
    {Auth : OriginalFamilyUse I → Type v}
    {BoundaryAuth : BoundaryInput (canonicalSource z p) → Type w}
    (licences : SeedLicences z p r s t Auth)
    (q : BoundaryInput (canonicalSource z p)) (authority : BoundaryAuth q) :
    SourceRecord (nativeRecords z p (fun call =>
      SeedLicences z p r s t Auth × BoundaryAuth call)) q :=
  nativeRecord z p (seedHistory z p before r s t) q (licences, authority)

theorem seeded_record_history_transport (z : EdgePhases I) (p : OriginalFamilyParameters)
    (before : OriginalFamilyHistory z p) (r s t : CanonicalCandidate z p)
    {Auth : OriginalFamilyUse I → Type v}
    {BoundaryAuth : BoundaryInput (canonicalSource z p) → Type w}
    (licences : SeedLicences z p r s t Auth)
    (q : BoundaryInput (canonicalSource z p)) (authority : BoundaryAuth q)
    (F : OriginalFamilyBasis I) :
    originalFamilyEntriesInBasis z p F
      (seededBoundaryRecord z p before r s t licences q authority).history.1 =
      (originalFamilyEntries z p
        (seededBoundaryRecord z p before r s t licences q authority).history.1).map
          (reexpressOriginalFamilyEvent F) :=
  seed_any_next_transport z p before r s t F (boundaryExpression q)

theorem seed_permissions_retained (z : EdgePhases I) (p : OriginalFamilyParameters)
    (before : OriginalFamilyHistory z p) (r s t : CanonicalCandidate z p)
    {Auth : OriginalFamilyUse I → Type v}
    {BoundaryAuth : BoundaryInput (canonicalSource z p) → Type w}
    (licences : SeedLicences z p r s t Auth)
    (q : BoundaryInput (canonicalSource z p)) (authority : BoundaryAuth q) :
    (seededBoundaryRecord z p before r s t licences q authority).authority.2.1 = licences ∧
      (seededBoundaryRecord z p before r s t licences q authority).authority.2.2 = authority :=
  ⟨rfl, rfl⟩

/-- The live Ω packet is constructed FIRST. Every M/F/Ω event and B call uses
that exact zΩ and p. The Ω and B permissions are original conditional inputs,
actually retained in the constructed record. No permission, bridge licence,
full R/Q/W ledger, JCN or physical weak-CP interpretation is inferred here. -/
theorem constructed_live_matrix_seed (p : OriginalFamilyParameters) (i j k : I)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (before : OriginalFamilyHistory (omegaPhases i j hij) p)
    {Auth : OriginalFamilyUse I → Type v}
    {BoundaryAuth : BoundaryInput (canonicalSource (omegaPhases i j hij) p) → Type w}
    (licences : SeedLicences (omegaPhases i j hij) p
      (canonicalCandidateEquiv (omegaPhases i j hij) p i)
      (canonicalCandidateEquiv (omegaPhases i j hij) p j)
      (canonicalCandidateEquiv (omegaPhases i j hij) p k) Auth)
    (boundaryLicences : ∀ (a b : I) (L E : ℝ), 0 < L → 0 < E →
      BoundaryAuth (canonicalBoundaryInput (omegaPhases i j hij) p a b L E))
    (E : ℝ) (hE : 0 < E) :
    let z := omegaPhases i j hij
    let r := canonicalCandidateEquiv z p i
    let s := canonicalCandidateEquiv z p j
    let t := canonicalCandidateEquiv z p k
    upYukawa (I := I) * star upYukawa = upResponse ∧
      uniformChargedFactor z * star (uniformChargedFactor z) = uniformChargedResponse z ∧
      leptonYukawa (I := I) * star leptonYukawa = leptonResponse ∧
      (((p.vacuum : ℂ) ^ 2) / 2) • neutralWeinbergTensor p.massScale p.vacuum =
        neutralMajoranaMass (I := I) p.massScale ∧
      evalOriginalFamilyUse z p (pairQuestion z p r s) = .ok (.scalar 1) ∧
      evalOriginalFamilyUse z p (loopQuestion z p r s t) = .ok (.scalar Complex.I) ∧
      ¬ ResponseWeakCP z ∧
      ∃ (L : ℝ) (hL : 0 < L),
        (∀ a b : I, AASC.SMOriginalNeutralBoundaryUse.SourceAdmitted
          (seededBoundaryRecord z p before r s t licences
            (canonicalBoundaryInput z p a b L E) (boundaryLicences a b L E hL hE))) ∧
        (∀ a b : I, a ≠ b →
          0 < neutralTransferProbability (boundaryTime p.massScale L E) a b) ∧
        (∀ a b : I,
          (originalFamilyEntries z p before).IsPrefix
            (originalFamilyEntries z p
              (seededBoundaryRecord z p before r s t licences
                (canonicalBoundaryInput z p a b L E)
                (boundaryLicences a b L E hL hE)).history.1)) := by
  letI : Nonempty I := ⟨i⟩
  let z := omegaPhases i j hij
  let r := canonicalCandidateEquiv z p i
  let s := canonicalCandidateEquiv z p j
  let t := canonicalCandidateEquiv z p k
  have base := constructed_complete_boundary_assignment z p
    (Auth := fun q => SeedLicences z p r s t Auth × BoundaryAuth q)
    (fun a b L E hL energy => (licences, boundaryLicences a b L E hL energy))
    (seedHistory z p before r s t) E hE
  obtain ⟨_, _, _, _, L, hL, admitted, positive, _⟩ := base
  refine ⟨upYukawa_receipt, uniformChargedFactor_receipt z, leptonYukawa_receipt,
    neutralWeinbergTensor_mass_receipt p.massScale p.vacuum (ne_of_gt p.vacuum_pos),
    ?_, ?_, omega_not_weakCP i j k hij hjk hki, L, hL, admitted, positive, ?_⟩
  · rw [pair_question_actual, pair_complete z p ((canonicalCandidateEquiv z p).injective.ne hij)]
  · rw [loop_question_actual, omega_loop_constructed p i j k hij hjk hki]
  · intro a b
    exact (seed_history_prefix z p before r s t).trans
      (native_record_preserves_history_prefix z p
        (s := canonicalSource z p)
        (Auth := fun q : BoundaryInput (canonicalSource z p) =>
          SeedLicences z p r s t Auth × BoundaryAuth q)
        (seedHistory z p before r s t)
        (canonicalBoundaryInput z p a b L E) (licences, boundaryLicences a b L E hL hE))

end AASC.SMOriginalNeutralComparison
