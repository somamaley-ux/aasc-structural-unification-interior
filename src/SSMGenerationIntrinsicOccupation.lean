import SSMGenerationBoundaryReceipt
import SSMReversalSupport

/-! Actual intrinsic spectral occupation and its role-incidence orbit.  The role
carrier is supplied independently of the receiving matrix inventory; when it is
the carrier of an accepted minimal reversal support its cardinality is derived.
This module does not identify that phase architecture with full P0 adequacy. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix
open scoped BigOperators

variable {I R : Type*} [Fintype I] [DecidableEq I]

abbrev IntrinsicAssignment (R I : Type*) [Fintype I] [DecidableEq I] := R ≃ QuarkRoot I

noncomputable def assignmentIndex (σ : IntrinsicAssignment R I) : R ≃ I :=
  σ.trans quarkRootEquiv.symm

theorem assignment_projector (σ : IntrinsicAssignment R I) (r : R) :
    (σ r).projector = lineProjector (assignmentIndex σ r) := by
  change (σ r).projector = lineProjector (quarkRootEquiv.symm (σ r))
  have h := congrArg QuarkRoot.projector (quarkRootEquiv.apply_symm_apply (σ r))
  exact h.symm

theorem assignment_exhaustive (σ : IntrinsicAssignment R I) (P : Matrix I I ℂ)
    (hP : IntrinsicRoot upResponse P) : ∃ r, (σ r).projector = P := by
  obtain ⟨r, hr⟩ := σ.surjective ⟨P, hP⟩
  exact ⟨r, congrArg QuarkRoot.projector hr⟩

theorem assignment_orthogonal (σ : IntrinsicAssignment R I) {r s : R} (h : r ≠ s) :
    (σ r).projector * (σ s).projector = 0 := by
  rw [assignment_projector, assignment_projector]
  exact lineProjector_orthogonal ((assignmentIndex σ).injective.ne h)

theorem assignment_complete [Fintype R] (σ : IntrinsicAssignment R I) :
    (∑ r : R, (σ r).projector) = 1 := by
  simp_rw [assignment_projector]
  rw [Equiv.sum_comp (assignmentIndex σ)]
  exact lineProjector_complete

/-- Re-expression of role names acts on incidence only; physical matrices and
parameters are not transformed or identified by this operation. -/
def renameAssignment (α : Equiv.Perm R) (σ : IntrinsicAssignment R I) :
    IntrinsicAssignment R I := α.symm.trans σ

@[simp] theorem renameAssignment_apply (α : Equiv.Perm R)
    (σ : IntrinsicAssignment R I) (r : R) :
    renameAssignment α σ r = σ (α.symm r) := rfl

theorem assignments_one_role_orbit (σ τ : IntrinsicAssignment R I) :
    ∃ α : Equiv.Perm R, renameAssignment α σ = τ := by
  refine ⟨σ.trans τ.symm, ?_⟩
  ext r
  simp [renameAssignment]

theorem intrinsicAssignment_nonempty_iff [Fintype R] :
    Nonempty (IntrinsicAssignment R I) ↔ Fintype.card R = Fintype.card I := by
  constructor
  · rintro ⟨σ⟩
    exact Fintype.card_congr (assignmentIndex σ)
  · intro h
    exact ⟨(Fintype.equivOfCardEq h).trans quarkRootEquiv⟩

section DerivedRoleCarrier

variable {J B : Type*} [AddCommGroup B]
variable (a : ComparisonCochain J B) (S : Set J)
variable (hS : a.MinimalReversalSupport S)

/-- The entire independently minimal support is retained, not its vertex orbit
and not a distinguished vertex.  Its finite instance is supplied by the proof. -/
noncomputable def derivedRoleFintype : Fintype S :=
  (a.minimalReversalSupport_finite S hS).fintype

theorem derivedRole_card : @Fintype.card S (derivedRoleFintype a S hS) = 3 := by
  letI := derivedRoleFintype a S hS
  simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using
    a.minimalReversalSupport_ncard S hS

include a hS in
theorem derivedRole_intrinsic_occupation_iff :
    Nonempty (IntrinsicAssignment S I) ↔ Fintype.card I = 3 := by
  letI := derivedRoleFintype a S hS
  rw [intrinsicAssignment_nonempty_iff, derivedRole_card a S hS, eq_comm]

end DerivedRoleCarrier

end AASCKleinGordon.StructuralSM.GenerationPacket
