import SSMWholeSourceReindexedUses
import SSMChargedLawCoordinatePacket

/-! The actual neutral inventory at every marking is formed from the
TRANSPORTED fixed charged-lepton response, not the different native diagonal
that a fresh enumeration might create. The comparison constraint already
formed the root before this receipt is applied. -/

noncomputable section
namespace AASCKleinGordon.StructuralSM.AnonymousNeutral
open GenerationPacket WholeSource Matrix Classical
open scoped BigOperators
variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

theorem marked_lineProjector (mark : I ≃ T) (i : I) :
    matrixMap mark (lineProjector i) = lineProjector (mark i) := by
  change (Matrix.single i i (1 : ℂ)).submatrix mark.symm mark.symm =
    Matrix.single (mark i) (mark i) 1
  exact Matrix.submatrix_single_equiv mark.symm mark.symm i i (1 : ℂ)

theorem marked_leptonResponse_diagonal (mark : I ≃ T) :
    matrixMap mark (leptonResponse (I := I)) =
      Matrix.diagonal (fun j => (leptonEigenvalue (mark.symm j) : ℂ)) := by
  change (Matrix.diagonal (fun i : I => (leptonEigenvalue i : ℂ))).submatrix
    mark.symm mark.symm = _
  simpa only [Function.comp_def] using
      Matrix.submatrix_diagonal_equiv (fun i : I => (leptonEigenvalue i : ℂ)) mark.symm

theorem marked_intrinsic_inventory_exact (mark : I ≃ T) (P : Matrix T T ℂ) :
    IntrinsicRoot (matrixMap mark (leptonResponse (I := I))) P ↔
      ∃ i : I, P = matrixMap mark (lineProjector i) := by
  rw [marked_leptonResponse_diagonal,
    intrinsicRoot_diagonal_iff _ (fun j k h => mark.symm.injective
      (leptonEigenvalue_injective (Complex.ofReal_injective h)))]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨mark.symm j, by rw [marked_lineProjector, mark.apply_symm_apply]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨mark i, marked_lineProjector mark i⟩

/-- The spectral inventory of this actual transported C only. It does not
identify whole packets with different source, phase or mass/vacuum records. -/
def MarkedNeutralInventory (mark : I ≃ T) :=
  {P : Matrix T T ℂ // IntrinsicRoot (matrixMap mark (leptonResponse (I := I))) P}

def markedInventoryEquiv (mark : I ≃ T) : I ≃ MarkedNeutralInventory mark :=
  Equiv.ofBijective
    (fun i => ⟨matrixMap mark (lineProjector i),
      (marked_intrinsic_inventory_exact mark _).mpr ⟨i, rfl⟩⟩) (by
      constructor
      · intro i j h
        exact lineProjector_injective ((matrixMap mark).injective (congrArg Subtype.val h))
      · intro P
        obtain ⟨i, hi⟩ := (marked_intrinsic_inventory_exact mark P.val).mp P.property
        exact ⟨i, Subtype.ext hi.symm⟩)

@[simp] theorem marked_inventory_projector (mark : I ≃ T) (i : I) :
    (markedInventoryEquiv mark i).val = matrixMap mark (lineProjector i) := rfl

theorem marked_inventory_orthogonal (mark : I ≃ T) {i j : I} (h : i ≠ j) :
    (markedInventoryEquiv mark i).val * (markedInventoryEquiv mark j).val = 0 := by
  change matrixMap mark (lineProjector i) * matrixMap mark (lineProjector j) = 0
  rw [← map_mul, lineProjector_orthogonal h, map_zero]

theorem marked_inventory_complete (mark : I ≃ T) :
    (∑ i : I, (markedInventoryEquiv mark i).val) = 1 := by
  change (∑ i : I, matrixMap mark (lineProjector i)) = 1
  rw [← map_sum, lineProjector_complete, map_one]

theorem actual_marked_neutral_readout (mark : I ≃ T) (μ L E : ℝ) (i j : I) :
    ((markedInventoryEquiv mark j).val *
      matrixMap mark (neutralMassSourceFlow (neutralMajoranaMass μ) L E) *
      (markedInventoryEquiv mark i).val *
      star (matrixMap mark (neutralMassSourceFlow (neutralMajoranaMass μ) L E))).trace =
        (neutralTransferProbability (boundaryTime μ L E) i j : ℂ) := by
  simp only [marked_inventory_projector, matrixMap_star, ← map_mul, matrixMap_trace]
  rw [neutralMassSourceFlow_original]
  exact neutralTransferProbability_readout _ i j

section ConstraintFormedRoot
variable {J : Type*} {a : ComparisonCochain J PhaseAdditive}

theorem constraint_formed_packet_actual_weakCP_violation (model : MinimalArchitecture a) :
    ¬ YukawaWeakCP (uniformDiracPair (originalPhases model)) := by
  letI : Nonempty (RootCarrier model) :=
    Fintype.card_pos_iff.mp (by rw [rootCarrier_card]; decide)
  exact (accepted_live_iff_actual_yukawa_weakCP_violation (restrictedComparison model)).mp
    (restrictedComparison_live model)

theorem neutral_marked_inventory_card_derived (model : MinimalArchitecture a)
    (mark : RootCarrier model ≃ T) : Nat.card (MarkedNeutralInventory mark) = 3 := by
  rw [Nat.card_congr (markedInventoryEquiv mark).symm, Nat.card_eq_fintype_card,
    rootCarrier_card]

theorem freely_variable_charged_packet_counts_after_root (model : MinimalArchitecture a) :
    Fintype.card (PreformedLaw.ChargedCoordinate (RootCarrier model)) = 27 ∧
    Fintype.card (PreformedLaw.RealChargedCoordinate (RootCarrier model)) = 54 := by
  rw [PreformedLaw.complex_charged_coordinate_card,
    PreformedLaw.real_charged_coordinate_card, rootCarrier_card]
  norm_num

end ConstraintFormedRoot
end AASCKleinGordon.StructuralSM.AnonymousNeutral
