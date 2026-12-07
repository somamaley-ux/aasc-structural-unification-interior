import SSMSourceQualifiedAnchorCentralizer

/-! An actual coefficient-stratum stabilizer of the full quark U(I)^3 action.
Simple anchor, nonzero second-Gram links and full rank are raw tensor facts.
The common phase is constructed from unitarity and every fixed triple is proved
to be that phase. No numerical coupling, source licence, anomaly or theta
transport is inferred, and no singular-stratum classification is claimed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open Matrix
open AASCKleinGordon.StructuralSM Flavor MatrixGram
variable {I : Type*} [Fintype I] [DecidableEq I]

def scalarPhase (z : unitary ℂ) : unitary (Mat I) :=
  ⟨diagonal (fun _ => (z : ℂ)), by
    constructor
    · rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
      change diagonal (fun _ : I => star (z : ℂ) * (z : ℂ)) = 1
      rw [z.prop.1, diagonal_one]
    · rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
      change diagonal (fun _ : I => (z : ℂ) * star (z : ℂ)) = 1
      rw [z.prop.2, diagonal_one]⟩

theorem scalar_diagonal_commutes (z : ℂ) (Y : Mat I) :
    diagonal (fun _ => z) * Y = Y * diagonal (fun _ => z) := by
  ext i j
  simp only [diagonal_mul, mul_diagonal, mul_comm]

def quarkCommonPhase (z : unitary ℂ) : FlavorGroup I :=
  (scalarPhase z, scalarPhase z, scalarPhase z)

theorem scalar_phase_fixes_matrix (z : unitary ℂ) (X : Mat I) :
    (scalarPhase (I := I) z : Mat I) * X * star (scalarPhase (I := I) z : Mat I) = X := by
  have h : (scalarPhase (I := I) z : Mat I) * X = X * (scalarPhase (I := I) z : Mat I) :=
    scalar_diagonal_commutes (z : ℂ) X
  rw [h, mul_assoc, (scalarPhase (I := I) z).prop.2, mul_one]

theorem quark_common_phase_fixes (z : unitary ℂ) (Y : YukawaPair I) :
    quarkCommonPhase (I := I) z • Y = Y := by
  apply (fixed_pair_iff (quarkCommonPhase (I := I) z) Y).mpr
  exact ⟨scalar_phase_fixes_matrix z Y.up, scalar_phase_fixes_matrix z Y.down⟩

theorem unitary_conjugate_fixed_iff_commutes (U : unitary (Mat I)) (A : Mat I) :
    conjugate U A = A ↔ (U : Mat I) * A = A * (U : Mat I) := by
  constructor
  · intro h
    have hh := congrArg (fun M : Mat I => M * (U : Mat I)) h
    simpa only [conjugate, mul_assoc, U.prop.1, mul_one] using hh
  · intro h
    simp only [conjugate, h, mul_assoc, U.prop.2, mul_one]

theorem scalar_value_of_unitary_is_phase [Nonempty I]
    (U : unitary (Mat I)) (z : ℂ) (scalar : (U : Mat I) = diagonal (fun _ => z)) :
    ∃ phase : unitary ℂ, (phase : ℂ) = z ∧ U = scalarPhase phase := by
  let base : I := Classical.choice inferInstance
  have h := congrArg (fun M : Mat I => M base base) U.prop.1
  rw [scalar, Matrix.star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal] at h
  have hz : star z * z = 1 := by simpa only [diagonal_apply_eq, one_apply_eq] using h
  let phase : unitary ℂ := ⟨z, hz, by simpa only [mul_comm] using hz⟩
  refine ⟨phase, rfl, ?_⟩
  apply Subtype.ext
  exact scalar

theorem full_rank_fixed_right_is_same_scalar (U V : unitary (Mat I))
    (Y : Mat I) (fullRank : IsUnit Y) (z : ℂ)
    (scalar : (U : Mat I) = diagonal (fun _ => z))
    (fixed : (U : Mat I) * Y * star (V : Mat I) = Y) : U = V := by
  have step : (U : Mat I) * Y = Y * (V : Mat I) := by
    have h := congrArg (fun M : Mat I => M * (V : Mat I)) fixed
    simpa only [mul_assoc, V.prop.1, mul_one] using h
  have commute : (U : Mat I) * Y = Y * (U : Mat I) := by
    rw [scalar]
    exact scalar_diagonal_commutes z Y
  apply Subtype.ext
  exact fullRank.mul_left_cancel (commute.symm.trans step)

theorem simple_linked_full_rank_quark_stabilizer [Nonempty I]
    (Y : YukawaPair I) (d : I → ℂ) (simple : Function.Injective d)
    (anchor : Y.up * star Y.up = diagonal d)
    (linked : ∀ i j, i ≠ j → (Y.down * star Y.down) i j ≠ 0)
    (upFullRank : IsUnit Y.up) (downFullRank : IsUnit Y.down)
    (g : FlavorGroup I) :
    g • Y = Y ↔ ∃ phase : unitary ℂ, g = quarkCommonPhase phase := by
  constructor
  · intro fixed
    have gramFixed (b : Bool) : conjugate g.1 (leftGrams Y b) = leftGrams Y b :=
      (acted_left_gram g Y b).symm.trans (congrArg (fun Z => leftGrams Z b) fixed)
    have hA := (unitary_conjugate_fixed_iff_commutes g.1 _).mp (gramFixed true)
    have hB := (unitary_conjugate_fixed_iff_commutes g.1 _).mp (gramFixed false)
    change (g.1 : Mat I) * (Y.up * star Y.up) =
      (Y.up * star Y.up) * (g.1 : Mat I) at hA
    rw [anchor] at hA
    obtain ⟨z, hz⟩ := simple_anchor_linked_centralizer d simple
      (Y.down * star Y.down) (g.1 : Mat I) linked hA hB
    obtain ⟨phase, _hphase, hleft⟩ := scalar_value_of_unitary_is_phase g.1 z hz
    obtain ⟨hup, hdown⟩ := (fixed_pair_iff g Y).mp fixed
    have hu := full_rank_fixed_right_is_same_scalar g.1 g.2.1 Y.up upFullRank z hz hup
    have hd := full_rank_fixed_right_is_same_scalar g.1 g.2.2 Y.down downFullRank z hz hdown
    apply Exists.intro phase
    apply Prod.ext
    · exact hleft
    · exact Prod.ext (hu.symm.trans hleft) (hd.symm.trans hleft)
  · rintro ⟨phase, rfl⟩
    exact quark_common_phase_fixes phase Y

end AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
