import SSMMinimalCornerDimension
import Mathlib.Algebra.BigOperators.Fin

/-! Index the derived orthogonal minimal decomposition and choose actual
partial-isometry links to one representative in each connected corner class. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
universe u v
variable {n : Type u} [Fintype n] [DecidableEq n]

theorem exists_full_indexed_minimal_family (A : StarSubalgebra ℂ (Mat n)) :
    ∃ k : ℕ, ∃ P : Fin k → A,
      (∑ i, P i) = 1 ∧
      (∀ i, MinimalProjectionRank A (P i)) ∧
      ∀ i j, i ≠ j → (P i).val*(P j).val=0 := by
  classical
  have hone : IsProjection (1 : Mat n) := by simp [IsProjection]
  obtain ⟨l, hsum, hpair, hprops⟩ := exists_orthogonal_minimal_decomposition A 1 hone
  refine ⟨l.length, l.get, ?_, ?_, ?_⟩
  · have h := congrArg List.sum (List.ofFn_get l)
    rw [List.sum_ofFn, hsum] at h
    exact h
  · intro i
    exact (hprops (l.get i) (List.get_mem l i)).1
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hpair.rel_get_of_lt hlt
    · have h := hpair.rel_get_of_lt hgt
      have hi := (hprops (l.get i) (List.get_mem l i)).1.2.1.1
      have hj := (hprops (l.get j) (List.get_mem l j)).1.2.1.1
      simpa only [star_mul, hi, hj, star_zero] using congrArg star h

variable {ι : Type v}

def minimalFamilySetoid (A : StarSubalgebra ℂ (Mat n)) (P : ι → A)
    (hP : ∀ i, MinimalProjectionRank A (P i)) : Setoid ι where
  r i j := MinimalCornerRelated A (P i) (P j)
  iseqv := minimalCornerRelated_equivalence A P hP

def cornerRepresentative (A : StarSubalgebra ℂ (Mat n)) (P : ι → A)
    (hP : ∀ i, MinimalProjectionRank A (P i)) (i : ι) : ι :=
  Quotient.out (Quotient.mk (minimalFamilySetoid A P hP) i)

theorem cornerRepresentative_related (A : StarSubalgebra ℂ (Mat n)) (P : ι → A)
    (hP : ∀ i, MinimalProjectionRank A (P i)) (i : ι) :
    MinimalCornerRelated A (P i) (P (cornerRepresentative A P hP i)) := by
  exact Quotient.exact (s := minimalFamilySetoid A P hP)
    (Quotient.out_eq (Quotient.mk (minimalFamilySetoid A P hP) i)).symm

theorem cornerRepresentative_eq_of_related
    (A : StarSubalgebra ℂ (Mat n)) (P : ι → A)
    (hP : ∀ i, MinimalProjectionRank A (P i)) (i j : ι)
    (hij : MinimalCornerRelated A (P i) (P j)) :
    cornerRepresentative A P hP i = cornerRepresentative A P hP j := by
  exact congrArg Quotient.out (Quotient.sound hij)

theorem exists_representative_links (A : StarSubalgebra ℂ (Mat n)) (P : ι → A)
    (hP : ∀ i, MinimalProjectionRank A (P i)) :
    ∃ V : ι → A, ∀ i,
      star (V i).val*(V i).val=(P (cornerRepresentative A P hP i)).val ∧
      (V i).val*star (V i).val=(P i).val ∧
      (P i).val*(V i).val=(V i).val ∧
      (V i).val*(P (cornerRepresentative A P hP i)).val=(V i).val := by
  classical
  have hex : ∀ i, ∃ v : A,
      star v.val*v.val=(P (cornerRepresentative A P hP i)).val ∧
      v.val*star v.val=(P i).val ∧
      (P i).val*v.val=v.val ∧
      v.val*(P (cornerRepresentative A P hP i)).val=v.val := by
    intro i
    obtain ⟨x, hx, hpx, hxq⟩ := cornerRepresentative_related A P hP i
    exact exists_minimal_corner_partial_isometry A _ _ (hP i)
      (hP (cornerRepresentative A P hP i)) x hx hpx hxq
  exact ⟨fun i => Classical.choose (hex i), fun i => Classical.choose_spec (hex i)⟩

end AASCKleinGordon.StructuralSM.UnitaryImplementation
