import SSMIndexedMinimalFamily

/-! The derived minimal-family links span every nonzero corner. Distinct
corner classes have zero off-block entries; all algebra elements are sums
of their actual compressed entries. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
universe u v
variable {n : Type u} [Fintype n] [DecidableEq n]
variable {ι : Type v}

theorem link_block_left_square
    (A : StarSubalgebra ℂ (Mat n)) (P V : ι → A)
    (hP : ∀ i, MinimalProjectionRank A (P i))
    (hV : ∀ i,
      star (V i).val*(V i).val=(P (cornerRepresentative A P hP i)).val ∧
      (V i).val*star (V i).val=(P i).val ∧
      (P i).val*(V i).val=(V i).val ∧
      (V i).val*(P (cornerRepresentative A P hP i)).val=(V i).val)
    (i j : ι) (hrep : cornerRepresentative A P hP i = cornerRepresentative A P hP j) :
    ((V i).val*star (V j).val)*star ((V i).val*star (V j).val)=(P i).val := by
  calc
    ((V i).val*star (V j).val)*star ((V i).val*star (V j).val) =
        (V i).val*(star (V j).val*(V j).val)*star (V i).val := by
          rw [star_mul, star_star]; noncomm_ring
    _ = (V i).val*(P (cornerRepresentative A P hP i)).val*star (V i).val := by
      rw [(hV j).1, hrep]
    _ = (P i).val := by rw [(hV i).2.2.2, (hV i).2.1]

theorem compressed_entry_scalar_link_block
    (A : StarSubalgebra ℂ (Mat n)) (P V : ι → A)
    (hP : ∀ i, MinimalProjectionRank A (P i))
    (hV : ∀ i,
      star (V i).val*(V i).val=(P (cornerRepresentative A P hP i)).val ∧
      (V i).val*star (V i).val=(P i).val ∧
      (P i).val*(V i).val=(V i).val ∧
      (V i).val*(P (cornerRepresentative A P hP i)).val=(V i).val)
    (x : A) (i j : ι)
    (hrep : cornerRepresentative A P hP i = cornerRepresentative A P hP j) :
    ∃ c : ℂ, (P i).val*x.val*(P j).val = c • ((V i).val*star (V j).val) := by
  have hstar : star (V j).val*(P j).val=star (V j).val := by
    simpa only [star_mul, (hP j).2.1.1] using congrArg star (hV j).2.2.1
  apply minimal_corner_span_of_partial_isometry A (P i) (P j) (hP j)
    (V i*star (V j)) (link_block_left_square A P V hP hV i j hrep)
    (by change ((V i).val*star (V j).val)*(P j).val=
          (V i).val*star (V j).val
        rw [mul_assoc, hstar])
    (P i*x*P j)
    (by change (P i).val*((P i).val*x.val*(P j).val)=
          (P i).val*x.val*(P j).val
        rw [← mul_assoc, ← mul_assoc, (hP i).2.1.2])
    (by change ((P i).val*x.val*(P j).val)*(P j).val=
          (P i).val*x.val*(P j).val
        rw [mul_assoc, (hP j).2.1.2])

theorem compressed_entry_zero_of_distinct_classes
    (A : StarSubalgebra ℂ (Mat n)) (P : ι → A)
    (hP : ∀ i, MinimalProjectionRank A (P i)) (x : A) (i j : ι)
    (hrep : cornerRepresentative A P hP i ≠ cornerRepresentative A P hP j) :
    (P i).val*x.val*(P j).val=0 := by
  by_contra hz
  have hne : P i*x*P j ≠ 0 := by
    intro hh
    exact hz (congrArg Subtype.val hh)
  have hrel : MinimalCornerRelated A (P i) (P j) := by
    refine ⟨P i*x*P j, hne, ?_, ?_⟩
    · change (P i).val*((P i).val*x.val*(P j).val)=
        (P i).val*x.val*(P j).val
      rw [← mul_assoc, ← mul_assoc, (hP i).2.1.2]
    · change ((P i).val*x.val*(P j).val)*(P j).val=
        (P i).val*x.val*(P j).val
      rw [mul_assoc, (hP j).2.1.2]
  exact hrep (cornerRepresentative_eq_of_related A P hP i j hrel)

theorem full_compressed_entry_expansion [Fintype ι]
    (A : StarSubalgebra ℂ (Mat n)) (P : ι → A) (hsum : ∑ i, P i=1) (x : A) :
    x = ∑ i, ∑ j, P i*x*P j := by
  calc
    x = (∑ i, P i)*x*(∑ j, P j) := by rw [hsum]; simp
    _ = ∑ i, ∑ j, P i*x*P j := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

end AASCKleinGordon.StructuralSM.UnitaryImplementation
