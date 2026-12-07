import SSMProjectionCorners

/-! Finite orthogonal partial-isometry pieces assemble into an actual unitary
on the same matrix representation. The block-intertwining equation below is
an intermediate algebraic lemma, not the claimed general implementer. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
universe u v
variable {n : Type u} [Fintype n] [DecidableEq n]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]

omit [DecidableEq n] [Fintype ι] [DecidableEq ι] in
theorem partial_pieces_star_mul_zero
    (Q L : ι → Mat n) (hQ : ∀ i, star (Q i)=Q i)
    (hQL : ∀ i, Q i*L i=L i)
    (horth : ∀ i j, i ≠ j → Q i*Q j=0) (i j : ι) (hij : i ≠ j) :
    star (L i)*L j=0 := by
  have hstar : star (L i)*Q i=star (L i) := by
    simpa only [star_mul, hQ i] using congrArg star (hQL i)
  calc
    star (L i)*L j = (star (L i)*Q i)*(Q j*L j) := by rw [hstar, hQL j]
    _ = star (L i)*(Q i*Q j)*L j := by noncomm_ring
    _ = 0 := by rw [horth i j hij, mul_zero, zero_mul]

omit [DecidableEq ι] in
theorem finite_partial_pieces_unitary
    (P Q L : ι → Mat n)
    (hP : ∀ i, IsProjection (P i)) (hQ : ∀ i, IsProjection (Q i))
    (hPorth : ∀ i j, i ≠ j → P i*P j=0)
    (hQorth : ∀ i j, i ≠ j → Q i*Q j=0)
    (hLP : ∀ i, L i*P i=L i) (hQL : ∀ i, Q i*L i=L i)
    (hLL : ∀ i, star (L i)*L i=P i) (hLL' : ∀ i, L i*star (L i)=Q i)
    (hPsum : ∑ i, P i=1) (hQsum : ∑ i, Q i=1) :
    (∑ i, L i) ∈ unitary (Mat n) := by
  have hcross : ∀ i j, i ≠ j → star (L i)*L j=0 :=
    partial_pieces_star_mul_zero Q L (fun i => (hQ i).1) hQL hQorth
  have hcross' : ∀ i j, i ≠ j → L i*star (L j)=0 := by
    intro i j hij
    have hstar : P j*star (L j)=star (L j) := by
      simpa only [star_mul, (hP j).1] using congrArg star (hLP j)
    calc
      L i*star (L j) = (L i*P i)*(P j*star (L j)) := by rw [hLP i, hstar]
      _ = L i*(P i*P j)*star (L j) := by noncomm_ring
      _ = 0 := by rw [hPorth i j hij, mul_zero, zero_mul]
  constructor
  · rw [star_sum, Finset.sum_mul]
    calc
      (∑ i, star (L i)*(∑ j, L j)) = ∑ i, P i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        rw [Finset.sum_eq_single i]
        · exact hLL i
        · intro j hj hji
          exact hcross i j (Ne.symm hji)
        · simp
      _ = 1 := hPsum
  · rw [star_sum, Finset.sum_mul]
    calc
      (∑ i, L i*(∑ j, star (L j))) = ∑ i, Q i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        rw [Finset.sum_eq_single i]
        · exact hLL' i
        · intro j hj hji
          exact hcross' i j (Ne.symm hji)
        · simp
      _ = 1 := hQsum

omit [DecidableEq ι] in
theorem finite_block_intertwining
    (P Q L : ι → Mat n) (hPsum : ∑ i, P i=1) (hQsum : ∑ i, Q i=1)
    (x y : Mat n) (hblock : ∀ i j, L i*x*P j=Q i*y*L j) :
    (∑ i, L i)*x=y*(∑ i, L i) := by
  calc
    (∑ i, L i)*x = (∑ i, L i)*x*(∑ j, P j) := by rw [hPsum, mul_one]
    _ = ∑ i, ∑ j, L i*x*P j := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ i, ∑ j, Q i*y*L j := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_congr rfl (fun j hj => hblock i j)
    _ = (∑ i, Q i)*y*(∑ j, L j) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = y*(∑ j, L j) := by rw [hQsum, one_mul]

end AASCKleinGordon.StructuralSM.UnitaryImplementation
