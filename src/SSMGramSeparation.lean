import SSMTraceWordRelations

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.MatrixGram
universe u v
variable {ι : Type u} {n : Type v} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem gram_sub_left (M N Z : Mat n) : gram (M-N) Z=gram M Z-gram N Z := by
  simp only [gram,Matrix.conjTranspose_sub,sub_mul,Matrix.trace_sub]

omit [DecidableEq n] in
theorem gram_add_right (M N Z : Mat n) : gram M (N+Z)=gram M N+gram M Z := by
  simp only [gram,mul_add,Matrix.trace_add]

theorem gram_smul_right (c : ℂ) (M N : Mat n) : gram M (c•N)=c•gram M N := by
  simp only [gram,mul_smul_comm,Matrix.trace_smul]

theorem equal_of_gram_on_spanning_family (X : ι → Mat n)
    (M N : Mat n) (hM : M∈Submodule.span ℂ (Set.range X))
    (hN : N∈Submodule.span ℂ (Set.range X))
    (h : ∀ i, gram M (X i)=gram N (X i)) : M=N := by
  have hd : M-N∈Submodule.span ℂ (Set.range X) := Submodule.sub_mem _ hM hN
  have hz : ∀ Z, Z∈Submodule.span ℂ (Set.range X) → gram (M-N) Z=0 := by
    intro Z hZ
    refine Submodule.span_induction (p:=fun Z _ => gram (M-N) Z=0) ?_ ?_ ?_ ?_ hZ
    · rintro Z ⟨i,rfl⟩
      rw [gram_sub_left,h,sub_self]
    · simp [gram]
    · intro Z W _ _ hZ hW
      rw [gram_add_right,hZ,hW,add_zero]
    · intro c Z _ hZ
      rw [gram_smul_right,hZ,smul_zero]
  exact sub_eq_zero.mp ((gram_self_eq_zero_iff _).mp (hz _ hd))

theorem left_synthesis_gram_equal (X Y : ι → Mat n) (A B : Mat n)
    (h : ∀ i j, gram (A*X i) (X j)=gram (B*Y i) (Y j))
    (c : ι →₀ ℂ) (j : ι) :
    gram (A*synthesis X c) (X j)=gram (B*synthesis Y c) (Y j) := by
  classical
  simp only [synthesis,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.mul_sum,
    mul_smul_comm,gram,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Finset.sum_mul,smul_mul_assoc,Matrix.trace_sum,Matrix.trace_smul]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun z : ℂ => star (c i)•z) (h i j)

end AASCKleinGordon.StructuralSM.MatrixGram

namespace AASCKleinGordon.StructuralSM.FiniteWords
open MatrixGram
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

theorem bounded_synthesis_surjective (g : Bool → Mat n) (k : ℕ) (x : wordSpan g k) :
    ∃ c : BoundedWord k →₀ ℂ, synthesis (wordFamily g k) c=x.val := by
  have h : x.val∈LinearMap.range (synthesis (wordFamily g k)) := by
    rw [bounded_synthesis_range]
    exact x.property
  exact h

theorem boundedWordSpanEquiv_apply_synthesis (g h : Bool → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k)) (x : wordSpan g k)
    (c : BoundedWord k →₀ ℂ) (hc : synthesis (wordFamily g k) c=x.val) :
    ((boundedWordSpanEquiv g h hg hh k ht) x : Mat n)=synthesis (wordFamily h k) c := by
  simpa only [hc] using boundedWordSpanEquiv_synthesis g h hg hh k ht c

theorem boundedWordSpanEquiv_preserves_gram (g h : Bool → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k)) (x y : wordSpan g k) :
    gram ((boundedWordSpanEquiv g h hg hh k ht x).val)
      ((boundedWordSpanEquiv g h hg hh k ht y).val)=gram x.val y.val := by
  obtain ⟨c,hc⟩ := bounded_synthesis_surjective g k x
  obtain ⟨d,hd⟩ := bounded_synthesis_surjective g k y
  rw [boundedWordSpanEquiv_apply_synthesis g h hg hh k ht x c hc,
    boundedWordSpanEquiv_apply_synthesis g h hg hh k ht y d hd,←hc,←hd]
  exact (synthesis_gram_equal _ _ (bounded_word_gram_equal g h hg hh k ht) c d).symm

theorem bounded_middle_word_gram_equal (g h : Bool → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k+1)) (b : Bool) :
    ∀ u v : BoundedWord k, gram (g b*wordFamily g k u) (wordFamily g k v)=
      gram (h b*wordFamily h k u) (wordFamily h k v) := by
  intro u v
  have hgstar : ∀ b, star (g b)=g b := fun b => hg b
  have hhstar : ∀ b, star (h b)=h b := fun b => hh b
  change Matrix.trace (star (g b*word g u.val)*word g v.val)=
    Matrix.trace (star (h b*word h u.val)*word h v.val)
  simp only [star_mul,star_word g hgstar,star_word h hhstar,hgstar,hhstar]
  rw [mul_assoc,mul_assoc]
  change Matrix.trace (word g u.val.reverse*word g (b::v.val))=
    Matrix.trace (word h u.val.reverse*word h (b::v.val))
  rw [←word_append,←word_append]
  apply ht
  simp only [List.length_append,List.length_reverse,List.length_cons]
  have hu := u.property
  have hv := v.property
  omega

end AASCKleinGordon.StructuralSM.FiniteWords
