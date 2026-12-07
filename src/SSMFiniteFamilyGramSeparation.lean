import SSMFiniteFamilyTraceWordRelations
import SSMGramSeparation

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.FiniteFamilies
variable {ι : Type*}
open MatrixGram
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

theorem bounded_synthesis_surjective (g : ι → Mat n) (k : ℕ) (x : wordSpan g k) :
    ∃ c : BoundedWord (ι := ι) k →₀ ℂ, synthesis (wordFamily g k) c=x.val := by
  have h : x.val∈LinearMap.range (synthesis (wordFamily g k)) := by
    rw [bounded_synthesis_range]
    exact x.property
  exact h

theorem boundedWordSpanEquiv_apply_synthesis (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k)) (x : wordSpan g k)
    (c : BoundedWord (ι := ι) k →₀ ℂ) (hc : synthesis (wordFamily g k) c=x.val) :
    ((boundedWordSpanEquiv g h hg hh k ht) x : Mat n)=synthesis (wordFamily h k) c := by
  simpa only [hc] using boundedWordSpanEquiv_synthesis g h hg hh k ht c

theorem boundedWordSpanEquiv_preserves_gram (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k)) (x y : wordSpan g k) :
    gram ((boundedWordSpanEquiv g h hg hh k ht x).val)
      ((boundedWordSpanEquiv g h hg hh k ht y).val)=gram x.val y.val := by
  obtain ⟨c,hc⟩ := bounded_synthesis_surjective g k x
  obtain ⟨d,hd⟩ := bounded_synthesis_surjective g k y
  rw [boundedWordSpanEquiv_apply_synthesis g h hg hh k ht x c hc,
    boundedWordSpanEquiv_apply_synthesis g h hg hh k ht y d hd,←hc,←hd]
  exact (synthesis_gram_equal _ _ (bounded_word_gram_equal g h hg hh k ht) c d).symm

theorem bounded_middle_word_gram_equal (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k+1)) (b : ι) :
    ∀ u v : BoundedWord (ι := ι) k, gram (g b*wordFamily g k u) (wordFamily g k v)=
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

end AASCKleinGordon.StructuralSM.FiniteFamilies
