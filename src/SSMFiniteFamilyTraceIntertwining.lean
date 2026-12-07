import SSMFiniteFamilyGramSeparation

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.FiniteFamilies
variable {ι : Type*}
open MatrixGram
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

theorem TraceWordsEqual.mono {g h : ι → Mat n} {L K : ℕ}
    (ht : TraceWordsEqual g h L) (hKL : K≤L) : TraceWordsEqual g h K :=
  fun w hw => ht w (hw.trans hKL)

theorem bounded_family_span (g : ι → Mat n) (k : ℕ) :
    Submodule.span ℂ (Set.range (wordFamily g k))=wordSpan g k := by
  rw [←Finsupp.range_linearCombination]
  exact bounded_synthesis_range g k

theorem left_mem_stable_span (g : ι → Mat n) (k : ℕ)
    (full : wordSpan g k=allWordSpan g) (b : ι)
    {x : Mat n} (hx : x∈wordSpan g k) : g b*x∈wordSpan g k := by
  rw [full] at hx ⊢
  apply all_mul_mem g ?_ hx
  exact Submodule.subset_span ⟨[b],by simp [word]⟩

def leftOnSpan (g : ι → Mat n) (k : ℕ) (full : wordSpan g k=allWordSpan g)
    (b : ι) : wordSpan g k →ₗ[ℂ] wordSpan g k where
  toFun x := ⟨g b*x.val,left_mem_stable_span g k full b x.property⟩
  map_add' x y := by apply Subtype.ext;exact mul_add _ _ _
  map_smul' c x := by apply Subtype.ext;exact mul_smul_comm _ _ _

theorem transport_left_gram (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k+1)) (b : ι)
    (x : wordSpan g k) (v : BoundedWord (ι := ι) k) :
    gram (g b*x.val) (wordFamily g k v)=
      gram (h b*(boundedWordSpanEquiv g h hg hh k (ht.mono (by omega)) x).val)
        (wordFamily h k v) := by
  obtain ⟨c,hc⟩ := bounded_synthesis_surjective g k x
  rw [boundedWordSpanEquiv_apply_synthesis g h hg hh k (ht.mono (by omega)) x c hc,←hc]
  exact left_synthesis_gram_equal _ _ (g b) (h b)
    (bounded_middle_word_gram_equal g h hg hh k ht b) c v

theorem boundedWordSpanEquiv_intertwines_left (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k+1))
    (fullg : wordSpan g k=allWordSpan g) (fullh : wordSpan h k=allWordSpan h)
    (b : ι) (x : wordSpan g k) :
    boundedWordSpanEquiv g h hg hh k (ht.mono (by omega)) (leftOnSpan g k fullg b x)=
      leftOnSpan h k fullh b (boundedWordSpanEquiv g h hg hh k (ht.mono (by omega)) x) := by
  apply Subtype.ext
  apply equal_of_gram_on_spanning_family (wordFamily h k)
  · rw [bounded_family_span]
    exact (boundedWordSpanEquiv g h hg hh k (ht.mono (by omega))
      (leftOnSpan g k fullg b x)).property
  · rw [bounded_family_span]
    exact (leftOnSpan h k fullh b
      (boundedWordSpanEquiv g h hg hh k (ht.mono (by omega)) x)).property
  · intro v
    have he := boundedWordSpanEquiv_preserves_gram g h hg hh k
      (ht.mono (by omega)) (leftOnSpan g k fullg b x)
      ⟨word g v.val,word_mem g v.val k v.property⟩
    rw [boundedWordSpanEquiv_word g h hg hh k (ht.mono (by omega)) v] at he
    exact he.trans (transport_left_gram g h hg hh k ht b x v)

theorem boundedWordSpanEquiv_one (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k)) :
    ((boundedWordSpanEquiv g h hg hh k ht) ⟨1,one_mem g k⟩).val=1 := by
  simpa only [word] using boundedWordSpanEquiv_word g h hg hh k ht ⟨[],Nat.zero_le k⟩

theorem word_mem_stable_span (g : ι → Mat n) (k : ℕ)
    (full : wordSpan g k=allWordSpan g) (w : List ι) : word g w∈wordSpan g k := by
  rw [full]
  exact Submodule.subset_span ⟨w,rfl⟩

theorem boundedWordSpanEquiv_every_word (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k+1))
    (fullg : wordSpan g k=allWordSpan g) (fullh : wordSpan h k=allWordSpan h)
    (w : List ι) :
    ((boundedWordSpanEquiv g h hg hh k (ht.mono (by omega)))
      ⟨word g w,word_mem_stable_span g k fullg w⟩).val=word h w := by
  induction w with
  | nil => exact boundedWordSpanEquiv_one g h hg hh k (ht.mono (by omega))
  | cons b w ih =>
    have he := congrArg Subtype.val (boundedWordSpanEquiv_intertwines_left
      g h hg hh k ht fullg fullh b ⟨word g w,word_mem_stable_span g k fullg w⟩)
    change ((boundedWordSpanEquiv g h hg hh k (ht.mono (by omega)))
      ⟨word g (b::w),_⟩).val=h b*((boundedWordSpanEquiv g h hg hh k
        (ht.mono (by omega))) ⟨word g w,_⟩).val at he
    rw [ih] at he
    exact he

end AASCKleinGordon.StructuralSM.FiniteFamilies
