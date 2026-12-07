import SSMFiniteFamilyTraceIntertwining

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.FiniteFamilies
variable {ι : Type*}
open MatrixGram
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

abbrev Generated (g : ι → Mat n) (hg : ∀ b, (g b).IsHermitian) :=
  wordStarAlgebra g (fun b => hg b)

def generatedWord (g : ι → Mat n) (hg : ∀ b, (g b).IsHermitian)
    (w : List ι) : Generated g hg :=
  ⟨word g w,Submodule.subset_span ⟨w,rfl⟩⟩

def generatedSpanEquiv (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k+1))
    (fullg : wordSpan g k=allWordSpan g) (fullh : wordSpan h k=allWordSpan h) :
    Generated g hg≃ₗ[ℂ]Generated h hh :=
  (LinearEquiv.ofEq (allWordSpan g) (wordSpan g k) fullg.symm).trans
    ((boundedWordSpanEquiv g h hg hh k (ht.mono (by omega))).trans
      (LinearEquiv.ofEq _ _ fullh))

theorem generatedSpanEquiv_word (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k+1))
    (fullg : wordSpan g k=allWordSpan g) (fullh : wordSpan h k=allWordSpan h)
    (w : List ι) :
    generatedSpanEquiv g h hg hh k ht fullg fullh (generatedWord g hg w)=generatedWord h hh w := by
  apply Subtype.ext
  simpa only [generatedSpanEquiv,generatedWord,LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply] using
    boundedWordSpanEquiv_every_word g h hg hh k ht fullg fullh w

def generatedLeft (g : ι → Mat n) (hg : ∀ b, (g b).IsHermitian)
    (b : ι) (x : Generated g hg) : Generated g hg :=
  generatedWord g hg [b]*x

theorem generatedSpanEquiv_left (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k+1))
    (fullg : wordSpan g k=allWordSpan g) (fullh : wordSpan h k=allWordSpan h)
    (b : ι) (x : Generated g hg) :
    generatedSpanEquiv g h hg hh k ht fullg fullh (generatedLeft g hg b x)=
      generatedLeft h hh b (generatedSpanEquiv g h hg hh k ht fullg fullh x) := by
  apply Subtype.ext
  have he := congrArg Subtype.val (boundedWordSpanEquiv_intertwines_left g h hg hh
    k ht fullg fullh b ⟨x.val,by rw [fullg];exact x.property⟩)
  simpa only [generatedSpanEquiv,generatedLeft,generatedWord,LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply,leftOnSpan,LinearMap.coe_mk,AddHom.coe_mk,word,mul_one] using he

theorem linearMap_ext_generated {V : Type*} [AddCommGroup V] [Module ℂ V]
    (g : ι → Mat n) (hg : ∀ b, (g b).IsHermitian)
    (f t : Generated g hg→ₗ[ℂ]V)
    (hw : ∀ w, f (generatedWord g hg w)=t (generatedWord g hg w)) : f=t := by
  apply LinearMap.ext
  intro x
  have hx : x.val∈allWordSpan g := x.property
  refine Submodule.span_induction
    (p:=fun z hz => f ⟨z,hz⟩=t ⟨z,hz⟩) ?_ ?_ ?_ ?_ hx
  · rintro z ⟨w,rfl⟩;exact hw w
  · change f 0=t 0;simp
  · intro z w hz hw h1 h2
    change f (⟨z,hz⟩+⟨w,hw⟩)=t (⟨z,hz⟩+⟨w,hw⟩)
    rw [map_add,map_add,h1,h2]
  · intro c z hz h1
    change f (c•⟨z,hz⟩)=t (c•⟨z,hz⟩)
    rw [map_smul,map_smul,h1]

def generatedRight (g : ι → Mat n) (hg : ∀ b, (g b).IsHermitian)
    (y : Generated g hg) : Generated g hg→ₗ[ℂ]Generated g hg where
  toFun x := x*y
  map_add' x z := add_mul x z y
  map_smul' c x := smul_mul_assoc c x y

theorem generatedSpanEquiv_word_mul (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k+1))
    (fullg : wordSpan g k=allWordSpan g) (fullh : wordSpan h k=allWordSpan h)
    (w : List ι) (y : Generated g hg) :
    generatedSpanEquiv g h hg hh k ht fullg fullh (generatedWord g hg w*y)=
      generatedWord h hh w*generatedSpanEquiv g h hg hh k ht fullg fullh y := by
  induction w with
  | nil =>
    change generatedSpanEquiv g h hg hh k ht fullg fullh ((1:Generated g hg)*y)=
      (1:Generated h hh)*generatedSpanEquiv g h hg hh k ht fullg fullh y
    simp only [one_mul]
  | cons b w ih =>
    have he := generatedSpanEquiv_left g h hg hh k ht fullg fullh b (generatedWord g hg w*y)
    have hs : generatedWord g hg (b::w)*y=generatedLeft g hg b (generatedWord g hg w*y) := by
      apply Subtype.ext
      change (g b*word g w)*y.val=(g b*1)*(word g w*y.val)
      rw [mul_one,mul_assoc]
    have htgt : generatedLeft h hh b (generatedWord h hh w*
      generatedSpanEquiv g h hg hh k ht fullg fullh y)=generatedWord h hh (b::w)*
      generatedSpanEquiv g h hg hh k ht fullg fullh y := by
      apply Subtype.ext
      change (h b*1)*(word h w*(generatedSpanEquiv g h hg hh k ht fullg fullh y).val)=
        (h b*word h w)*(generatedSpanEquiv g h hg hh k ht fullg fullh y).val
      rw [mul_one,mul_assoc]
    rw [hs,he,ih,htgt]

theorem generatedSpanEquiv_mul (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k+1))
    (fullg : wordSpan g k=allWordSpan g) (fullh : wordSpan h k=allWordSpan h)
    (x y : Generated g hg) :
    generatedSpanEquiv g h hg hh k ht fullg fullh (x*y)=
      generatedSpanEquiv g h hg hh k ht fullg fullh x*
      generatedSpanEquiv g h hg hh k ht fullg fullh y := by
  let E := generatedSpanEquiv g h hg hh k ht fullg fullh
  have he : E.toLinearMap.comp (generatedRight g hg y)=
      (generatedRight h hh (E y)).comp E.toLinearMap := by
    apply linearMap_ext_generated g hg
    intro w
    change E (generatedWord g hg w*y)=E (generatedWord g hg w)*E y
    rw [generatedSpanEquiv_word,generatedSpanEquiv_word_mul]
  exact congrArg (fun f : Generated g hg→ₗ[ℂ]Generated h hh => f x) he

theorem generatedSpanEquiv_star (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k+1))
    (fullg : wordSpan g k=allWordSpan g) (fullh : wordSpan h k=allWordSpan h)
    (x : Generated g hg) :
    generatedSpanEquiv g h hg hh k ht fullg fullh (star x)=
      star (generatedSpanEquiv g h hg hh k ht fullg fullh x) := by
  let E := generatedSpanEquiv g h hg hh k ht fullg fullh
  have hx : x.val∈allWordSpan g := x.property
  refine Submodule.span_induction (p:=fun z hz => E (star ⟨z,hz⟩)=star (E ⟨z,hz⟩))
    ?_ ?_ ?_ ?_ hx
  · rintro z ⟨w,rfl⟩
    have hgs : star (generatedWord g hg w)=generatedWord g hg w.reverse := by
      apply Subtype.ext;exact star_word g (fun b => hg b) w
    have hhs : star (generatedWord h hh w)=generatedWord h hh w.reverse := by
      apply Subtype.ext;exact star_word h (fun b => hh b) w
    change E (star (generatedWord g hg w))=star (E (generatedWord g hg w))
    rw [hgs,generatedSpanEquiv_word,generatedSpanEquiv_word,hhs]
  · change E (star 0)=star (E 0);simp
  · intro z w hz hw h1 h2
    change E (star (⟨z,hz⟩+⟨w,hw⟩))=star (E (⟨z,hz⟩+⟨w,hw⟩))
    rw [star_add,map_add,map_add,star_add,h1,h2]
  · intro c z hz h1
    change E (star (c•⟨z,hz⟩))=star (E (c•⟨z,hz⟩))
    rw [star_smul,map_smul,map_smul,star_smul,h1]

def traceWordStarEquivAt (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k+1))
    (fullg : wordSpan g k=allWordSpan g) (fullh : wordSpan h k=allWordSpan h) :
    Generated g hg≃⋆ₐ[ℂ]Generated h hh where
  toEquiv := (generatedSpanEquiv g h hg hh k ht fullg fullh).toEquiv
  map_add' := (generatedSpanEquiv g h hg hh k ht fullg fullh).map_add
  map_smul' := (generatedSpanEquiv g h hg hh k ht fullg fullh).map_smul
  map_mul' := generatedSpanEquiv_mul g h hg hh k ht fullg fullh
  map_star' := generatedSpanEquiv_star g h hg hh k ht fullg fullh

def traceWordStarEquiv (N : ℕ) (hN : 0<N)
    (g h : ι → Mat (Fin N))
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (ht : TraceWordsEqual g h (2*(N*N-1)+1)) : Generated g hg≃⋆ₐ[ℂ]Generated h hh :=
  traceWordStarEquivAt g h hg hh (N*N-1) ht
    (matrix_words_span N hN g) (matrix_words_span N hN h)

end AASCKleinGordon.StructuralSM.FiniteFamilies
