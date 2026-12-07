import SSMFiniteFamilyTraceStarEquiv

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.FiniteFamilies
variable {ι : Type*}
open MatrixGram
universe u v
variable {ι : Type u} {n : Type v} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem trace_synthesis_equal (X Y : ι → Mat n)
    (h : ∀ i, Matrix.trace (X i)=Matrix.trace (Y i)) (c : ι →₀ ℂ) :
    Matrix.trace (synthesis X c)=Matrix.trace (synthesis Y c) := by
  classical
  simp only [synthesis,Finsupp.linearCombination_apply,Finsupp.sum,
    Matrix.trace_sum,Matrix.trace_smul]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun z : ℂ => c i•z) (h i)

theorem generatedSpanEquiv_preserves_trace (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k+1))
    (fullg : wordSpan g k=allWordSpan g) (fullh : wordSpan h k=allWordSpan h)
    (x : Generated g hg) :
    Matrix.trace ((generatedSpanEquiv g h hg hh k ht fullg fullh x).val)=Matrix.trace x.val := by
  let xk : wordSpan g k := ⟨x.val,by rw [fullg];exact x.property⟩
  obtain ⟨c,hc⟩ := bounded_synthesis_surjective g k xk
  have he : (generatedSpanEquiv g h hg hh k ht fullg fullh x).val=
      synthesis (wordFamily h k) c := by
    simpa only [generatedSpanEquiv,LinearEquiv.trans_apply,LinearEquiv.coe_ofEq_apply] using
      boundedWordSpanEquiv_apply_synthesis g h hg hh k (ht.mono (by omega)) xk c hc
  rw [he]
  have htensor : ∀ w : BoundedWord (ι := ι) k,
      Matrix.trace (wordFamily g k w)=Matrix.trace (wordFamily h k w) := by
    intro w
    exact ht w.val (w.property.trans (by omega))
  rw [←trace_synthesis_equal _ _ htensor c,hc]

theorem traceWordStarEquivAt_preserves_trace (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k+1))
    (fullg : wordSpan g k=allWordSpan g) (fullh : wordSpan h k=allWordSpan h)
    (x : Generated g hg) :
    Matrix.trace ((traceWordStarEquivAt g h hg hh k ht fullg fullh x).val)=Matrix.trace x.val :=
  generatedSpanEquiv_preserves_trace g h hg hh k ht fullg fullh x

theorem traceWordStarEquivAt_generator (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k+1))
    (fullg : wordSpan g k=allWordSpan g) (fullh : wordSpan h k=allWordSpan h)
    (b : ι) :
    (traceWordStarEquivAt g h hg hh k ht fullg fullh (generatedWord g hg [b])).val=h b := by
  have he := congrArg Subtype.val (generatedSpanEquiv_word g h hg hh k ht fullg fullh [b])
  simpa only [traceWordStarEquivAt,generatedWord,word,mul_one] using he

def finiteHermitianTraceReconstruction (N : ℕ) (hN : 0<N)
    (g h : ι → Mat (Fin N))
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (ht : TraceWordsEqual g h (2*N*N-1)) : Generated g hg≃⋆ₐ[ℂ]Generated h hh := by
  have hs : 0<N*N := Nat.mul_pos hN hN
  have he : 2*(N*N-1)+1=2*N*N-1 := by rw [Nat.mul_assoc];omega
  apply traceWordStarEquiv N hN g h hg hh
  rwa [he]

theorem finiteHermitianTraceReconstruction_preserves_trace (N : ℕ) (hN : 0<N)
    (g h : ι → Mat (Fin N))
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (ht : TraceWordsEqual g h (2*N*N-1)) (x : Generated g hg) :
    Matrix.trace ((finiteHermitianTraceReconstruction N hN g h hg hh ht x).val)=
      Matrix.trace x.val := by
  exact generatedSpanEquiv_preserves_trace g h hg hh (N*N-1) _
    (matrix_words_span N hN g) (matrix_words_span N hN h) x

theorem finiteHermitianTraceReconstruction_generator (N : ℕ) (hN : 0<N)
    (g h : ι → Mat (Fin N))
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (ht : TraceWordsEqual g h (2*N*N-1)) (b : ι) :
    (finiteHermitianTraceReconstruction N hN g h hg hh ht (generatedWord g hg [b])).val=h b := by
  exact traceWordStarEquivAt_generator g h hg hh (N*N-1) _
    (matrix_words_span N hN g) (matrix_words_span N hN h) b

end AASCKleinGordon.StructuralSM.FiniteFamilies
