import SSMFiniteFamilyWordStarAlgebra
import SSMMatrixGramRelations
import Mathlib.LinearAlgebra.Matrix.Hermitian

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.FiniteFamilies
variable {ι : Type*}
open MatrixGram
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

abbrev BoundedWord (k : ℕ) := {w : List ι // w.length≤k}
def wordFamily (g : ι → Mat n) (k : ℕ) (w : BoundedWord (ι := ι) k) : Mat n := word g w.val

def TraceWordsEqual (g h : ι → Mat n) (L : ℕ) : Prop :=
  ∀ w : List ι, w.length≤L → Matrix.trace (word g w)=Matrix.trace (word h w)

theorem bounded_synthesis_range (g : ι → Mat n) (k : ℕ) :
    LinearMap.range (synthesis (wordFamily g k))=wordSpan g k := by
  rw [synthesis,Finsupp.range_linearCombination]
  apply congrArg (Submodule.span ℂ)
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.val,w.property,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨w,hw⟩,rfl⟩

theorem bounded_word_gram_equal (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k)) :
    ∀ u v : BoundedWord (ι := ι) k, gram (wordFamily g k u) (wordFamily g k v)=
      gram (wordFamily h k u) (wordFamily h k v) := by
  intro u v
  have hgstar : ∀ b, star (g b)=g b := fun b => hg b
  have hhstar : ∀ b, star (h b)=h b := fun b => hh b
  change Matrix.trace (star (word g u.val)*word g v.val)=
    Matrix.trace (star (word h u.val)*word h v.val)
  rw [star_word g hgstar,star_word h hhstar,←word_append,←word_append]
  apply ht
  simp only [List.length_append,List.length_reverse]
  have hu := u.property
  have hv := v.property
  omega

theorem bounded_trace_relations_equal (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k)) :
    LinearMap.ker (synthesis (wordFamily g k))=
      LinearMap.ker (synthesis (wordFamily h k)) :=
  synthesis_kernel_equal _ _ (bounded_word_gram_equal g h hg hh k ht)

def boundedWordSpanEquiv (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k)) : wordSpan g k≃ₗ[ℂ]wordSpan h k :=
  (LinearEquiv.ofEq _ _ (bounded_synthesis_range g k).symm).trans
    ((rangeEquiv _ _ (bounded_word_gram_equal g h hg hh k ht)).trans
      (LinearEquiv.ofEq _ _ (bounded_synthesis_range h k)))

theorem boundedWordSpanEquiv_synthesis (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k)) (c : BoundedWord (ι := ι) k →₀ ℂ) :
    ((boundedWordSpanEquiv g h hg hh k ht)
      ⟨synthesis (wordFamily g k) c,by rw [←bounded_synthesis_range];exact ⟨c,rfl⟩⟩ : Mat n)=
    synthesis (wordFamily h k) c := by
  simpa only [boundedWordSpanEquiv,LinearEquiv.trans_apply,LinearEquiv.ofEq] using
    congrArg Subtype.val (rangeEquiv_synthesis _ _
      (bounded_word_gram_equal g h hg hh k ht) c)

theorem boundedWordSpanEquiv_word (g h : ι → Mat n)
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (k : ℕ) (ht : TraceWordsEqual g h (2*k)) (w : BoundedWord (ι := ι) k) :
    ((boundedWordSpanEquiv g h hg hh k ht) ⟨word g w.val,word_mem g w.val k w.property⟩ : Mat n)=
      word h w.val := by
  have he := boundedWordSpanEquiv_synthesis g h hg hh k ht (Finsupp.single w 1)
  simpa only [synthesis,Finsupp.linearCombination_single,one_smul,wordFamily] using he

end AASCKleinGordon.StructuralSM.FiniteFamilies
