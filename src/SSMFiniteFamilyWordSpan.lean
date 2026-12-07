import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The bounded-word spanning argument of CSP-S Lemma7.4. This works in
any nontrivial finite-dimensional complex algebra, without irreducibility,
simple spectra or invertibility hypotheses. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.FiniteFamilies
variable {ι : Type*}
open Module
universe u
variable {A : Type u} [Ring A] [Algebra ℂ A]

def word (g : ι → A) : List ι → A
  | [] => 1
  | b::w => g b * word g w

def boundedValues (g : ι → A) (k : ℕ) : Set A :=
  {x | ∃ w : List ι, w.length≤k ∧ word g w=x}

def wordSpan (g : ι → A) (k : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ (boundedValues g k)

def allWordSpan (g : ι → A) : Submodule ℂ A :=
  Submodule.span ℂ (Set.range (word g))

theorem wordSpan_mono (g : ι → A) : Monotone (wordSpan g) := by
  intro k l h
  apply Submodule.span_mono
  rintro x ⟨w,hw,rfl⟩
  exact ⟨w,hw.trans h,rfl⟩

theorem bounded_le_all (g : ι → A) (k : ℕ) : wordSpan g k≤allWordSpan g := by
  apply Submodule.span_mono
  rintro x ⟨w,_,rfl⟩
  exact ⟨w,rfl⟩

theorem word_mem (g : ι → A) (w : List ι) (k : ℕ) (h : w.length≤k) :
    word g w∈wordSpan g k :=
  Submodule.subset_span ⟨w,h,rfl⟩

theorem one_mem (g : ι → A) (k : ℕ) : (1:A)∈wordSpan g k :=
  word_mem g [] k (Nat.zero_le k)

theorem left_generator_mem_succ (g : ι → A) (b : ι) (k : ℕ)
    {x : A} (h : x∈wordSpan g k) : g b*x∈wordSpan g (k+1) := by
  refine Submodule.span_induction (p:=fun x _ => g b*x∈wordSpan g (k+1))
    ?_ ?_ ?_ ?_ h
  · rintro x ⟨w,hw,rfl⟩
    exact word_mem g (b::w) (k+1) (by simpa only [List.length_cons] using Nat.add_le_add_right hw 1)
  · simpa only [mul_zero] using (wordSpan g (k+1)).zero_mem
  · intro x y _ _ hx hy
    simpa only [mul_add] using (wordSpan g (k+1)).add_mem hx hy
  · intro z x _ hx
    simpa only [mul_smul_comm] using (wordSpan g (k+1)).smul_mem z hx

theorem stabilized_contains_every_word (g : ι → A) (k : ℕ)
    (h : wordSpan g k=wordSpan g (k+1)) (w : List ι) :
    word g w∈wordSpan g k := by
  induction w with
  | nil => exact one_mem g k
  | cons b w ih =>
    change g b*word g w∈wordSpan g k
    rw [h]
    exact left_generator_mem_succ g b k ih

theorem stabilized_eq_all (g : ι → A) (k : ℕ)
    (h : wordSpan g k=wordSpan g (k+1)) : wordSpan g k=allWordSpan g := by
  apply le_antisymm (bounded_le_all g k)
  apply Submodule.span_le.mpr
  rintro x ⟨w,rfl⟩
  exact stabilized_contains_every_word g k h w

variable [FiniteDimensional ℂ A] [Nontrivial A]

theorem initial_rank_positive (g : ι → A) : 1≤finrank ℂ (wordSpan g 0) := by
  have h : (Submodule.span ℂ ({1} : Set A))≤wordSpan g 0 := by
    apply Submodule.span_le.mpr
    intro x hx
    have he : x=1 := Set.mem_singleton_iff.mp hx
    rw [he]
    exact one_mem g 0
  have hd := Submodule.finrank_mono h
  rw [finrank_span_singleton (one_ne_zero : (1:A)≠0)] at hd
  exact hd

theorem exists_stabilized_before_dimension (g : ι → A) :
    ∃ k<finrank ℂ A, wordSpan g k=wordSpan g (k+1) := by
  by_contra hn
  push_neg at hn
  have hgrow : ∀ k, k≤finrank ℂ A → k+1≤finrank ℂ (wordSpan g k) := by
    intro k
    induction k with
    | zero => intro _;exact initial_rank_positive g
    | succ k ih =>
      intro hk
      have hlt : k<finrank ℂ A := by omega
      have hs : wordSpan g k<wordSpan g (k+1) :=
        lt_of_le_of_ne (wordSpan_mono g (Nat.le_succ k)) (hn k hlt)
      have hd := Submodule.finrank_lt_finrank_of_lt hs
      have hp := ih (by omega)
      omega
  have hl := hgrow (finrank ℂ A) le_rfl
  have hu := (wordSpan g (finrank ℂ A)).finrank_le
  omega

theorem words_span_at_dimension_sub_one (g : ι → A) :
    wordSpan g (finrank ℂ A-1)=allWordSpan g := by
  obtain ⟨k,hk,hs⟩ := exists_stabilized_before_dimension g
  have hb : k≤finrank ℂ A-1 := by omega
  apply le_antisymm (bounded_le_all g _)
  rw [←stabilized_eq_all g k hs]
  exact wordSpan_mono g hb

theorem matrix_words_span (n : ℕ) (hn : 0<n)
    (g : ι → Matrix (Fin n) (Fin n) ℂ) :
    wordSpan g (n*n-1)=allWordSpan g := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hd : finrank ℂ (Matrix (Fin n) (Fin n) ℂ)=n*n := by simp [Module.finrank_matrix]
  rw [←hd]
  exact words_span_at_dimension_sub_one g

theorem three_by_three_words_span (g : ι → Matrix (Fin 3) (Fin 3) ℂ) :
    wordSpan g 8=allWordSpan g := by
  simpa using matrix_words_span 3 (by omega) g

end AASCKleinGordon.StructuralSM.FiniteFamilies
