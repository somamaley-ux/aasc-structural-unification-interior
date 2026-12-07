import SSMFiniteFamilyWordSpan
import Mathlib.Algebra.Star.Subalgebra

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.FiniteFamilies
variable {ι : Type*}
universe u
variable {A : Type u} [Ring A] [Algebra ℂ A]

omit [Algebra ℂ A] in
theorem word_append (g : ι → A) (u v : List ι) :
    word g (u++v)=word g u*word g v := by
  induction u with
  | nil => simp [word]
  | cons b u ih => simp [word,ih,mul_assoc]

theorem one_mem_all (g : ι → A) : (1:A)∈allWordSpan g :=
  Submodule.subset_span ⟨[],rfl⟩

theorem all_mul_mem (g : ι → A) {x y : A}
    (hx : x∈allWordSpan g) (hy : y∈allWordSpan g) : x*y∈allWordSpan g := by
  refine Submodule.span_induction (p:=fun x _ => x*y∈allWordSpan g) ?_ ?_ ?_ ?_ hx
  · rintro x ⟨u,rfl⟩
    refine Submodule.span_induction (p:=fun y _ => word g u*y∈allWordSpan g) ?_ ?_ ?_ ?_ hy
    · rintro y ⟨v,rfl⟩
      rw [←word_append]
      exact Submodule.subset_span ⟨u++v,rfl⟩
    · simpa only [mul_zero] using (allWordSpan g).zero_mem
    · intro x y _ _ hx hy
      simpa only [mul_add] using (allWordSpan g).add_mem hx hy
    · intro z x _ hx
      simpa only [mul_smul_comm] using (allWordSpan g).smul_mem z hx
  · simpa only [zero_mul] using (allWordSpan g).zero_mem
  · intro x z _ _ hx hz
    simpa only [add_mul] using (allWordSpan g).add_mem hx hz
  · intro z x _ hx
    simpa only [smul_mul_assoc] using (allWordSpan g).smul_mem z hx

def wordAlgebra (g : ι → A) : Subalgebra ℂ A :=
  (allWordSpan g).toSubalgebra (one_mem_all g) (fun _ _ hx hy => all_mul_mem g hx hy)

variable [StarRing A] [StarModule ℂ A]

omit [Algebra ℂ A] [StarModule ℂ A] in
theorem star_word (g : ι → A) (hg : ∀ b, star (g b)=g b) (w : List ι) :
    star (word g w)=word g w.reverse := by
  induction w with
  | nil => simp [word]
  | cons b w ih => simp [word,star_mul,ih,hg,List.reverse_cons,word_append]

theorem all_star_mem (g : ι → A) (hg : ∀ b, star (g b)=g b)
    {x : A} (hx : x∈allWordSpan g) : star x∈allWordSpan g := by
  refine Submodule.span_induction (p:=fun x _ => star x∈allWordSpan g) ?_ ?_ ?_ ?_ hx
  · rintro x ⟨w,rfl⟩
    rw [star_word g hg]
    exact Submodule.subset_span ⟨w.reverse,rfl⟩
  · simpa only [star_zero] using (allWordSpan g).zero_mem
  · intro x y _ _ hx hy
    simpa only [star_add] using (allWordSpan g).add_mem hx hy
  · intro z x _ hx
    simpa only [star_smul] using (allWordSpan g).smul_mem (star z) hx

def wordStarAlgebra (g : ι → A) (hg : ∀ b, star (g b)=g b) : StarSubalgebra ℂ A where
  toSubalgebra := wordAlgebra g
  star_mem' := all_star_mem g hg

theorem generator_mem_wordStarAlgebra (g : ι → A) (hg : ∀ b, star (g b)=g b)
    (b : ι) : g b∈wordStarAlgebra g hg := by
  change g b∈allWordSpan g
  apply Submodule.subset_span
  exact ⟨[b],by simp [word]⟩

theorem wordStarAlgebra_le (g : ι → A) (hg : ∀ b, star (g b)=g b)
    (S : StarSubalgebra ℂ A) (hs : ∀ b, g b∈S) : wordStarAlgebra g hg≤S := by
  intro x hx
  change x∈allWordSpan g at hx
  have h : allWordSpan g≤S.toSubalgebra.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro x ⟨w,rfl⟩
    induction w with
    | nil => exact S.one_mem
    | cons b w ih => exact S.mul_mem (hs b) ih
  exact h hx

theorem bounded_span_is_actual_starAlgebra [FiniteDimensional ℂ A] [Nontrivial A]
    (g : ι → A) (hg : ∀ b, star (g b)=g b) :
    wordSpan g (Module.finrank ℂ A-1)=(wordStarAlgebra g hg).toSubalgebra.toSubmodule := by
  exact words_span_at_dimension_sub_one g

end AASCKleinGordon.StructuralSM.FiniteFamilies
