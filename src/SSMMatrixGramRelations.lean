import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic

/-! Equal actual complex Hilbert--Schmidt Gram entries construct equality of
linear-relation kernels. The resulting range equivalence is constructed through
the quotient, not supplied as an assumed bridge. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.MatrixGram
open scoped ComplexOrder
universe u v
variable {ι : Type u} {n : Type v} [Fintype n] [DecidableEq n]
abbrev Mat (n : Type v) := Matrix n n ℂ

def gram (M N : Mat n) : ℂ := Matrix.trace (M.conjTranspose*N)
def synthesis (X : ι → Mat n) : (ι →₀ ℂ) →ₗ[ℂ] Mat n := Finsupp.linearCombination ℂ X

theorem synthesis_gram_equal (X Y : ι → Mat n)
    (h : ∀ i j, gram (X i) (X j)=gram (Y i) (Y j)) (c d : ι →₀ ℂ) :
    gram (synthesis X c) (synthesis X d)=gram (synthesis Y c) (synthesis Y d) := by
  classical
  simp only [synthesis,Finsupp.linearCombination_apply,Finsupp.sum,gram,
    Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Finset.sum_mul,
    Matrix.mul_sum,smul_mul_assoc,mul_smul_comm,Matrix.trace_sum,Matrix.trace_smul]
  apply Finset.sum_congr rfl
  intro i hi
  apply congrArg (fun z : ℂ => star (c i) • z)
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun z : ℂ => d j • z) (h i j)

theorem gram_self_eq_zero_iff (M : Mat n) : gram M M=0 ↔ M=0 := by
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff

theorem synthesis_eq_zero_iff (X Y : ι → Mat n)
    (h : ∀ i j, gram (X i) (X j)=gram (Y i) (Y j)) (c : ι →₀ ℂ) :
    synthesis X c=0 ↔ synthesis Y c=0 := by
  rw [←gram_self_eq_zero_iff,←gram_self_eq_zero_iff,synthesis_gram_equal X Y h]

theorem synthesis_kernel_equal (X Y : ι → Mat n)
    (h : ∀ i j, gram (X i) (X j)=gram (Y i) (Y j)) :
    LinearMap.ker (synthesis X)=LinearMap.ker (synthesis Y) := by
  ext c
  exact synthesis_eq_zero_iff X Y h c

def rangeEquiv (X Y : ι → Mat n)
    (h : ∀ i j, gram (X i) (X j)=gram (Y i) (Y j)) :
    LinearMap.range (synthesis X) ≃ₗ[ℂ] LinearMap.range (synthesis Y) :=
  (synthesis X).quotKerEquivRange.symm |>.trans
    ((Submodule.quotEquivOfEq _ _ (synthesis_kernel_equal X Y h)).trans
      (synthesis Y).quotKerEquivRange)

theorem rangeEquiv_synthesis (X Y : ι → Mat n)
    (h : ∀ i j, gram (X i) (X j)=gram (Y i) (Y j)) (c : ι →₀ ℂ) :
    (rangeEquiv X Y h) ⟨synthesis X c,⟨c,rfl⟩⟩=⟨synthesis Y c,⟨c,rfl⟩⟩ := by
  apply Subtype.ext
  simp [rangeEquiv,LinearMap.quotKerEquivRange_apply_mk]

end AASCKleinGordon.StructuralSM.MatrixGram
