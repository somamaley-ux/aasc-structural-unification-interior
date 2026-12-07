import Mathlib.Data.Matrix.Block
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-!
Actual coordinate realification for the later finite Majorana operator packet.
No real/anti-dual preserving implementing arrow is assumed.  In particular,
this is a coordinate construction, not an original source-admission result.
-/

namespace AASCKleinGordon.StructuralSM.SourceQualified.Realification

open Matrix
open scoped BigOperators ComplexConjugate

variable {I : Type*}

def realPart (M : Matrix I I ℂ) : Matrix I I ℝ := M.map Complex.re
def imagPart (M : Matrix I I ℂ) : Matrix I I ℝ := M.map Complex.im

/-- Real coordinates are ordered as all real parts followed by all imaginary parts. -/
def realify (M : Matrix I I ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  fromBlocks (realPart M) (-imagPart M) (imagPart M) (realPart M)

theorem realify_injective : Function.Injective (realify (I := I)) := by
  intro A B h
  ext i j
  apply Complex.ext
  · exact congrArg (fun M => M (Sum.inl i) (Sum.inl j)) h
  · exact congrArg (fun M => M (Sum.inr i) (Sum.inl j)) h

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem realPart_mul (A B : Matrix I I ℂ) :
    realPart (A * B) = realPart A * realPart B - imagPart A * imagPart B := by
  ext i j
  simp [realPart, imagPart, Matrix.mul_apply, Complex.mul_re, Finset.sum_sub_distrib]

omit [DecidableEq I] in
theorem imagPart_mul (A B : Matrix I I ℂ) :
    imagPart (A * B) = realPart A * imagPart B + imagPart A * realPart B := by
  ext i j
  simp [realPart, imagPart, Matrix.mul_apply, Complex.mul_im, Finset.sum_add_distrib]

omit [Fintype I] in
@[simp] theorem realify_one : realify (1 : Matrix I I ℂ) = 1 := by
  have hr : realPart (1 : Matrix I I ℂ) = 1 := by
    ext i j; by_cases h : i = j <;> simp [realPart, Matrix.one_apply, h]
  have hi : imagPart (1 : Matrix I I ℂ) = 0 := by
    ext i j; by_cases h : i = j <;> simp [imagPart, h]
  simp [realify, hr, hi, fromBlocks_one]

omit [DecidableEq I] in
@[simp] theorem realify_mul (A B : Matrix I I ℂ) :
    realify (A * B) = realify A * realify B := by
  rw [realify, realify, realify, fromBlocks_multiply]
  rw [realPart_mul, imagPart_mul]
  congr 1 <;> simp [sub_eq_add_neg, add_comm, mul_neg, neg_mul]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem realify_star (A : Matrix I I ℂ) :
    realify (star A) = (realify A).transpose := by
  ext i j
  cases i <;> cases j <;>
    simp [realify, realPart, imagPart, Matrix.star_apply, Matrix.transpose_apply]

/-- Complex unitary matrices give actual orthogonal matrices on real coordinates. -/
def realifyUnitary (U : unitary (Matrix I I ℂ)) : unitary (Matrix (I ⊕ I) (I ⊕ I) ℝ) :=
  ⟨realify U, by
    constructor
    · change (realify (U : Matrix I I ℂ)).transpose * realify U = 1
      rw [← realify_star, ← realify_mul, U.prop.1, realify_one]
    · change realify U * (realify (U : Matrix I I ℂ)).transpose = 1
      rw [← realify_star, ← realify_mul, U.prop.2, realify_one]⟩

/-- The fixed actual complex structure, which must occur in the operator packet. -/
def complexStructure : Matrix (I ⊕ I) (I ⊕ I) ℝ := fromBlocks 0 (-1) 1 0

theorem realify_commutes_complexStructure (A : Matrix I I ℂ) :
    realify A * complexStructure = complexStructure * realify A := by
  simp [realify, complexStructure, fromBlocks_multiply]

/-- Reconstruct a complex matrix from the first block column. -/
def complexFromRealBlocks (O : Matrix (I ⊕ I) (I ⊕ I) ℝ) : Matrix I I ℂ :=
  fun i j => ⟨O (Sum.inl i) (Sum.inl j), O (Sum.inr i) (Sum.inl j)⟩

theorem commutes_complexStructure_reconstructs
    (O : Matrix (I ⊕ I) (I ⊕ I) ℝ)
    (h : O * complexStructure = complexStructure * O) :
    realify (complexFromRealBlocks O) = O := by
  have h' := h
  rw [← fromBlocks_toBlocks O] at h'
  simp only [complexStructure, fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, mul_neg, neg_mul] at h'
  have h12 : O.toBlocks₁₂ = -O.toBlocks₂₁ := by
    have ht := congrArg Matrix.toBlocks₁₁ h'
    simpa using ht
  have h22 : O.toBlocks₂₂ = O.toBlocks₁₁ := by
    have ht := congrArg Matrix.toBlocks₂₁ h'
    simpa using ht
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => rfl
    | inr j =>
      change -O (Sum.inr i) (Sum.inl j) = O (Sum.inl i) (Sum.inr j)
      exact (congrFun (congrFun h12 i) j).symm
  | inr i =>
    cases j with
    | inl j => rfl
    | inr j =>
      change O (Sum.inl i) (Sum.inl j) = O (Sum.inr i) (Sum.inr j)
      exact (congrFun (congrFun h22 i) j).symm

/-- Orthogonality plus the explicit complex-structure equation derives a
complex unitary, without selecting a dual-compatible unitary in advance. -/
def unitaryFromOrthogonal (O : unitary (Matrix (I ⊕ I) (I ⊕ I) ℝ))
    (h : (O : Matrix (I ⊕ I) (I ⊕ I) ℝ) * complexStructure =
      complexStructure * (O : Matrix (I ⊕ I) (I ⊕ I) ℝ)) :
    unitary (Matrix I I ℂ) :=
  ⟨complexFromRealBlocks O, by
    have reconstructed := commutes_complexStructure_reconstructs
      (O : Matrix (I ⊕ I) (I ⊕ I) ℝ) h
    constructor
    · apply realify_injective
      rw [realify_mul, realify_star, reconstructed, realify_one]
      exact O.prop.1
    · apply realify_injective
      rw [realify_mul, realify_star, reconstructed, realify_one]
      exact O.prop.2⟩

theorem actual_orthogonal_complex_reconstruction
    (O : unitary (Matrix (I ⊕ I) (I ⊕ I) ℝ))
    (h : (O : Matrix (I ⊕ I) (I ⊕ I) ℝ) * complexStructure =
      complexStructure * (O : Matrix (I ⊕ I) (I ⊕ I) ℝ)) :
    realify (unitaryFromOrthogonal O h : Matrix I I ℂ) = O :=
  commutes_complexStructure_reconstructs (O : Matrix (I ⊕ I) (I ⊕ I) ℝ) h

theorem realified_intertwiner_reflects (A B : Matrix I I ℂ)
    (O : unitary (Matrix (I ⊕ I) (I ⊕ I) ℝ))
    (h : (O : Matrix (I ⊕ I) (I ⊕ I) ℝ) * complexStructure =
      complexStructure * (O : Matrix (I ⊕ I) (I ⊕ I) ℝ))
    (intertwines : (O : Matrix (I ⊕ I) (I ⊕ I) ℝ) * realify A =
      realify B * (O : Matrix (I ⊕ I) (I ⊕ I) ℝ)) :
    (unitaryFromOrthogonal O h : Matrix I I ℂ) * A =
      B * (unitaryFromOrthogonal O h : Matrix I I ℂ) := by
  apply realify_injective
  simpa only [realify_mul, actual_orthogonal_complex_reconstruction] using intertwines

end AASCKleinGordon.StructuralSM.SourceQualified.Realification
