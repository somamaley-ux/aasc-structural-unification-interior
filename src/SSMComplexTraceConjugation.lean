import SSMUnitaryFlavorAction

/-! Entrywise complex conjugation preserves every real trace-word coordinate.
The statement is for all words, not a finite numerical sample. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.TraceSeparation
open MatrixGram FiniteWords
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

def entryConj (X : Mat n) : Mat n := X.map (starRingEnd ℂ)

omit [Fintype n] in
@[simp] theorem entryConj_one : entryConj (1 : Mat n) = 1 := by
  simp [entryConj]

omit [DecidableEq n] in
theorem entryConj_mul (X Y : Mat n) : entryConj (X * Y) = entryConj X * entryConj Y := by
  exact Matrix.map_mul

omit [DecidableEq n] in
theorem trace_entryConj (X : Mat n) : Matrix.trace (entryConj X) = star (Matrix.trace X) := by
  simp [entryConj, Matrix.trace]

theorem word_entryConj (g : Bool → Mat n) (w : List Bool) :
    word (fun b => entryConj (g b)) w = entryConj (word g w) := by
  induction w with
  | nil => exact entryConj_one.symm
  | cons b w ih => simpa only [word, ih] using (entryConj_mul (g b) (word g w)).symm

theorem every_real_trace_word_equal_to_conjugate (g : Bool → Mat n) (w : List Bool) :
    (Matrix.trace (word (fun b => entryConj (g b)) w)).re =
      (Matrix.trace (word g w)).re := by
  rw [word_entryConj, trace_entryConj]
  rfl

omit [Fintype n] [DecidableEq n] in
theorem entryConj_eq_transpose_of_hermitian {X : Mat n} (hX : X.IsHermitian) :
    entryConj X = X.transpose := by
  ext i j
  exact congrFun (congrFun hX j) i

end AASCKleinGordon.StructuralSM.TraceSeparation
