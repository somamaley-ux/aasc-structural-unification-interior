import SSMAlgebraEndpoints
import Mathlib.Algebra.Star.Unitary

/-! Actual full unitary flavor action, including singular coefficient maps.
This proves action and invariant laws, not existence of an original-space
implementer for an abstract matrix-subalgebra isomorphism. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.Flavor
open MatrixGram FiniteWords
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

def conjugate (U : unitary (Mat n)) (X : Mat n) : Mat n :=
  (U : Mat n) * X * star (U : Mat n)

@[simp] theorem conjugate_one (U : unitary (Mat n)) : conjugate U (1 : Mat n) = 1 := by
  simp [conjugate]

theorem conjugate_mul (U : unitary (Mat n)) (X Y : Mat n) :
    conjugate U (X * Y) = conjugate U X * conjugate U Y := by
  simp only [conjugate, mul_assoc,
    ← mul_assoc (star (U : Mat n)) (U : Mat n), Unitary.coe_star_mul_self, one_mul]

theorem trace_conjugate (U : unitary (Mat n)) (X : Mat n) :
    Matrix.trace (conjugate U X) = Matrix.trace X := by
  unfold conjugate
  rw [Matrix.trace_mul_cycle]
  simp

theorem word_conjugate (U : unitary (Mat n)) (g : Bool → Mat n) (w : List Bool) :
    word (fun b => conjugate U (g b)) w = conjugate U (word g w) := by
  induction w with
  | nil => exact (conjugate_one U).symm
  | cons b w ih => simpa only [word, ih] using (conjugate_mul U (g b) (word g w)).symm

theorem trace_words_conjugate (U : unitary (Mat n)) (g : Bool → Mat n) (w : List Bool) :
    Matrix.trace (word (fun b => conjugate U (g b)) w) = Matrix.trace (word g w) := by
  rw [word_conjugate, trace_conjugate]

structure YukawaPair (n : Type u) where
  up : Mat n
  down : Mat n

abbrev FlavorGroup (n : Type u) [Fintype n] [DecidableEq n] :=
  unitary (Mat n) × unitary (Mat n) × unitary (Mat n)

def act (g : FlavorGroup n) (Y : YukawaPair n) : YukawaPair n :=
  ⟨(g.1 : Mat n) * Y.up * star (g.2.1 : Mat n),
    (g.1 : Mat n) * Y.down * star (g.2.2 : Mat n)⟩

theorem act_one (Y : YukawaPair n) : act (1 : FlavorGroup n) Y = Y := by
  cases Y
  simp [act]

theorem act_mul (g h : FlavorGroup n) (Y : YukawaPair n) :
    act (g * h) Y = act g (act h Y) := by
  cases Y
  simp [act, star_mul, mul_assoc]

instance : MulAction (FlavorGroup n) (YukawaPair n) where
  smul := act
  one_smul := act_one
  mul_smul := act_mul

def leftGrams (Y : YukawaPair n) : Bool → Mat n
  | true => Y.up * star Y.up
  | false => Y.down * star Y.down

theorem acted_left_gram (g : FlavorGroup n) (Y : YukawaPair n) (b : Bool) :
    leftGrams (g • Y) b = conjugate g.1 (leftGrams Y b) := by
  cases b <;>
    simp only [leftGrams, HSMul.hSMul, SMul.smul, act, star_mul, star_star, conjugate,
      mul_assoc, ← mul_assoc (star (g.2.1 : Mat n)) (g.2.1 : Mat n),
      ← mul_assoc (star (g.2.2 : Mat n)) (g.2.2 : Mat n),
      Unitary.coe_star_mul_self, one_mul]

theorem flavor_trace_word_invariant (g : FlavorGroup n) (Y : YukawaPair n) (w : List Bool) :
    Matrix.trace (word (leftGrams (g • Y)) w) = Matrix.trace (word (leftGrams Y) w) := by
  have h : leftGrams (g • Y) = fun b => conjugate g.1 (leftGrams Y b) :=
    funext (acted_left_gram g Y)
  rw [h]
  exact trace_words_conjugate g.1 (leftGrams Y) w

theorem fixed_pair_iff (g : FlavorGroup n) (Y : YukawaPair n) :
    g • Y = Y ↔
      (g.1 : Mat n) * Y.up * star (g.2.1 : Mat n) = Y.up ∧
      (g.1 : Mat n) * Y.down * star (g.2.2 : Mat n) = Y.down := by
  change act g Y = Y ↔ _
  cases Y
  simp only [act, YukawaPair.mk.injEq]

end AASCKleinGordon.StructuralSM.Flavor
