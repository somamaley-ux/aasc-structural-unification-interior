import SSMSourceQualifiedMajoranaAction
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
Class-first finite operator coordinates for the full charged/Majorana pair.
All matrices, fixed gradings and the anti-dual swap are specified before any
simple-spectrum stratum.  Actual reverse reconstruction from a real orthogonal
implementer is a later connecting theorem; no compatible implementer is a field.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates

open Matrix
open AASCKleinGordon.StructuralSM
open SourceQualified.Stabilizer
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Carrier (I : Type*) := I ⊕ (I ⊕ I)
abbrev Operator (I : Type*) := Matrix (Carrier I) (Carrier I) ℂ

theorem star_fromBlocks {J K : Type*}
    (A : Matrix J J ℂ) (B : Matrix J K ℂ) (C : Matrix K J ℂ) (D : Matrix K K ℂ) :
    star (fromBlocks A B C D) = fromBlocks (star A) C.conjTranspose B.conjTranspose (star D) :=
  fromBlocks_conjTranspose A B C D

def blockUnitary {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (U : unitary (Matrix J J ℂ)) (V : unitary (Matrix K K ℂ)) :
    unitary (Matrix (J ⊕ K) (J ⊕ K) ℂ) :=
  ⟨fromBlocks U 0 0 V, by
    constructor
    · rw [star_fromBlocks, fromBlocks_multiply]
      rw [U.prop.1, V.prop.1]
      simpa only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] using
        (fromBlocks_one (l := J) (m := K) (α := ℂ))
    · rw [star_fromBlocks, fromBlocks_multiply]
      rw [U.prop.2, V.prop.2]
      simpa only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] using
        (fromBlocks_one (l := J) (m := K) (α := ℂ))⟩

/-- L, its derived dual, and charged-right E, in that order. -/
def linkedOperatorUnitary (g : MajoranaGroup I) : unitary (Operator I) :=
  blockUnitary g.1 (blockUnitary (linkedDual g.1) g.2)

def leftProjection : Operator I := fromBlocks 1 0 0 0
def dualProjection : Operator I := fromBlocks 0 0 0 (fromBlocks 1 0 0 0)

def chargedRow (Y : Matrix I I ℂ) : Matrix I (I ⊕ I) ℂ := fromCols 0 Y
def neutralRow (K : Matrix I I ℂ) : Matrix I (I ⊕ I) ℂ := fromCols (star K) 0

def chargedOperator (Y : Matrix I I ℂ) : Operator I :=
  fromBlocks 0 (chargedRow Y) (chargedRow Y).conjTranspose 0
def neutralOperator (K : Matrix I I ℂ) : Operator I :=
  fromBlocks 0 (neutralRow K) (neutralRow K).conjTranspose 0

/-- J acts as this swap followed by conjugation; it vanishes on E.
The real operator tuple must retain that actual antilinear operator. -/
def dualSwap : Operator I :=
  fromBlocks 0 (fromCols 1 0) (fromRows 1 0) 0

omit [Fintype I] [DecidableEq I] in
theorem chargedOperator_hermitian (Y : Matrix I I ℂ) : (chargedOperator Y).IsHermitian := by
  change star (chargedOperator Y) = chargedOperator Y
  simp only [chargedOperator, star_fromBlocks, star_zero, conjTranspose_conjTranspose]

omit [Fintype I] [DecidableEq I] in
theorem neutralOperator_hermitian (K : Matrix I I ℂ) : (neutralOperator K).IsHermitian := by
  change star (neutralOperator K) = neutralOperator K
  simp only [neutralOperator, star_fromBlocks, star_zero, conjTranspose_conjTranspose]

omit [Fintype I] [DecidableEq I] in
theorem chargedOperator_injective : Function.Injective (chargedOperator (I := I)) := by
  intro Y Z h
  ext i j
  exact congrArg (fun M => M (Sum.inl i) (Sum.inr (Sum.inr j))) h

omit [Fintype I] [DecidableEq I] in
theorem neutralOperator_injective : Function.Injective (neutralOperator (I := I)) := by
  intro K L h
  have hs : star K = star L := by
    ext i j
    exact congrArg (fun M => M (Sum.inl i) (Sum.inr (Sum.inl j))) h
  exact star_injective hs

/-- The two actual coefficient arrows are retained as separate operator coordinates. -/
def coefficientOperators (Y : MajoranaPair I) : Bool → Operator I
  | false => chargedOperator Y.charged
  | true => neutralOperator Y.neutral

omit [Fintype I] [DecidableEq I] in
theorem coefficientOperators_injective : Function.Injective (coefficientOperators (I := I)) := by
  intro Y Z h
  apply MajoranaPair.ext
  · exact chargedOperator_injective (congrFun h false)
  · exact neutralOperator_injective (congrFun h true)

end AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates
