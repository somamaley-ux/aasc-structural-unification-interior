import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Actual independent odd generators, charged cross-sector polynomial sums,
and coefficient reconstruction. The coefficient ring may itself be the even
Higgs/jet polynomial ring. Distinct odd monomials are detected by a constructed
nilpotent matrix representation, not by a presumed exterior basis certificate.
This is classical exterior algebra, not quantum CAR, a state or RealY standing.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ChargedPolynomial
universe u v w
variable (R : Type u) [CommRing R]

def firstCreator : Matrix (Fin 4) (Fin 4) R :=
  !![0,0,0,0; 1,0,0,0; 0,0,0,0; 0,0,1,0]
def secondCreator : Matrix (Fin 4) (Fin 4) R :=
  !![0,0,0,0; 0,0,0,0; 1,0,0,0; 0,-1,0,0]
def creation (a b : R) : Matrix (Fin 4) (Fin 4) R :=
  a • firstCreator R+b • secondCreator R

theorem creation_square_zero (a b : R) : creation R a b * creation R a b = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [creation, firstCreator, secondCreator, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

variable {K : Type v}

def linearCreation (i j : K) : (K →₀ R) →ₗ[R] Matrix (Fin 4) (Fin 4) R where
  toFun x := creation R (x i) (x j)
  map_add' x y := by ext a b; simp [creation, add_smul]; ring
  map_smul' c x := by ext a b; simp [creation, smul_add, smul_smul]; ring

def detector (i j : K) : ExteriorAlgebra R (K →₀ R) →ₐ[R] Matrix (Fin 4) (Fin 4) R :=
  ExteriorAlgebra.lift R ⟨linearCreation R i j, fun x => creation_square_zero R (x i) (x j)⟩

def odd (i : K) : ExteriorAlgebra R (K →₀ R) :=
  ExteriorAlgebra.ι R (Finsupp.single i 1)

theorem odd_square_zero (i : K) : odd R i*odd R i=0 :=
  ExteriorAlgebra.ι_sq_zero _

theorem detector_odd [DecidableEq K] (i j k : K) (hij : i ≠ j) :
    detector R i j (odd R k) =
      if k=i then firstCreator R else if k=j then secondCreator R else 0 := by
  classical
  simp only [detector, odd, ExteriorAlgebra.lift_ι_apply, linearCreation]
  by_cases hi : k=i
  · subst k
    simp [creation, hij, Ne.symm hij]
  · by_cases hj : k=j
    · subst k
      simp [creation, hij, Ne.symm hij]
    · simp [creation, hi, hj, Ne.symm hi, Ne.symm hj]

def readOddPair (i j : K) (z : ExteriorAlgebra R (K →₀ R)) : R :=
  detector R i j z 3 0

section CrossSector
variable {A : Type v} {B : Type w} [Fintype A] [Fintype B]

def chargedSum (Y : A → B → R) : ExteriorAlgebra R (Sum A B →₀ R) :=
  ∑ a, ∑ b, Y a b • (odd R (Sum.inl a)*odd R (Sum.inr b))

theorem coefficient_reconstruction (Y : A → B → R) (i : A) (j : B) :
    readOddPair R (Sum.inl i) (Sum.inr j) (chargedSum R Y)=Y i j := by
  classical
  simp [readOddPair, chargedSum, map_sum, map_smul, map_mul, detector_odd,
    Matrix.mul_apply, Fin.sum_univ_succ, firstCreator, secondCreator]

theorem chargedSum_injective : Function.Injective (chargedSum R (A:=A) (B:=B)) := by
  intro Y Z h
  funext i j
  have hh := congrArg (readOddPair R (Sum.inl i) (Sum.inr j)) h
  simpa only [coefficient_reconstruction] using hh

theorem nonzero_charged_operation (Y : A → B → R) (i : A) (j : B) (h : Y i j ≠ 0) :
    chargedSum R Y ≠ 0 := by
  intro hz
  have hh := coefficient_reconstruction R Y i j
  rw [hz] at hh
  have : Y i j=0 := by simpa [readOddPair] using hh.symm
  exact h this

end CrossSector
end AASCKleinGordon.StructuralSM.ChargedPolynomial
