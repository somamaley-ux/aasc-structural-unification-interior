import SSMSourceQualifiedPointwiseSpurionNonclosure
import Mathlib.LinearAlgebra.UnitaryGroup

/-! The pointwise-fitting counterexample already occurs in the source's
three-generation SU(3)Q × SU(3)u × SU(3)d formal MFV group. The concrete
determinant-one diagonal unitary is proved admissible, not supplied as a
membership certificate. This is an actual failed covariance equation, not a
claim that every non-polynomial/convergent MFV candidate fails the target.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.SpurionPolynomial
open Matrix MatrixGram Flavor

def actualMFVSigns (i : Fin 3) : ℂ := if i=2 then 1 else -1

def actualMFVSignUnitary : unitary (Mat (Fin 3)) :=
  ⟨diagonal actualMFVSigns,by
    constructor
    · rw [Matrix.star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal]
      change diagonal (fun i => star (actualMFVSigns i)*actualMFVSigns i) = 1
      have signs : ∀ i,star (actualMFVSigns i)*actualMFVSigns i=1 := by
        intro i
        unfold actualMFVSigns
        split_ifs <;> norm_num
      simp only [signs,diagonal_one]
    · rw [Matrix.star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal]
      change diagonal (fun i => actualMFVSigns i*star (actualMFVSigns i)) = 1
      have signs : ∀ i,actualMFVSigns i*star (actualMFVSigns i)=1 := by
        intro i
        unfold actualMFVSigns
        split_ifs <;> norm_num
      simp only [signs,diagonal_one]⟩

theorem actual_mfv_sign_determinant_one : (actualMFVSignUnitary : Mat (Fin 3)).det = 1 := by
  simp [actualMFVSignUnitary,Matrix.det_diagonal,actualMFVSigns,Fin.prod_univ_succ,
    show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide]

theorem actual_mfv_sign_is_special_unitary :
    (actualMFVSignUnitary : Mat (Fin 3)) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  ⟨actualMFVSignUnitary.property,actual_mfv_sign_determinant_one⟩

def actualMFVFailureArrow : FlavorGroup (Fin 3) := (actualMFVSignUnitary,1,1)

theorem actual_source_su3_pointwise_fitting_failure :
    ∃ g : FlavorGroup (Fin 3),
      ((g.1 : Mat (Fin 3)) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧
       (g.2.1 : Mat (Fin 3)) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧
       (g.2.2 : Mat (Fin 3)) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) ∧
      ∃ Y : YukawaPair (Fin 3),
        coordinateOnlyLaw 0 (g • Y) ≠ conjugate g.1 (coordinateOnlyLaw 0 Y) := by
  refine ⟨actualMFVFailureArrow,⟨actual_mfv_sign_is_special_unitary,one_mem _,one_mem _⟩,⟨1,0⟩,?_⟩
  intro equality
  have atZero := congrArg (fun M : Mat (Fin 3) => M 0 0) equality
  have fixed : conjugate actualMFVFailureArrow.1 (coordinateOnlyLaw 0 (⟨1,0⟩ : YukawaPair (Fin 3))) = 1 := by
    simp [coordinateOnlyLaw,conjugate_one]
  rw [fixed] at atZero
  have up : (actualMFVFailureArrow • (⟨1,0⟩ : YukawaPair (Fin 3))).up =
      (actualMFVSignUnitary : Mat (Fin 3)) := by
    change (actualMFVSignUnitary : Mat (Fin 3)) * 1 * star (1 : Mat (Fin 3)) = _
    simp
  norm_num [coordinateOnlyLaw,up,actualMFVSignUnitary,
    actualMFVSigns,show (0 : Fin 3) ≠ 2 by decide] at atZero

end AASCKleinGordon.StructuralSM.SourceQualified.SpurionPolynomial
