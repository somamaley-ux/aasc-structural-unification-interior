import SSMSourceQualifiedQuarkCPTrace

/-! A finite whole-law MFV branch, not pointwise matrix-algebra fitting.
One fixed formal polynomial with flavour-blind scalar coefficients is evaluated
on the ENTIRE Yukawa family. Its covariance and strict real-coefficient CP
square are derived. A word-degree bound is explicit algebraic input, not a
claim that the full physical EFT power-counting/field grammar has been built.
SYM5 §9 also allows convergent functions and distinct scale/CP conventions;
those larger original targets are not silently reduced to this finite branch.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.SpurionPolynomial
open Matrix MatrixGram FiniteWords Flavor TraceSeparation CPReflection
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev QuarkWordPolynomial := (List Bool) →₀ ℂ

def quarkPolynomialLaw (p : QuarkWordPolynomial) (Y : YukawaPair I) : Mat I :=
  p.sum (fun w c => c • word (leftGrams Y) w)

def WithinWordBound (d : ℕ) (p : QuarkWordPolynomial) : Prop :=
  ∀ w ∈ p.support,w.length ≤ d

theorem actual_one_fixed_polynomial_law_covariance
    (p : QuarkWordPolynomial) (g : FlavorGroup I) (Y : YukawaPair I) :
    quarkPolynomialLaw p (g • Y) = conjugate g.1 (quarkPolynomialLaw p Y) := by
  have grams : leftGrams (g • Y) = fun b => conjugate g.1 (leftGrams Y b) :=
    funext (acted_left_gram g Y)
  simp only [quarkPolynomialLaw,Finsupp.sum,grams]
  simp only [word_conjugate]
  simp only [conjugate,
    Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem actual_entry_conjugation_smul (c : ℂ) (M : Mat I) :
    entryConj (c • M) = star c • entryConj M := by
  ext i j
  simp [entryConj]

theorem actual_strict_coefficient_cp_square
    (p : QuarkWordPolynomial) (realCoefficients : ∀ w,star (p w)=p w) (Y : YukawaPair I) :
    entryConj (quarkPolynomialLaw p Y) = quarkPolynomialLaw p (conjugateQuarkCoefficients Y) := by
  let f : Mat I →+* Mat I := (starRingEnd ℂ).mapMatrix
  change f (∑ w ∈ p.support, p w • word (leftGrams Y) w) =
    ∑ w ∈ p.support,p w • word (leftGrams (conjugateQuarkCoefficients Y)) w
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  change entryConj (p w • word (leftGrams Y) w) = _
  rw [actual_entry_conjugation_smul,realCoefficients,actual_conjugated_left_grams,word_entryConj]

def conjugateCoefficientLaw (p : QuarkWordPolynomial) (Y : YukawaPair I) : Mat I :=
  p.sum (fun w c => star c • word (leftGrams Y) w)

theorem actual_general_coefficient_cp_square (p : QuarkWordPolynomial) (Y : YukawaPair I) :
    entryConj (quarkPolynomialLaw p Y) = conjugateCoefficientLaw p (conjugateQuarkCoefficients Y) := by
  let f : Mat I →+* Mat I := (starRingEnd ℂ).mapMatrix
  change f (∑ w ∈ p.support, p w • word (leftGrams Y) w) =
    ∑ w ∈ p.support,star (p w) • word (leftGrams (conjugateQuarkCoefficients Y)) w
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  change entryConj (p w • word (leftGrams Y) w) = _
  rw [actual_entry_conjugation_smul,actual_conjugated_left_grams,word_entryConj]

theorem actual_fixed_coupling_symmetry_receives_whole_polynomial_law
    (p : QuarkWordPolynomial) (g : FlavorGroup I) (Y : YukawaPair I) (fixed : g • Y = Y) :
    conjugate g.1 (quarkPolynomialLaw p Y) = quarkPolynomialLaw p Y := by
  rw [← actual_one_fixed_polynomial_law_covariance,fixed]

end AASCKleinGordon.StructuralSM.SourceQualified.SpurionPolynomial
