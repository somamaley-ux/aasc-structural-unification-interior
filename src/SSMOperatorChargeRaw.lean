import SSMCommonBosonicJetWholeAction
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! An independent all-ordered-derivative raw local superalgebra on the SAME
received Higgs/conjugate and all-left Weyl/conjugate components. Gauge field
strengths are raw even matrix components; antisymmetry, curvature identities,
IBP/EOM/Fierz and invariant contraction exhaustion are not imposed by definition.
Canonical weights below are TWICE the dimension, so no half-integer is rounded.
No family cardinality, invariant basis or neutral decomposition is received. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorCharge
open GradedGauge LocalLaw
open scoped TensorProduct
universe u

abbrev DerivativeWord := List (Fin 4)

inductive StrengthComponent where
  | color (a b : Fin 3) (mu nu : Fin 4)
  | weak (a b : Fin 2) (mu nu : Fin 4)
  | abelian (mu nu : Fin 4)
  deriving DecidableEq

abbrev EvenBase := ChargedSM.EvenIndex ⊕ StrengthComponent
abbrev EvenJet := EvenBase × DerivativeWord
abbrev OddJet (I : Type u) := OddIndex I × DerivativeWord
abbrev EvenJetPolynomial := MvPolynomial EvenJet ℂ
abbrev LocalJetAlgebra (I : Type u) :=
  EvenJetPolynomial ⊗[ℂ] ExteriorAlgebra ℂ (OddJet I →₀ ℂ)

def evenTwiceWeight (k : EvenJet) : ℕ :=
  (match k.1 with | .inl _ => 2 | .inr _ => 4) + 2*k.2.length

def oddTwiceWeight {I : Type u} (k : OddJet I) : ℕ := 3 + 2*k.2.length

def oddSpecies {I : Type u} : OddIndex I → ChiralSpecies
  | .inl (.inl _, _) => .quarkDoublet
  | .inl (.inr _, _) => .leptonDoublet
  | .inr (.inl _, _) => .upConjugate
  | .inr (.inr (.inl _), _) => .downConjugate
  | .inr (.inr (.inr _), _) => .chargedConjugate

def oddConjugate {I : Type u} : OddIndex I → Bool
  | .inl (_, b) => b
  | .inr (_, b) => b

/-- Physical all-left primitive3B. The coordinate pullback action is compared
to its INVERSE phase later; the sign is not silently changed here. -/
def oddBaryon3 {I : Type u} (k : OddIndex I) : ℤ :=
  if oddConjugate k then -colorTriality (oddSpecies k) else colorTriality (oddSpecies k)

def jetBaryon3 {I : Type u} (k : OddJet I) : ℤ := oddBaryon3 k.1

theorem odd_baryon3_bound {I : Type u} (k : OddIndex I) :
    -1 ≤ oddBaryon3 k ∧ oddBaryon3 k ≤ 1 := by
  have h : -1 ≤ colorTriality (oddSpecies k) ∧ colorTriality (oddSpecies k) ≤ 1 := by
    cases oddSpecies k <;> decide
  unfold oddBaryon3
  split_ifs <;> omega

def evenGenerator (I : Type u) (k : EvenJet) : LocalJetAlgebra I :=
  MvPolynomial.X k ⊗ₜ[ℂ] 1

def oddGenerator (I : Type u) (k : OddJet I) : LocalJetAlgebra I :=
  1 ⊗ₜ[ℂ] ExteriorAlgebra.ι ℂ (Finsupp.single k (1 : ℂ))

structure Monomial (I : Type u) where
  even : List EvenJet
  odd : List (OddJet I)

def monomialValue {I : Type u} (m : Monomial I) : LocalJetAlgebra I :=
  (m.even.map (evenGenerator I)).prod * (m.odd.map (oddGenerator I)).prod

def twiceDimension {I : Type u} (m : Monomial I) : ℕ :=
  (m.even.map evenTwiceWeight).sum + (m.odd.map oddTwiceWeight).sum

def monomialBaryon3 {I : Type u} (m : Monomial I) : ℤ :=
  (m.odd.map jetBaryon3).sum

/-- A raw canonical-weight filtration, defined from ALL monomials. It is not
an original physical admission predicate or an invariant-basis certificate. -/
def twiceCanonicalSpan (I : Type u) (n : ℕ) : Submodule ℂ (LocalJetAlgebra I) :=
  Submodule.span ℂ {p | ∃ m : Monomial I, twiceDimension m ≤ n ∧ monomialValue m = p}

theorem odd_weight_sum_lower {I : Type u} (os : List (OddJet I)) :
    3*os.length ≤ (os.map oddTwiceWeight).sum := by
  induction os with
  | nil => simp
  | cons o os ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, oddTwiceWeight]
    omega

theorem monomial_fermion_dimension_bound {I : Type u} (m : Monomial I) :
    3*m.odd.length ≤ twiceDimension m := by
  have h := odd_weight_sum_lower m.odd
  unfold twiceDimension
  omega

theorem baryon_sum_bound {I : Type u} (os : List (OddJet I)) :
    -(os.length : ℤ) ≤ (os.map jetBaryon3).sum ∧
      (os.map jetBaryon3).sum ≤ (os.length : ℤ) := by
  induction os with
  | nil => simp
  | cons o os ih =>
    have h := odd_baryon3_bound o.1
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one,
      List.map_cons, List.sum_cons, jetBaryon3]
    omega

theorem dimension_four_baryon_bound {I : Type u} (m : Monomial I)
    (hd : twiceDimension m ≤ 8) :
    -2 ≤ monomialBaryon3 m ∧ monomialBaryon3 m ≤ 2 := by
  have hf := monomial_fermion_dimension_bound m
  have hn : m.odd.length ≤ 2 := by omega
  have hnz : (m.odd.length : ℤ) ≤ 2 := by exact_mod_cast hn
  have hb := baryon_sum_bound m.odd
  unfold monomialBaryon3
  omega

end AASCKleinGordon.StructuralSM.OperatorCharge
