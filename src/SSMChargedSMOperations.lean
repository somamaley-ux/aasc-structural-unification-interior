import SSMChargedYukawaPolynomial
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Analysis.Complex.Basic

/-! Derivative-free charged part of the marked local jet-law algebra: one
Higgs doublet and its independent conjugate coordinates, independent Weyl and
conjugate odd slots, color contraction and actual weak/spin alternating tensors.
The family I is arbitrary. Fin3 here is color, not a generation premise.
Covariance under the physical group and original standing are separate proofs.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ChargedSM
open ChargedPolynomial
universe u
variable (I : Type u) [Fintype I]

abbrev EvenIndex := Sum (Fin 2) (Fin 2)
abbrev EvenPolynomial := MvPolynomial EvenIndex ℂ
abbrev QComponent := I × Fin 3 × Fin 2 × Fin 2
abbrev LComponent := I × Fin 2 × Fin 2
abbrev UComponent := I × Fin 3 × Fin 2
abbrev EComponent := I × Fin 2
abbrev LeftComponent := Sum (QComponent I) (LComponent I)
abbrev RightComponent := Sum (UComponent I) (Sum (UComponent I) (EComponent I))
abbrev LeftOdd := LeftComponent I × Bool
abbrev RightOdd := RightComponent I × Bool
abbrev LawAlgebra := ExteriorAlgebra EvenPolynomial (Sum (LeftOdd I) (RightOdd I) →₀ EvenPolynomial)

structure YukawaParameters where
  up : I → I → ℂ
  down : I → I → ℂ
  chargedLepton : I → I → ℂ

def epsilon (a b : Fin 2) : ℂ := if a=0 ∧ b=1 then 1 else if a=1 ∧ b=0 then -1 else 0
def higgs (a : Fin 2) : EvenPolynomial := MvPolynomial.X (.inl a)
def conjugateHiggs (a : Fin 2) : EvenPolynomial := MvPolynomial.X (.inr a)
def alternatingHiggs (a : Fin 2) : EvenPolynomial :=
  ∑ b : Fin 2, MvPolynomial.C (epsilon a b) * higgs b

def coefficient (Y : YukawaParameters I) : LeftOdd I → RightOdd I → EvenPolynomial
  | (.inl (i,c,a,s),false),(.inl (j,d,t),false) =>
      if c=d then MvPolynomial.C (Y.up i j*epsilon s t)*alternatingHiggs a else 0
  | (.inl (i,c,a,s),false),(.inr (.inl (j,d,t)),false) =>
      if c=d then MvPolynomial.C (Y.down i j*epsilon s t)*conjugateHiggs a else 0
  | (.inr (i,a,s),false),(.inr (.inr (j,t)),false) =>
      MvPolynomial.C (Y.chargedLepton i j*epsilon s t)*conjugateHiggs a
  | _,_ => 0

def chargedOperation (Y : YukawaParameters I) : LawAlgebra I :=
  chargedSum EvenPolynomial (coefficient I Y)

def upProbe (i j : I) : LawAlgebra I → EvenPolynomial :=
  readOddPair EvenPolynomial (.inl ((.inl (i,0,0,0)),false))
    (.inr ((.inl (j,0,1)),false))
def downProbe (i j : I) : LawAlgebra I → EvenPolynomial :=
  readOddPair EvenPolynomial (.inl ((.inl (i,0,0,0)),false))
    (.inr ((.inr (.inl (j,0,1))),false))
def leptonProbe (i j : I) : LawAlgebra I → EvenPolynomial :=
  readOddPair EvenPolynomial (.inl ((.inr (i,0,0)),false))
    (.inr ((.inr (.inr (j,1))),false))

theorem up_tensor_read (Y : YukawaParameters I) (i j : I) :
    upProbe I i j (chargedOperation I Y)=MvPolynomial.C (Y.up i j)*higgs 1 := by
  rw [upProbe, chargedOperation, coefficient_reconstruction]
  simp [coefficient, epsilon, alternatingHiggs, Fin.sum_univ_succ]

theorem down_tensor_read (Y : YukawaParameters I) (i j : I) :
    downProbe I i j (chargedOperation I Y)=MvPolynomial.C (Y.down i j)*conjugateHiggs 0 := by
  rw [downProbe, chargedOperation, coefficient_reconstruction]
  simp [coefficient, epsilon]

theorem lepton_tensor_read (Y : YukawaParameters I) (i j : I) :
    leptonProbe I i j (chargedOperation I Y)=
      MvPolynomial.C (Y.chargedLepton i j)*conjugateHiggs 0 := by
  rw [leptonProbe, chargedOperation, coefficient_reconstruction]
  simp [coefficient, epsilon]

theorem actual_charged_tensor_reconstruction : Function.Injective (chargedOperation I) := by
  intro Y Z h
  have hu : Y.up=Z.up := by
    funext i j
    have hh := congrArg (upProbe I i j) h
    rw [up_tensor_read,up_tensor_read] at hh
    apply MvPolynomial.C_injective EvenIndex ℂ
    have hn : higgs 1 ≠ (0:EvenPolynomial) := MvPolynomial.X_ne_zero _
    exact mul_right_cancel₀ hn hh
  have hd : Y.down=Z.down := by
    funext i j
    have hh := congrArg (downProbe I i j) h
    rw [down_tensor_read,down_tensor_read] at hh
    apply MvPolynomial.C_injective EvenIndex ℂ
    have hn : conjugateHiggs 0 ≠ (0:EvenPolynomial) := MvPolynomial.X_ne_zero _
    exact mul_right_cancel₀ hn hh
  have he : Y.chargedLepton=Z.chargedLepton := by
    funext i j
    have hh := congrArg (leptonProbe I i j) h
    rw [lepton_tensor_read,lepton_tensor_read] at hh
    apply MvPolynomial.C_injective EvenIndex ℂ
    have hn : conjugateHiggs 0 ≠ (0:EvenPolynomial) := MvPolynomial.X_ne_zero _
    exact mul_right_cancel₀ hn hh
  cases Y
  cases Z
  simp_all

theorem nonzero_up_witness (Y : YukawaParameters I) (i j : I) (h : Y.up i j ≠ 0) :
    chargedOperation I Y ≠ 0 := by
  apply nonzero_charged_operation EvenPolynomial (coefficient I Y)
    ((.inl (i,0,0,0)),false) ((.inl (j,0,1)),false)
  simp [coefficient,epsilon,alternatingHiggs,Fin.sum_univ_succ,higgs,
    mul_ne_zero, h, MvPolynomial.X_ne_zero]

theorem nonzero_down_witness (Y : YukawaParameters I) (i j : I) (h : Y.down i j ≠ 0) :
    chargedOperation I Y ≠ 0 := by
  apply nonzero_charged_operation EvenPolynomial (coefficient I Y)
    ((.inl (i,0,0,0)),false) ((.inr (.inl (j,0,1))),false)
  simp [coefficient,epsilon,conjugateHiggs,mul_ne_zero,h,MvPolynomial.X_ne_zero]

theorem nonzero_lepton_witness (Y : YukawaParameters I) (i j : I)
    (h : Y.chargedLepton i j ≠ 0) : chargedOperation I Y ≠ 0 := by
  apply nonzero_charged_operation EvenPolynomial (coefficient I Y)
    ((.inr (i,0,0)),false) ((.inr (.inr (j,1))),false)
  simp [coefficient,epsilon,conjugateHiggs,mul_ne_zero,h,MvPolynomial.X_ne_zero]

end AASCKleinGordon.StructuralSM.ChargedSM
