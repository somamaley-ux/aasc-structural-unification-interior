import SSMGradedGaugeFiniteTensor

/-! Whole graded gauge action of the actual received SM representation.
The action is constructed before asking whether a chosen law is invariant. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
open ActualGauge
universe u

def transportAlgebraAction {G A B : Type*} [Group G]
    [Semiring A] [Algebra ℂ A] [Semiring B] [Algebra ℂ B]
    (ρ : G →* (B ≃ₐ[ℂ] B)) (e : A ≃ₐ[ℂ] B) : G →* (A ≃ₐ[ℂ] A) where
  toFun g := e.trans ((ρ g).trans e.symm)
  map_one' := by ext x;simp
  map_mul' g h := by ext x;simp

theorem transport_algebra_action_square {G A B : Type*} [Group G]
    [Semiring A] [Algebra ℂ A] [Semiring B] [Algebra ℂ B]
    (ρ : G →* (B ≃ₐ[ℂ] B)) (e : A ≃ₐ[ℂ] B) (g : G) (x : A) :
    e (transportAlgebraAction ρ e g x)=ρ g (e x) := by
  simp [transportAlgebraAction]

abbrev ChargedTensorAlgebra (I : Type u) :=
  ChargedSM.EvenPolynomial ⊗[ℂ] ExteriorAlgebra ℂ (OddIndex I →₀ ℂ)

def actualGradedAction (I : Type u) [Fintype I] :
    SMGroup →* (ChargedTensorAlgebra I ≃ₐ[ℂ] ChargedTensorAlgebra I) :=
  wholeAlgebraAction
    (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation)
    (freeCoordinateDualRepresentation (OddIndex I) (physicalOddRepresentation I))

theorem actual_graded_action_monomial (I : Type u) [Fintype I]
    (g : SMGroup) (x : ChargedSM.EvenIndex →₀ ℂ) (y z : OddIndex I →₀ ℂ) :
    actualGradedAction I g
      (polynomialLinear x ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ y*ExteriorAlgebra.ι ℂ z))=
      polynomialLinear (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation g x)
        ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ
          (freeCoordinateDualRepresentation (OddIndex I) (physicalOddRepresentation I) g y)*
          ExteriorAlgebra.ι ℂ
          (freeCoordinateDualRepresentation (OddIndex I) (physicalOddRepresentation I) g z)) :=
  whole_algebra_action_generators _ _ g x y z

def chargedTensorEquiv (I : Type u) :
    ChargedSM.LawAlgebra I ≃ₐ[ℂ] ChargedTensorAlgebra I :=
  (exteriorTensorEquiv ChargedSM.EvenPolynomial (OddIndex I)).restrictScalars ℂ

def actualRetainedLawAction (I : Type u) [Fintype I] :
    SMGroup →* (ChargedSM.LawAlgebra I ≃ₐ[ℂ] ChargedSM.LawAlgebra I) :=
  transportAlgebraAction (actualGradedAction I) (chargedTensorEquiv I)

theorem actual_retained_law_action_square (I : Type u) [Fintype I]
    (g : SMGroup) (x : ChargedSM.LawAlgebra I) :
    chargedTensorEquiv I (actualRetainedLawAction I g x)=
      actualGradedAction I g (chargedTensorEquiv I x) :=
  transport_algebra_action_square (actualGradedAction I) (chargedTensorEquiv I) g x

theorem charged_operation_tensor_square (I : Type u) [Fintype I]
    (Y : ChargedSM.YukawaParameters I) :
    chargedTensorEquiv I (ChargedSM.chargedOperation I Y)=
      ∑ l : ChargedSM.LeftOdd I,∑ r : ChargedSM.RightOdd I,
        ChargedSM.coefficient I Y l r ⊗ₜ[ℂ]
          (ChargedPolynomial.odd ℂ (.inl l)*ChargedPolynomial.odd ℂ (.inr r)) :=
  exterior_tensor_charged_sum ChargedSM.EvenPolynomial (ChargedSM.coefficient I Y)

end AASCKleinGordon.StructuralSM.GradedGauge
