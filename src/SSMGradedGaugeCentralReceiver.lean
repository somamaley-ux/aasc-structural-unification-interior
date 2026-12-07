import SSMGradedGaugePhysicalKernel

/-! Whole graded action on the actual common-kernel quotient, built from
the six retained quotient carrier actions. Exact receiving squares are proved
before using them to identify the whole graded kernel. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open ActualGauge
universe u

def quotientComponentQuark := transportRepresentation smDescendedQuark quarkCoordinates
def quotientComponentUp := transportRepresentation smDescendedUp (dualCoordinates (Fin 3))
def quotientComponentDown := transportRepresentation smDescendedDown (dualCoordinates (Fin 3))
def quotientComponentLepton := smDescendedLepton
def quotientComponentCharged := smDescendedCharged
def quotientComponentHiggs := smDescendedHiggs
def quotientComponentConjugateHiggs :=
  transportRepresentation (contragredient.comp smDescendedHiggs) (dualCoordinates (Fin 2))

def quotientFieldTupleRepresentation (I : Type u) :
    (SMGroup ⧸ smCommonKernel) →* (FieldTuple I ≃ₗ[ℂ] FieldTuple I) :=
  productRepresentation (pointwiseRepresentation (I×Fin 2) quotientComponentQuark)
    (productRepresentation (pointwiseRepresentation (I×Fin 2) quotientComponentLepton)
      (productRepresentation (pointwiseRepresentation (I×Fin 2) quotientComponentUp)
        (productRepresentation (pointwiseRepresentation (I×Fin 2) quotientComponentDown)
          (pointwiseRepresentation (I×Fin 2) quotientComponentCharged))))

def quotientConjugateFieldTupleRepresentation (I : Type u) :
    (SMGroup ⧸ smCommonKernel) →* (FieldTuple I ≃ₗ[ℂ] FieldTuple I) :=
  productRepresentation (pointwiseRepresentation (I×Fin 2)
      (coordinateDualRepresentation (Fin 3×Fin 2) quotientComponentQuark))
    (productRepresentation (pointwiseRepresentation (I×Fin 2)
        (coordinateDualRepresentation (Fin 2) quotientComponentLepton))
      (productRepresentation (pointwiseRepresentation (I×Fin 2)
          (coordinateDualRepresentation (Fin 3) quotientComponentUp))
        (productRepresentation (pointwiseRepresentation (I×Fin 2)
            (coordinateDualRepresentation (Fin 3) quotientComponentDown))
          (pointwiseRepresentation (I×Fin 2)
            (transportRepresentation (contragredient.comp quotientComponentCharged) scalarDualCoordinates)))))

def quotientPhysicalOddRepresentation (I : Type u) :
    (SMGroup ⧸ smCommonKernel) →* ((OddIndex I → ℂ) ≃ₗ[ℂ] (OddIndex I → ℂ)) :=
  transportRepresentation
    (productRepresentation (quotientFieldTupleRepresentation I) (quotientConjugateFieldTupleRepresentation I))
    (oddComponentCoordinates I).symm

def quotientPhysicalEvenRepresentation :
    (SMGroup ⧸ smCommonKernel) →* ((ChargedSM.EvenIndex → ℂ) ≃ₗ[ℂ] (ChargedSM.EvenIndex → ℂ)) :=
  transportRepresentation (productRepresentation quotientComponentHiggs quotientComponentConjugateHiggs)
    evenComponentCoordinates.symm

theorem quotient_physical_odd_square (I : Type u) (g : SMGroup) :
    quotientPhysicalOddRepresentation I (QuotientGroup.mk g)=physicalOddRepresentation I g := rfl

theorem quotient_physical_even_square (g : SMGroup) :
    quotientPhysicalEvenRepresentation (QuotientGroup.mk g)=physicalEvenRepresentation g := rfl

def quotientGradedAction (I : Type u) [Fintype I] :
    (SMGroup ⧸ smCommonKernel) →* (ChargedTensorAlgebra I ≃ₐ[ℂ] ChargedTensorAlgebra I) :=
  wholeAlgebraAction
    (freeCoordinateDualRepresentation ChargedSM.EvenIndex quotientPhysicalEvenRepresentation)
    (freeCoordinateDualRepresentation (OddIndex I) (quotientPhysicalOddRepresentation I))

def quotientRetainedLawAction (I : Type u) [Fintype I] :
    (SMGroup ⧸ smCommonKernel) →* (ChargedSM.LawAlgebra I ≃ₐ[ℂ] ChargedSM.LawAlgebra I) :=
  transportAlgebraAction (quotientGradedAction I) (chargedTensorEquiv I)

theorem quotient_graded_action_square (I : Type u) [Fintype I] (g : SMGroup) :
    quotientGradedAction I (QuotientGroup.mk g)=actualGradedAction I g := rfl

theorem quotient_retained_action_square (I : Type u) [Fintype I] (g : SMGroup) :
    quotientRetainedLawAction I (QuotientGroup.mk g)=actualRetainedLawAction I g := rfl

end AASCKleinGordon.StructuralSM.GradedGauge
