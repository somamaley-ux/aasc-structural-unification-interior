import SSMCommonBosonicJetEvenEvaluation
import SSMCommonBosonicJetPhysicalRows

/-! The complete evaluation square is specialized to the actual physical
Higgs representation. The two independent conjugate coordinate rows are
retained before the physical conjugacy substitution. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CommonBosonicJet
open BosonicJet GradedGauge PhysicalConnection

def evenMatrixValues (M : WeakMatrix) (x : ChargedSM.EvenIndex → ℂ) :
    ChargedSM.EvenIndex → ℂ := Sum.elim
      (fun a => ∑ b, M a b * x (.inl b))
      (fun a => ∑ b, star (M a b) * x (.inr b))

theorem actual_even_read_row (M : WeakMatrix) (x : ChargedSM.EvenIndex → ℂ)
    (k : ChargedSM.EvenIndex) :
    evenLinearRead x (evenRowLinear M (Finsupp.single k 1)) = evenMatrixValues M x k := by
  classical
  cases k with
  | inl a => simp [even_row_field, evenLinearRead, evenMatrixValues]
  | inr a => simp [even_row_conjugate, evenLinearRead, evenMatrixValues]

theorem actual_physical_even_values (g : ActualGauge.SMGroup)
    (x : ChargedSM.EvenIndex → ℂ) :
    transformedEvenValues
      (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation g⁻¹) x =
      evenMatrixValues (higgsMatrix g) x := by
  funext k
  change evenLinearRead x
    ((freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation
      g⁻¹).toLinearMap (Finsupp.single k 1)) = _
  rw [← actual_even_forward_row_linear, actual_even_read_row]

theorem actual_physical_even_derivatives (g : ActualGauge.SMGroup)
    (V : Fin 4 → WeakMatrix) (x : ChargedSM.EvenIndex → ℂ)
    (dx : Fin 4 → ChargedSM.EvenIndex → ℂ) :
    transformedEvenDerivatives
      (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation g⁻¹)
      (fun mu => evenRowLinear (V mu)) x dx =
      fun mu => evenMatrixValues (higgsMatrix g) (dx mu) + evenMatrixValues (V mu) x := by
  funext mu k
  change evenLinearRead (dx mu)
    ((freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation
      g⁻¹).toLinearMap (Finsupp.single k 1)) +
        evenLinearRead x (evenRowLinear (V mu) (Finsupp.single k 1)) = _
  rw [← actual_even_forward_row_linear, actual_even_read_row, actual_even_read_row]
  rfl

theorem actual_entire_physical_even_evaluation_square (g : ActualGauge.SMGroup)
    (V : Fin 4 → WeakMatrix) (x : ChargedSM.EvenIndex → ℂ)
    (dx : Fin 4 → ChargedSM.EvenIndex → ℂ) (P : HiggsJetPolynomial) :
    sameJetEvaluation x dx (evenFirstAction
      (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation g⁻¹)
      (fun mu => evenRowLinear (V mu)) P) =
    sameJetEvaluation (evenMatrixValues (higgsMatrix g) x)
      (fun mu => evenMatrixValues (higgsMatrix g) (dx mu) + evenMatrixValues (V mu) x) P := by
  rw [actual_entire_even_evaluation_square, actual_physical_even_values,
    actual_physical_even_derivatives]

def physicalEvenValues (H : Fin 2 → ℂ) : ChargedSM.EvenIndex → ℂ :=
  Sum.elim H (fun a => star (H a))

theorem actual_matrix_rows_physical_values (M : WeakMatrix) (H : Fin 2 → ℂ) :
    evenMatrixValues M (physicalEvenValues H) = physicalEvenValues (M.mulVec H) := by
  funext k
  cases k with
  | inl a => rfl
  | inr a => simp [evenMatrixValues, physicalEvenValues, Matrix.mulVec, dotProduct,
      star_mul, mul_comm]

theorem actual_physical_values_add (H K : Fin 2 → ℂ) :
    physicalEvenValues H + physicalEvenValues K = physicalEvenValues (H + K) := by
  funext k
  cases k <;> simp [physicalEvenValues]

theorem actual_entire_conjugate_higgs_evaluation_square (g : ActualGauge.SMGroup)
    (V : Fin 4 → WeakMatrix) (H : Fin 2 → ℂ) (dH : Fin 4 → Fin 2 → ℂ)
    (P : HiggsJetPolynomial) :
    sameJetEvaluation (physicalEvenValues H) (fun mu => physicalEvenValues (dH mu))
      (evenFirstAction
        (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation g⁻¹)
        (fun mu => evenRowLinear (V mu)) P) =
    sameJetEvaluation (physicalEvenValues ((higgsMatrix g).mulVec H))
      (fun mu => physicalEvenValues
        ((higgsMatrix g).mulVec (dH mu) + (V mu).mulVec H)) P := by
  rw [actual_entire_physical_even_evaluation_square, actual_matrix_rows_physical_values]
  have hd : (fun mu => evenMatrixValues (higgsMatrix g) (physicalEvenValues (dH mu)) +
      evenMatrixValues (V mu) (physicalEvenValues H)) =
      fun mu => physicalEvenValues ((higgsMatrix g).mulVec (dH mu) + (V mu).mulVec H) := by
    funext mu
    rw [actual_matrix_rows_physical_values, actual_matrix_rows_physical_values,
      actual_physical_values_add]
  rw [hd]

end AASCKleinGordon.StructuralSM.CommonBosonicJet
