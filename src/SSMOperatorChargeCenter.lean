import SSMOperatorChargeEvenCenter
import SSMOperatorChargeDerivativeLift
import SSMOperatorChargePhase

/-! The actual pure-SU3-center operation, before the selection theorem.
The free coordinate action is derived from the actual representation's
contragredient inverse row, then lifted along every retained derivative word.
It is not defined to be the desired baryon action. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorCharge
open ActualGauge GradedGauge
open scoped TensorProduct
universe u

theorem free_coordinate_dual_of_diagonal {G K : Type*} [Group G] [Fintype K]
    (rho : G →* ((K → ℂ) ≃ₗ[ℂ] (K → ℂ))) (g : G) (a : K → ℂˣ)
    (h : ∀ (x : K → ℂ) (k : K), rho g x k = (a k : ℂ)*x k) :
    freeCoordinateDualRepresentation K rho g = diagonalEquiv a⁻¹ := by
  classical
  have basis (i j : K) :
      freeCoordinateDualRepresentation K rho g (Finsupp.single i 1) j =
        (diagonalEquiv a⁻¹ (Finsupp.single i 1)) j := by
    rw [coordinate_dual_basis]
    have hi := h (rho g⁻¹ (Pi.single j 1)) i
    have cancel : rho g (rho g⁻¹ (Pi.single j 1)) = Pi.single j 1 := by
      rw [map_inv]
      simp
    rw [cancel] at hi
    have hc : ((a i)⁻¹ : ℂˣ) * a i = 1 := inv_mul_cancel _
    have hcc := congrArg (fun c : ℂˣ => (c : ℂ)) hc
    simp only [Units.val_mul, Units.val_one] at hcc
    have solve : rho g⁻¹ (Pi.single j 1) i =
        (((a i)⁻¹ : ℂˣ) : ℂ) * (Pi.single j (1 : ℂ) : K → ℂ) i := by
      calc
        rho g⁻¹ (Pi.single j 1) i = 1 * rho g⁻¹ (Pi.single j 1) i := by rw [one_mul]
        _ = ((((a i)⁻¹ : ℂˣ) : ℂ)*(a i : ℂ)) * rho g⁻¹ (Pi.single j 1) i := by rw [hcc]
        _ = (((a i)⁻¹ : ℂˣ) : ℂ) * ((a i : ℂ) * rho g⁻¹ (Pi.single j 1) i) := by rw [mul_assoc]
        _ = (((a i)⁻¹ : ℂˣ) : ℂ) * (Pi.single j (1 : ℂ) : K → ℂ) i := by rw [← hi]
    rw [solve, diagonal_equiv_single]
    by_cases hij : i=j
    · subst j; simp
    · simp [hij, Ne.symm hij]
  apply LinearEquiv.ext
  intro x
  have eq : (freeCoordinateDualRepresentation K rho g).toLinearMap =
      (diagonalEquiv a⁻¹).toLinearMap := by
    apply Finsupp.lhom_ext
    intro i c
    have hsingle : Finsupp.single i c = c • Finsupp.single i (1 : ℂ) := by simp
    rw [hsingle, map_smul, map_smul]
    apply congrArg (fun y => c • y)
    ext j
    exact basis i j
  exact LinearMap.congr_fun eq x

theorem actual_center_free_coordinate (I : Type u) [Fintype I]
    (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    freeCoordinateDualRepresentation (OddIndex I) (physicalOddRepresentation I)
      (pureColorCenter z hz) = freePhaseRepresentation oddBaryon3 z⁻¹ := by
  have h := free_coordinate_dual_of_diagonal (physicalOddRepresentation I)
    (pureColorCenter z hz) (unitsCharacter oddBaryon3 z)
    (physical_odd_color_scalar I z hz)
  rw [h]
  change diagonalRepresentation ((unitsCharacter oddBaryon3 z)⁻¹) =
    diagonalRepresentation (unitsCharacter oddBaryon3 z⁻¹)
  exact congrArg diagonalRepresentation (map_inv (unitsCharacter oddBaryon3) z).symm

def actualColorCenterAction (I : Type u) [Fintype I]
    (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    LocalJetAlgebra I ≃ₐ[ℂ] LocalJetAlgebra I :=
  Algebra.TensorProduct.congr (polynomialAut (evenJetCenterFree z hz))
    (exteriorAut (derivativeLiftEquiv
      (freeCoordinateDualRepresentation (OddIndex I) (physicalOddRepresentation I)
        (pureColorCenter z hz))))

/-- Both primitive factors come from actual original component actions;
neutrality of the even part is a proved matrix/profile equation. -/
theorem actual_center_is_inverse_baryon (I : Type u) [Fintype I]
    (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    actualColorCenterAction I z hz = baryonAction I z⁻¹ := by
  unfold actualColorCenterAction
  rw [even_jet_center_free_one, polynomial_aut_one, actual_center_free_coordinate,
    derivative_lift_phase]
  simp [baryonAction, wholeAlgebraAction, polynomial_aut_one]
  rfl

theorem baryon_fixed_of_inverse_fixed (I : Type u) (z : unitary ℂ)
    (p : LocalJetAlgebra I) (h : baryonAction I z⁻¹ p = p) :
    baryonAction I z p = p := by
  have hi := congrArg (baryonAction I z) h
  rw [map_inv] at hi
  simpa using hi.symm

end AASCKleinGordon.StructuralSM.OperatorCharge
