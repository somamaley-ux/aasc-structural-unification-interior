import SSMOperatorChargeCenter
import SSMOperatorChargeConservative

/-! Actual constant-frame restriction to the accepted SAME-H common algebra.
The square holds on every element, before using any old charged-law identity.
There is no assertion that a nonconstant frame has zero derivative. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorCharge
open ActualGauge GradedGauge CommonBosonicJet
open scoped TensorProduct
universe u

theorem first_odd_insert_insert (I : Type u) (j : FermionJetSlot)
    (x : OddIndex I →₀ ℂ) :
    firstOddInsert I (fermionJetInsert ℂ (OddIndex I) j x) =
      derivativeInsert (slotWord j) x := by
  have h : (firstOddInsert I).comp (fermionJetInsert ℂ (OddIndex I) j) =
      derivativeInsert (slotWord j) := by
    apply Finsupp.lhom_ext
    intro k c
    simp [first_odd_insert_single]
  exact LinearMap.congr_fun h x

theorem first_odd_constant_square (I : Type u)
    (f : (OddIndex I →₀ ℂ) ≃ₗ[ℂ] (OddIndex I →₀ ℂ))
    (x : FermionJetIndex (OddIndex I) →₀ ℂ) :
    derivativeLiftEquiv f (firstOddInsert I x) =
      firstOddInsert I (fermionJetFirstEquiv ℂ (OddIndex I) f (fun _ => 0) x) := by
  have h : (derivativeLiftEquiv f).toLinearMap.comp (firstOddInsert I) =
      (firstOddInsert I).comp
        (fermionJetFirstEquiv ℂ (OddIndex I) f (fun _ => 0)).toLinearMap := by
    apply Finsupp.lhom_ext
    rintro ⟨k,j⟩ c
    change derivativeLiftEquiv f (firstOddInsert I (Finsupp.single (k,j) c)) =
      firstOddInsert I
        (fermionJetFirstEquiv ℂ (OddIndex I) f (fun _ => 0) (Finsupp.single (k,j) c))
    rw [first_odd_insert_single, derivative_lift_equiv_single]
    have ins : Finsupp.single (k,j) c =
        fermionJetInsert ℂ (OddIndex I) j (Finsupp.single k c) :=
      (fermion_jet_insert_single ℂ (OddIndex I) j k c).symm
    rw [ins]
    cases j with
    | none => rw [fermion_jet_first_equiv_value, first_odd_insert_insert]
    | some mu =>
      rw [fermion_jet_first_equiv_derivative]
      simp only [LinearMap.zero_apply, map_zero, add_zero, first_odd_insert_insert]
  exact LinearMap.congr_fun h x

theorem first_odd_exterior_constant_square (I : Type u)
    (f : (OddIndex I →₀ ℂ) ≃ₗ[ℂ] (OddIndex I →₀ ℂ))
    (x : ExteriorAlgebra ℂ (FermionJetIndex (OddIndex I) →₀ ℂ)) :
    exteriorAut (derivativeLiftEquiv f) (firstOddExteriorInclude I x) =
      firstOddExteriorInclude I
        (exteriorAut (fermionJetFirstEquiv ℂ (OddIndex I) f (fun _ => 0)) x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap c => simp
  | ι x =>
    simp only [firstOddExteriorInclude, ExteriorAlgebra.map_apply_ι,
      exterior_aut_generator]
    rw [first_odd_constant_square]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem first_equiv_one_zero (K : Type u) :
    fermionJetFirstEquiv ℂ K (1 : (K →₀ ℂ) ≃ₗ[ℂ] (K →₀ ℂ)) (fun _ => 0) = 1 := by
  apply LinearEquiv.ext
  intro x
  exact LinearMap.congr_fun (fermion_jet_first_map_identity ℂ K) x

theorem even_first_one_zero :
    evenFirstAction (1 : EvenFrame) (fun _ => 0) = 1 := by
  unfold evenFirstAction
  rw [first_equiv_one_zero, polynomial_aut_one]
  apply AlgEquiv.ext
  intro p
  change flatToSameHiggsJet (flatToSameHiggsJet.symm p) = p
  exact flatToSameHiggsJet.apply_symm_apply p

theorem actual_center_common_square (I : Type u) [Fintype I]
    (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) (x : CommonJetLaw I) :
    actualColorCenterAction I z hz (commonInclude I x) =
      commonInclude I (commonFirstAction I (pureColorCenter z hz) (fun _ => 0) (fun _ => 0) x) := by
  have he : freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation
      (pureColorCenter z hz) = 1 := by
    unfold freeCoordinateDualRepresentation
    exact transported_one _ _ _
      (coordinate_dual_one _ _ (physical_even_color_one z hz))
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p y =>
    change polynomialAut (evenJetCenterFree z hz) (commonEvenInclude p) ⊗ₜ[ℂ]
      exteriorAut (derivativeLiftEquiv
        (freeCoordinateDualRepresentation (OddIndex I) (physicalOddRepresentation I)
          (pureColorCenter z hz))) (firstOddExteriorInclude I y) =
      commonEvenInclude (evenFirstAction
        (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation
          (pureColorCenter z hz)) (fun _ => 0) p) ⊗ₜ[ℂ]
      firstOddExteriorInclude I (exteriorAut (fermionJetFirstEquiv ℂ (OddIndex I)
        (freeCoordinateDualRepresentation (OddIndex I) (physicalOddRepresentation I)
          (pureColorCenter z hz)) (fun _ => 0)) y)
    rw [he, even_first_one_zero, even_jet_center_free_one, polynomial_aut_one]
    change commonEvenInclude p ⊗ₜ[ℂ] _ = commonEvenInclude p ⊗ₜ[ℂ] _
    rw [first_odd_exterior_constant_square]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem actual_center_original_law_square (I : Type u) [Fintype I]
    (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) (x : ChargedSM.LawAlgebra I) :
    actualColorCenterAction I z hz
      (commonInclude I (commonFermionLawInclude I (fermionJetLawInclude I x))) =
      commonInclude I (commonFermionLawInclude I
        (fermionJetLawInclude I (actualRetainedLawAction I (pureColorCenter z hz) x))) := by
  rw [actual_center_common_square, actual_common_first_original_law_square]

end AASCKleinGordon.StructuralSM.OperatorCharge
