import SSMFermionJetSpeciesMatrixLaws
import SSMFermionJetSpeciesMatrixAction
import SSMFermionJetComponentReception
import SSMRetainedActualGaugeMatrixGroup
import SSMRetainedActualGaugeMatrixUnitarity

/-! Actual full-family matrix laws and the literal profile square on the
same physical odd components used by the universal jets. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open RetainedSource RetainedSource.GaugeTori RetainedSource.GaugeFactorCommutant
open ActualGauge LocalLaw
universe u
variable (I : Type u) [Fintype I]
local instance : DecidableEq I := Classical.decEq I

omit [Fintype I] in
theorem fermion_actual_gauge_matrix_one : fermionActualGaugeMatrix I 1=1 := by
  unfold fermionActualGaugeMatrix
  simp_rw [actual_coordinate_matrix_one]
  exact fermion_species_matrix_one I

theorem fermion_actual_gauge_matrix_multiply (g h : SMGroup) :
    fermionActualGaugeMatrix I (g*h)=fermionActualGaugeMatrix I g*fermionActualGaugeMatrix I h := by
  unfold fermionActualGaugeMatrix
  rw [fermion_species_matrix_multiply]
  simp_rw [actual_coordinate_matrix_mul]

theorem fermion_actual_gauge_matrix_inverse_left (g : SMGroup) :
    fermionActualGaugeMatrix I g⁻¹*fermionActualGaugeMatrix I g=1 := by
  rw [← fermion_actual_gauge_matrix_multiply,inv_mul_cancel,fermion_actual_gauge_matrix_one]

theorem fermion_actual_gauge_matrix_inverse_right (g : SMGroup) :
    fermionActualGaugeMatrix I g*fermionActualGaugeMatrix I g⁻¹=1 := by
  rw [← fermion_actual_gauge_matrix_multiply,mul_inv_cancel,fermion_actual_gauge_matrix_one]

theorem fermion_actual_gauge_matrix_unitary (g : SMGroup) :
    (fermionActualGaugeMatrix I g).conjTranspose*fermionActualGaugeMatrix I g=1 :=
  fermion_species_matrix_unitary I _ (fun f => actual_coordinate_matrix_star_mul f g)

theorem actual_fermion_full_profile_square (g : SMGroup) (v : OddIndex I → ℂ)
    (a : FermionInternalIndex I) (s : Fin 2) :
    physicalOddRepresentation I g v (fermionFieldIndex I (a,s))=
      ∑ b,fermionActualGaugeMatrix I g a b*v (fermionFieldIndex I (b,s)) := by
  obtain ⟨⟨f,i,x⟩,rfl⟩ := (fermionSpeciesCoordinates I).symm.surjective a
  change physicalOddRepresentation I g v
      (fermionFieldIndex I (fermionSpeciesSlot I f i x,s))=_
  have profile := congrFun (actual_fermion_species_profile_square I g v f i s) x
  change physicalOddRepresentation I g v
    (fermionFieldIndex I (fermionSpeciesSlot I f i x,s))=
      fermionSpeciesComponentAction f g (fermionSpeciesProfile I v f i s) x at profile
  rw [profile]
  have component := congrFun (actual_coordinate_matrix_action f g
    ((chiralGaugeCoordinates f).symm (fermionSpeciesProfile I v f i s))) x
  simp only [LinearEquiv.apply_symm_apply] at component
  change (actualChiralCoordinateMatrix f g).mulVec (fermionSpeciesProfile I v f i s) x=
    fermionSpeciesComponentAction f g (fermionSpeciesProfile I v f i s) x at component
  rw [← component]
  exact (fermion_species_matrix_action I (fun f => actualChiralCoordinateMatrix f g)
    (fun b => v (fermionFieldIndex I (b,s))) f i x).symm

end AASCKleinGordon.StructuralSM.GradedGauge
