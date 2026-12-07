import SSMFermionJetSmoothLaw
import SSMFermionJetCurrentGauge
import SSMPhysicalFormedConnectionImage

/-! The actual formed raw connection, through its proved physical image,
occupies the common-family fermion operand. No desired connection square
or represented derivative is received as an input. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.GradedGauge
open AASCSemanticExhaustion AASCMetricConstruction PhysicalConnection PhysicalOperative
open RetainedSource.FlatWeyl RetainedSource.GaugeTori RetainedSource.GaugeFactorCommutant LocalLaw
universe u
variable (I : Type u) [Fintype I]

omit [Fintype I] in
theorem fermion_formed_species_add
    (M N : ∀ f : ChiralSpecies, Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ) :
    fermionSpeciesMatrix I (fun f => M f+N f)=fermionSpeciesMatrix I M+fermionSpeciesMatrix I N := by
  classical
  ext a b
  simp only [fermionSpeciesMatrix,Matrix.submatrix_apply,Matrix.blockDiagonal'_apply,
    Matrix.of_apply,Matrix.add_apply]
  split_ifs <;> simp_all

def fermionFormedConnection (p : CoordinatePoint) (A : FormedConnectionAt p) :
    FermionConnectionOperand I :=
  fun mu => fermionSpeciesMatrix I (formedPhysicalImage p A mu)

def fermionFormedCorrection (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction) :
    FermionConnectionOperand I :=
  fun mu => fermionSpeciesMatrix I (formedRepresentationVelocity p g mu)

omit [Fintype I] in
theorem fermion_formed_correction_is_smooth (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction) :
    fermionFormedCorrection I p g=
      fermionSmoothForwardCorrection I p (g.at p) originalCoordinateDirection := rfl

omit [Fintype I] in
theorem actual_formed_fermion_entry_derivative (p : CoordinatePoint)
    (g : GlobalPhysicalGaugeFunction) (mu : Fin 4) (a b : FermionInternalIndex I) :
    HasDerivAt (fun t : ℝ => fermionActualGaugeMatrix I
      (g.value (actualGaugeCoordinateLine p (originalCoordinateDirection mu) t)) a b)
      (fermionFormedCorrection I p g mu a b) 0 := by
  rw [fermion_formed_correction_is_smooth]
  exact actual_fermion_smooth_forward_entry I p (originalCoordinateDirection mu) (g.at p) a b

omit [Fintype I] in
theorem actual_formed_fermion_connection_hermitian (p : CoordinatePoint)
    (A : FormedConnectionAt p) (mu : Fin 4) :
    (fermionFormedConnection I p A mu).IsHermitian :=
  fermion_species_matrix_hermitian I _ (actual_formed_physical_image_hermitian p A mu)

theorem actual_formed_fermion_connection_image (p : CoordinatePoint)
    (A : FormedConnectionAt p) (g : GlobalPhysicalGaugeFunction) :
    fermionFormedConnection I p (transformedFormedConnection p A g)=
      fermionActualConnectionTransform I (g.value p)⁻¹ (fermionFormedCorrection I p g)
        (fermionFormedConnection I p A) := by
  funext mu
  have image :
      fermionSpeciesMatrix I (formedPhysicalImage p (transformedFormedConnection p A g) mu)=
        fermionSpeciesMatrix I (fun f => actualChiralCoordinateMatrix f (g.value p))*
          fermionSpeciesMatrix I (formedPhysicalImage p A mu)*
          fermionSpeciesMatrix I (fun f => actualChiralCoordinateMatrix f (g.value p)⁻¹)+
        (-Complex.I) • (fermionSpeciesMatrix I (formedRepresentationVelocity p g mu)*
          fermionSpeciesMatrix I (fun f => actualChiralCoordinateMatrix f (g.value p)⁻¹)) := by
    rw [fermion_species_matrix_multiply,fermion_species_matrix_multiply,
      fermion_species_matrix_multiply,← fermion_species_matrix_smul,← fermion_formed_species_add]
    apply congrArg (fermionSpeciesMatrix I)
    funext f
    exact actual_formed_physical_connection_image p A g mu f
  simpa only [fermionFormedConnection,fermionFormedCorrection,fermionActualConnectionTransform,
    fermionTransformedPotential,fermionActualGaugeMatrix,inv_inv,sub_eq_add_neg,neg_smul] using image

theorem actual_formed_fermion_real_kinetic (p : CoordinatePoint)
    (A : FormedConnectionAt p) (g : GlobalPhysicalGaugeFunction) (sigma : FermionSpinConvention) :
    actualFermionRowFirstLawEquiv I (g.value p)⁻¹ (fermionFormedCorrection I p g)
      (fermionRealKinetic I sigma (fermionFormedConnection I p (transformedFormedConnection p A g)))=
        fermionRealKinetic I sigma (fermionFormedConnection I p A) := by
  rw [actual_formed_fermion_connection_image]
  exact actual_fermion_first_real_kinetic_covariance I (g.value p)⁻¹ _ _ sigma

/-- The inhomogeneous term cancels in an actual difference of two formed
connections. A connection itself is not asserted to transform by Ad. -/
theorem actual_formed_fermion_difference (p : CoordinatePoint)
    (A B : FormedConnectionAt p) (g : GlobalPhysicalGaugeFunction) :
    fermionFormedConnection I p (transformedFormedConnection p B g)-
        fermionFormedConnection I p (transformedFormedConnection p A g)=
      fermionActualConnectionDirection I (g.value p)⁻¹
        (fermionFormedConnection I p B-fermionFormedConnection I p A) := by
  rw [actual_formed_fermion_connection_image,actual_formed_fermion_connection_image]
  funext mu
  simp only [Pi.sub_apply,fermionActualConnectionTransform,fermionTransformedPotential,
    fermionActualConnectionDirection,inv_inv,mul_sub,sub_mul]
  abel

theorem actual_formed_fermion_real_current (p : CoordinatePoint)
    (A B : FormedConnectionAt p) (g : GlobalPhysicalGaugeFunction) (sigma : FermionSpinConvention) :
    actualFermionRowFirstLawEquiv I (g.value p)⁻¹ (fermionFormedCorrection I p g)
      (fermionRealCurrent I sigma
        (fermionFormedConnection I p (transformedFormedConnection p B g)-
          fermionFormedConnection I p (transformedFormedConnection p A g)))=
      fermionRealCurrent I sigma (fermionFormedConnection I p B-fermionFormedConnection I p A) := by
  rw [actual_formed_fermion_difference]
  exact actual_fermion_first_real_current_covariance I (g.value p)⁻¹ _ sigma _

variable {Ω : TopologicalSpace.Opens CoordinatePoint}

theorem actual_formed_fermion_eh_density (p : CoordinatePoint)
    (A : FormedConnectionAt p) (g : GlobalPhysicalGaugeFunction) (H : MetricSourceProbe Ω)
    (inside : H∈wickOriginalMetricNeighborhood Ω) :
    actualFermionRowFirstLawEquiv I (g.value p)⁻¹ (fermionFormedCorrection I p g)
      (fermionEHKineticDensity I H inside p
        (fermionFormedConnection I p (transformedFormedConnection p A g)))=
      fermionEHKineticDensity I H inside p (fermionFormedConnection I p A) := by
  unfold fermionEHKineticDensity
  rw [map_smul,actual_formed_fermion_real_kinetic]

end AASCKleinGordon.StructuralSM.GradedGauge
