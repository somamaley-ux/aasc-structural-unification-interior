import SSMFermionFormedConnection

/-! Real affine lines in the independently existing formed raw connection
carrier. Closure of its primitive regularity/Lie equations is proved. The
physical image is REAL linear; conjugate color is not complex linear. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCSemanticExhaustion PhysicalConnection

def formedConnectionAdd (p : CoordinatePoint) (A B : FormedConnectionAt p) : FormedConnectionAt p where
  color := fun j x => A.color j x+B.color j x
  weak := fun j x => A.weak j x+B.weak j x
  abelian := fun j x => A.abelian j x+B.abelian j x
  colorRegular j := (A.colorRegular j).add (B.colorRegular j)
  weakRegular j := (A.weakRegular j).add (B.weakRegular j)
  abelianRegular j := (A.abelianRegular j).add (B.abelianRegular j)
  colorSkew j x := by rw [star_add,A.colorSkew j x,B.colorSkew j x,neg_add]
  weakSkew j x := by rw [star_add,A.weakSkew j x,B.weakSkew j x,neg_add]
  abelianSkew j x := by rw [star_add,A.abelianSkew j x,B.abelianSkew j x,neg_add]
  colorTrace j x := by rw [Matrix.trace_add,A.colorTrace j x,B.colorTrace j x,add_zero]
  weakTrace j x := by rw [Matrix.trace_add,A.weakTrace j x,B.weakTrace j x,add_zero]

def formedConnectionRealSmul (p : CoordinatePoint) (t : ℝ) (A : FormedConnectionAt p) :
    FormedConnectionAt p := by
  have ht : star (t : ℂ)=(t : ℂ) := by simp only [Complex.star_def,Complex.conj_ofReal]
  exact {
    color := fun j x => (t : ℂ) • A.color j x
    weak := fun j x => (t : ℂ) • A.weak j x
    abelian := fun j x => (t : ℂ) • A.abelian j x
    colorRegular := fun j => (A.colorRegular j).const_smul (t : ℂ)
    weakRegular := fun j => (A.weakRegular j).const_smul (t : ℂ)
    abelianRegular := fun j => (A.abelianRegular j).const_smul (t : ℂ)
    colorSkew := fun j x => by rw [star_smul,ht,A.colorSkew j x,smul_neg]
    weakSkew := fun j x => by rw [star_smul,ht,A.weakSkew j x,smul_neg]
    abelianSkew := fun j x => by rw [star_smul,ht,A.abelianSkew j x,smul_neg]
    colorTrace := fun j x => by rw [Matrix.trace_smul,A.colorTrace j x,smul_zero]
    weakTrace := fun j x => by rw [Matrix.trace_smul,A.weakTrace j x,smul_zero] }

def formedConnectionLine (p : CoordinatePoint) (A B : FormedConnectionAt p) (t : ℝ) :
    FormedConnectionAt p := formedConnectionAdd p A (formedConnectionRealSmul p t B)

end AASCKleinGordon.StructuralSM.PhysicalOperative

namespace AASCKleinGordon.StructuralSM.GradedGauge
open AASCSemanticExhaustion AASCMetricConstruction PhysicalConnection PhysicalOperative
open RetainedSource.FlatWeyl RetainedSource.GaugeConnectionImage RetainedSource.GaugeFactorCommutant LocalLaw

/-- Additivity follows from the actual five representation formulas. -/
theorem formed_physical_image_add
    (Bc Dc : Matrix (Fin 3) (Fin 3) ℂ) (Bw Dw : Matrix (Fin 2) (Fin 2) ℂ)
    (b d : ℂ) (f : ChiralSpecies) :
    physicalLieImage (Bc+Dc) (Bw+Dw) (b+d) f=
      physicalLieImage Bc Bw b f+physicalLieImage Dc Dw d f := by
  cases f
  case quarkDoublet =>
    ext ⟨i1,i2⟩ ⟨j1,j2⟩
    simp only [physicalLieImage,rawLieImage,Matrix.add_apply,Matrix.smul_apply,
      Matrix.kronecker_apply,smul_eq_mul]
    ring
  all_goals
    ext i j
    simp only [physicalLieImage,rawLieImage,Matrix.add_apply,Matrix.smul_apply,
      Matrix.map_apply,smul_eq_mul,star_add]
    ring

theorem formed_physical_image_real_smul (t : ℝ)
    (Bc : Matrix (Fin 3) (Fin 3) ℂ) (Bw : Matrix (Fin 2) (Fin 2) ℂ)
    (b : ℂ) (f : ChiralSpecies) :
    physicalLieImage ((t : ℂ) • Bc) ((t : ℂ) • Bw) ((t : ℂ) • b) f=
      (t : ℂ) • physicalLieImage Bc Bw b f := by
  have ht : star (t : ℂ)=(t : ℂ) := by simp only [Complex.star_def,Complex.conj_ofReal]
  cases f
  case quarkDoublet =>
    ext ⟨i1,i2⟩ ⟨j1,j2⟩
    simp only [physicalLieImage,rawLieImage,Matrix.add_apply,Matrix.smul_apply,
      Matrix.kronecker_apply,smul_eq_mul]
    ring
  all_goals
    ext i j
    simp only [physicalLieImage,rawLieImage,Matrix.add_apply,Matrix.smul_apply,
      Matrix.map_apply,smul_eq_mul,star_mul,ht]
    ring

universe u
variable (I : Type u) [Fintype I]

omit [Fintype I] in
theorem fermion_formed_connection_add (p : CoordinatePoint) (A B : FormedConnectionAt p) :
    fermionFormedConnection I p (formedConnectionAdd p A B)=
      fermionFormedConnection I p A+fermionFormedConnection I p B := by
  funext mu
  change fermionSpeciesMatrix I (fun f =>
    physicalLieImage (A.color mu p+B.color mu p) (A.weak mu p+B.weak mu p)
      (A.abelian mu p+B.abelian mu p) f)=_
  simp_rw [formed_physical_image_add]
  exact fermion_formed_species_add I _ _

omit [Fintype I] in
theorem fermion_formed_connection_real_smul (p : CoordinatePoint) (t : ℝ) (A : FormedConnectionAt p) :
    fermionFormedConnection I p (formedConnectionRealSmul p t A)=
      (t : ℂ) • fermionFormedConnection I p A := by
  funext mu
  change fermionSpeciesMatrix I (fun f => physicalLieImage
    ((t : ℂ) • A.color mu p) ((t : ℂ) • A.weak mu p) ((t : ℂ) • A.abelian mu p) f)=_
  simp_rw [formed_physical_image_real_smul]
  exact fermion_species_matrix_smul I _ _

omit [Fintype I] in
theorem fermion_formed_connection_line (p : CoordinatePoint) (A B : FormedConnectionAt p) (t : ℝ) :
    fermionFormedConnection I p (formedConnectionLine p A B t)=
      fermionFormedConnection I p A+(t : ℂ) • fermionFormedConnection I p B := by
  rw [formedConnectionLine,fermion_formed_connection_add,fermion_formed_connection_real_smul]

/-- The gauge tangent is obtained by subtracting TWO actual affine
updates. It is not the affine update of the direction alone. -/
theorem actual_formed_fermion_tangent_image (p : CoordinatePoint)
    (A B : FormedConnectionAt p) (g : GlobalPhysicalGaugeFunction) :
    fermionFormedConnection I p (transformedFormedConnection p (formedConnectionAdd p A B) g)-
        fermionFormedConnection I p (transformedFormedConnection p A g)=
      fermionActualConnectionDirection I (g.value p)⁻¹ (fermionFormedConnection I p B) := by
  rw [actual_formed_fermion_difference,fermion_formed_connection_add]
  simp only [add_sub_cancel_left]

theorem actual_formed_fermion_tangent_current (p : CoordinatePoint)
    (A B : FormedConnectionAt p) (g : GlobalPhysicalGaugeFunction) (sigma : FermionSpinConvention) :
    actualFermionRowFirstLawEquiv I (g.value p)⁻¹ (fermionFormedCorrection I p g)
      (fermionRealCurrent I sigma
        (fermionFormedConnection I p (transformedFormedConnection p (formedConnectionAdd p A B) g)-
          fermionFormedConnection I p (transformedFormedConnection p A g)))=
      fermionRealCurrent I sigma (fermionFormedConnection I p B) := by
  rw [actual_formed_fermion_tangent_image]
  exact actual_fermion_first_real_current_covariance I (g.value p)⁻¹ _ sigma _

theorem actual_formed_fermion_reader_derivative (p : CoordinatePoint)
    (A B : FormedConnectionAt p) (sigma : FermionSpinConvention)
    (hs : ∀ mu,(sigma mu).IsHermitian) (a b : FermionSpinIndex I) (t : ℝ) :
    HasDerivAt (fun r : ℝ => fermionCurrentCoefficient I a b
      (fermionRealKinetic I sigma (fermionFormedConnection I p (formedConnectionLine p A B r))))
      (∑ mu,sigma mu a.2 b.2*fermionFormedConnection I p B mu a.1 b.1) t := by
  simpa only [fermion_formed_connection_line] using
    fermion_real_kinetic_reader_hasDerivAt I sigma (fermionFormedConnection I p A)
      (fermionFormedConnection I p B) hs (actual_formed_fermion_connection_hermitian I p B) a b t

variable {Ω : TopologicalSpace.Opens CoordinatePoint}

theorem actual_formed_fermion_eh_reader_derivative (p : CoordinatePoint)
    (A B : FormedConnectionAt p) (H : MetricSourceProbe Ω)
    (inside : H∈wickOriginalMetricNeighborhood Ω) (a b : FermionSpinIndex I) (t : ℝ) :
    HasDerivAt (fun r : ℝ => fermionCurrentCoefficient I a b
      (fermionEHKineticDensity I H inside p
        (fermionFormedConnection I p (formedConnectionLine p A B r))))
      ((nativeRealClockVolume (originalEHActMetric H p) : ℂ)*
        ∑ mu,fermionFrameSpin (admittedEHPointFrame H inside p) mu a.2 b.2*
          fermionFormedConnection I p B mu a.1 b.1) t := by
  simpa only [fermionEHKineticDensity,fermion_current_coefficient_smul] using
    (actual_formed_fermion_reader_derivative I p A B
      (fermionFrameSpin (admittedEHPointFrame H inside p))
      (fermion_frame_spin_hermitian _) a b t).const_mul
      (nativeRealClockVolume (originalEHActMetric H p) : ℂ)

end AASCKleinGordon.StructuralSM.GradedGauge
