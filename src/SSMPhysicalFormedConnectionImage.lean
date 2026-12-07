import SSMPhysicalOperativeFunctionFormation
import SSMPhysicalSmoothGaugeCoordinateDerivatives
import SSMRetainedPhysicalConnectionImage

/-! The physical connection image is computed from actual formed functions.
The represented derivative is an output of actual component smoothness. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon AASCSemanticExhaustion Matrix
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
open AASCKleinGordon.StructuralSM.LocalLaw

def formedPhysicalImage (p : CoordinatePoint) (A : FormedConnectionAt p)
    (j : Fin 4) (f : ChiralSpecies) :=
  physicalLieImage (A.color j p) (A.weak j p) (A.abelian j p) f

def formedRepresentationVelocity (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction)
    (j : Fin 4) (f : ChiralSpecies) :=
  explicitGaugeCurveVelocity (g.value p)
    (fderiv ℝ (colorFunction g.value) p (originalCoordinateDirection j))
    (fderiv ℝ (weakFunction g.value) p (originalCoordinateDirection j))
    (fderiv ℝ (abelianFunction g.value) p (originalCoordinateDirection j)) f

def formedDirectionalGaugeImage (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction)
    (j : Fin 4) (f : ChiralSpecies) :
    Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ := fun i k =>
  deriv (fun t : ℝ => actualChiralCoordinateMatrix f
    (g.value (actualGaugeCoordinateLine p (originalCoordinateDirection j) t)) i k) 0

theorem actual_formed_representation_entry_derivative
    (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction) (j : Fin 4)
    (f : ChiralSpecies) (i k : ChiralGaugeIndex f) :
    HasDerivAt (fun t : ℝ => actualChiralCoordinateMatrix f
      (g.value (actualGaugeCoordinateLine p (originalCoordinateDirection j) t)) i k)
      (formedRepresentationVelocity p g j f i k) 0 := by
  exact actual_smooth_canonical_chiral_coordinate_line p
    (originalCoordinateDirection j) (g.at p) f i k

theorem actual_formed_representation_velocity_is_derivative
    (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction) (j : Fin 4)
    (f : ChiralSpecies) :
    formedRepresentationVelocity p g j f = formedDirectionalGaugeImage p g j f := by
  funext i k
  exact (actual_formed_representation_entry_derivative p g j f i k).deriv.symm

theorem actual_formed_color_value_update (p : CoordinatePoint) (A : FormedConnectionAt p)
    (g : GlobalPhysicalGaugeFunction) (j : Fin 4) :
    (transformedFormedConnection p A g).color j p =
      rawColorUpdate (g.value p) (A.color j p)
        (fderiv ℝ (colorFunction g.value) p (originalCoordinateDirection j)) := by
  have inv : Ring.inverse (colorFunction g.value p) = (g.value p).1.valᴴ := by
    change Ring.inverse ((colorUnit (g.value p) : ColorMatrix)) = _
    rw [Ring.inverse_unit]
    rfl
  change colorFunction g.value p * A.color j p * Ring.inverse (colorFunction g.value p) -
    fderiv ℝ (colorFunction g.value) p (originalCoordinateDirection j) *
      Ring.inverse (colorFunction g.value p) = _
  rw [inv]
  rfl

theorem actual_formed_weak_value_update (p : CoordinatePoint) (A : FormedConnectionAt p)
    (g : GlobalPhysicalGaugeFunction) (j : Fin 4) :
    (transformedFormedConnection p A g).weak j p =
      rawWeakUpdate (g.value p) (A.weak j p)
        (fderiv ℝ (weakFunction g.value) p (originalCoordinateDirection j)) := by
  have inv : Ring.inverse (weakFunction g.value p) = (g.value p).2.1.valᴴ := by
    change Ring.inverse ((weakUnit (g.value p) : WeakMatrix)) = _
    rw [Ring.inverse_unit]
    rfl
  change weakFunction g.value p * A.weak j p * Ring.inverse (weakFunction g.value p) -
    fderiv ℝ (weakFunction g.value) p (originalCoordinateDirection j) *
      Ring.inverse (weakFunction g.value p) = _
  rw [inv]
  rfl

theorem actual_formed_phase_value_update (p : CoordinatePoint) (A : FormedConnectionAt p)
    (g : GlobalPhysicalGaugeFunction) (j : Fin 4) :
    (transformedFormedConnection p A g).abelian j p =
      rawPhaseUpdate (g.value p) (A.abelian j p)
        (fderiv ℝ (abelianFunction g.value) p (originalCoordinateDirection j)) := by
  have inv : Ring.inverse (abelianFunction g.value p) = star (abelianFunction g.value p) := by
    change Ring.inverse ((abelianUnit (g.value p) : ℂ)) = _
    rw [Ring.inverse_unit]
    rfl
  have hz : abelianFunction g.value p * star (abelianFunction g.value p) = 1 :=
    Unitary.coe_mul_star_self _
  change abelianFunction g.value p * A.abelian j p * Ring.inverse (abelianFunction g.value p) -
    fderiv ℝ (abelianFunction g.value) p (originalCoordinateDirection j) *
      Ring.inverse (abelianFunction g.value p) = _
  rw [inv]
  change abelianFunction g.value p * A.abelian j p * star (abelianFunction g.value p) -
    fderiv ℝ (abelianFunction g.value) p (originalCoordinateDirection j) *
      star (abelianFunction g.value p) = A.abelian j p -
    fderiv ℝ (abelianFunction g.value) p (originalCoordinateDirection j) *
      star (abelianFunction g.value p)
  calc
    _ = A.abelian j p * (abelianFunction g.value p * star (abelianFunction g.value p)) -
        fderiv ℝ (abelianFunction g.value) p (originalCoordinateDirection j) *
          star (abelianFunction g.value p) := by ring
    _ = _ := by rw [hz, mul_one]

theorem actual_formed_physical_image_hermitian
    (p : CoordinatePoint) (A : FormedConnectionAt p) (j : Fin 4) (f : ChiralSpecies) :
    Matrix.IsHermitian (formedPhysicalImage p A j f) :=
  physical_lie_image_hermitian _ _ _ (A.colorSkew j p) (A.weakSkew j p)
    (A.abelianSkew j p) f

theorem actual_formed_physical_connection_image
    (p : CoordinatePoint) (A : FormedConnectionAt p) (g : GlobalPhysicalGaugeFunction)
    (j : Fin 4) (f : ChiralSpecies) :
    formedPhysicalImage p (transformedFormedConnection p A g) j f =
      actualChiralCoordinateMatrix f (g.value p) * formedPhysicalImage p A j f *
        actualChiralCoordinateMatrix f (g.value p)⁻¹ +
      (-Complex.I) • (formedRepresentationVelocity p g j f *
        actualChiralCoordinateMatrix f (g.value p)⁻¹) := by
  unfold formedPhysicalImage
  rw [actual_formed_color_value_update, actual_formed_weak_value_update,
    actual_formed_phase_value_update]
  exact actual_physical_connection_image (g.value p) (A.color j p)
    (fderiv ℝ (colorFunction g.value) p (originalCoordinateDirection j))
    (A.weak j p) (fderiv ℝ (weakFunction g.value) p (originalCoordinateDirection j))
    (A.abelian j p) (fderiv ℝ (abelianFunction g.value) p (originalCoordinateDirection j)) f

theorem actual_formed_connection_image_with_actual_derivative
    (p : CoordinatePoint) (A : FormedConnectionAt p) (g : GlobalPhysicalGaugeFunction)
    (j : Fin 4) (f : ChiralSpecies) :
    formedPhysicalImage p (transformedFormedConnection p A g) j f =
      actualChiralCoordinateMatrix f (g.value p) * formedPhysicalImage p A j f *
        actualChiralCoordinateMatrix f (g.value p)⁻¹ +
      (-Complex.I) • (formedDirectionalGaugeImage p g j f *
        actualChiralCoordinateMatrix f (g.value p)⁻¹) := by
  rw [actual_formed_physical_connection_image,
    actual_formed_representation_velocity_is_derivative]

end AASCKleinGordon.StructuralSM.PhysicalOperative
