import SSMPhysicalOperativeFormedConnection

/-! Actual transformed potential functions remain formation data.  This
module derives regularity and Lie-algebra equations from an actual C²
physical group function; it does not assume a covariance certificate. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon AASCSemanticExhaustion
open AASCKleinGordon.StructuralSM.PhysicalConnection

theorem actual_transformed_potential_regular
    {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing R] [NormedAlgebra ℝ R] [HasSummableGeomSeries R]
    (g : E → R) (A : Fin 4 → E → R) (e : Fin 4 → E)
    (p : E) (u : Rˣ) (hg : g p = (u : R))
    (smooth : ContDiffAt ℝ 2 g p) (regular : ∀ j, DifferentiableAt ℝ (A j) p)
    (j : Fin 4) : DifferentiableAt ℝ (transformedFunction g A e j) p := by
  have dg : DifferentiableAt ℝ g p := smooth.differentiableAt (by norm_num)
  have d2g : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have dinv : DifferentiableAt ℝ (fun x => Ring.inverse (g x)) p :=
    dg.inverse (hg.symm ▸ u.isUnit)
  have dj := d2g.hasFDerivAt.clm_apply (hasFDerivAt_const (e j) p)
  exact (((dg.hasFDerivAt.mul' (regular j).hasFDerivAt).mul' dinv.hasFDerivAt).sub
    (dj.mul' dinv.hasFDerivAt)).differentiableAt

structure GlobalPhysicalGaugeFunction where
  value : CoordinatePoint → ActualGauge.SMGroup
  colorSmooth : ContDiff ℝ 2 (colorFunction value)
  weakSmooth : ContDiff ℝ 2 (weakFunction value)
  abelianSmooth : ContDiff ℝ 2 (abelianFunction value)

def GlobalPhysicalGaugeFunction.at (g : GlobalPhysicalGaugeFunction)
    (p : CoordinatePoint) : SMGaugeFunctionAt p where
  value := g.value
  colorSmooth := g.colorSmooth.contDiffAt
  weakSmooth := g.weakSmooth.contDiffAt
  abelianSmooth := g.abelianSmooth.contDiffAt

def transformedFormedConnection (p : CoordinatePoint) (A : FormedConnectionAt p)
    (g : GlobalPhysicalGaugeFunction) : FormedConnectionAt p where
  color := transformedFunction (colorFunction g.value) A.color originalCoordinateDirection
  weak := transformedFunction (weakFunction g.value) A.weak originalCoordinateDirection
  abelian := transformedFunction (abelianFunction g.value) A.abelian originalCoordinateDirection
  colorRegular := actual_transformed_potential_regular _ _ _ p
    (colorUnit (g.value p)) rfl g.colorSmooth.contDiffAt A.colorRegular
  weakRegular := actual_transformed_potential_regular _ _ _ p
    (weakUnit (g.value p)) rfl g.weakSmooth.contDiffAt A.weakRegular
  abelianRegular := actual_transformed_potential_regular _ _ _ p
    (abelianUnit (g.value p)) rfl g.abelianSmooth.contDiffAt A.abelianRegular
  colorSkew i q := by
    have h := (actual_color_transformed_potential_stratum q
      (originalCoordinateDirection i) (g.at q) (A.color i q)
      (A.colorSkew i q) (A.colorTrace i q)).1
    simpa [transformedFunction, colorFunction] using h
  colorTrace i q := by
    have h := (actual_color_transformed_potential_stratum q
      (originalCoordinateDirection i) (g.at q) (A.color i q)
      (A.colorSkew i q) (A.colorTrace i q)).2
    simpa [transformedFunction, colorFunction] using h
  weakSkew i q := by
    have h := (actual_weak_transformed_potential_stratum q
      (originalCoordinateDirection i) (g.at q) (A.weak i q)
      (A.weakSkew i q) (A.weakTrace i q)).1
    simpa [transformedFunction, weakFunction] using h
  weakTrace i q := by
    have h := (actual_weak_transformed_potential_stratum q
      (originalCoordinateDirection i) (g.at q) (A.weak i q)
      (A.weakSkew i q) (A.weakTrace i q)).2
    simpa [transformedFunction, weakFunction] using h
  abelianSkew i q := by
    have h := actual_unitary_transformed_potential_skew (abelianFunction g.value)
      q (originalCoordinateDirection i) (fun x => Unitary.coe_mul_star_self _)
      (g.abelianSmooth.differentiable (by simp) q) (A.abelian i q) (A.abelianSkew i q)
    have inverse : Ring.inverse (abelianFunction g.value q) =
        star (abelianFunction g.value q) := by
      change Ring.inverse ((abelianUnit (g.value q) : ℂ)) = _
      rw [Ring.inverse_unit]
      rfl
    simpa only [transformedFunction, inverse] using h

theorem actual_formed_transformation_jet (p : CoordinatePoint)
    (A : FormedConnectionAt p) (g : GlobalPhysicalGaugeFunction) :
    formedConnectionJet p (transformedFormedConnection p A g) =
      transformSMConnection (realizedSMFrameJet originalCoordinateDirection p (g.at p))
        (formedConnectionJet p A) := by
  have extJet {R : Type} (X Y : ConnectionJet (Fin 4) R)
      (hv : X.value = Y.value) (hd : X.derivative = Y.derivative) : X = Y := by
    cases X; cases Y; cases hv; cases hd; rfl
  have extSM (X Y : SMConnectionJet) (hc : X.color = Y.color)
      (hw : X.weak = Y.weak) (ha : X.abelian = Y.abelian) : X = Y := by
    cases X; cases Y; cases hc; cases hw; cases ha; rfl
  apply extSM
  · apply extJet
    · funext j
      exact actual_transformed_function_value _ _ _ p (colorUnit (g.value p)) rfl
        g.colorSmooth.contDiffAt j
    · funext i j
      exact actual_transformed_function_derivative _ _ _ p (colorUnit (g.value p)) rfl
        g.colorSmooth.contDiffAt A.colorRegular i j
  · apply extJet
    · funext j
      exact actual_transformed_function_value _ _ _ p (weakUnit (g.value p)) rfl
        g.weakSmooth.contDiffAt j
    · funext i j
      exact actual_transformed_function_derivative _ _ _ p (weakUnit (g.value p)) rfl
        g.weakSmooth.contDiffAt A.weakRegular i j
  · apply extJet
    · funext j
      exact actual_transformed_function_value _ _ _ p (abelianUnit (g.value p)) rfl
        g.abelianSmooth.contDiffAt j
    · funext i j
      exact actual_transformed_function_derivative _ _ _ p (abelianUnit (g.value p)) rfl
        g.abelianSmooth.contDiffAt A.abelianRegular i j

end AASCKleinGordon.StructuralSM.PhysicalOperative
