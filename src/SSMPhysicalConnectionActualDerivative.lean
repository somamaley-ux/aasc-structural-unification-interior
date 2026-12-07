import SSMPhysicalConnectionFunctionJets

/-! The formal transformed jet is the derivative of the actual C² local
gauge function and C¹ potential function. The curvature law is therefore an
actual local-function statement, not only a formal polynomial identity. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalConnection

variable {D E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedRing R] [NormedAlgebra ℝ R] [HasSummableGeomSeries R]

omit [NormedRing R] [NormedAlgebra ℝ R] [HasSummableGeomSeries R] in
private theorem connection_jet_ext (X Y : ConnectionJet D R)
    (hv : X.value = Y.value) (hd : X.derivative = Y.derivative) : X = Y := by
  cases X
  cases Y
  cases hv
  cases hd
  rfl

theorem actual_transformed_function_derivative (g : E → R) (A : D → E → R)
    (e : D → E) (p : E) (u : Rˣ) (hg : g p = (u : R))
    (smooth : ContDiffAt ℝ 2 g p) (dA : ∀ j, DifferentiableAt ℝ (A j) p)
    (i j : D) :
    fderiv ℝ (transformedFunction g A e j) p (e i) =
      (transformConnection (functionFrameJet g e p u hg smooth)
        (functionConnectionJet A e p)).derivative i j := by
  have dg : DifferentiableAt ℝ g p := smooth.differentiableAt (by norm_num)
  have d2g : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have dinv : DifferentiableAt ℝ (fun x => Ring.inverse (g x)) p :=
    dg.inverse (hg.symm ▸ u.isUnit)
  have dj := d2g.hasFDerivAt.clm_apply (hasFDerivAt_const (e j) p)
  have h := (((dg.hasFDerivAt.mul' (dA j).hasFDerivAt).mul' dinv.hasFDerivAt).sub
    (dj.mul' dinv.hasFDerivAt))
  change fderiv ℝ ((g * A j * (fun x => Ring.inverse (g x))) -
    (fun x => fderiv ℝ g x (e j)) * (fun x => Ring.inverse (g x))) p (e i) = _
  rw [h.fderiv]
  simp [transformConnection, functionConnectionJet, functionFrameJet,
    inverseDerivative, hg, actual_inverse_function_derivative g p u hg dg]
  noncomm_ring

theorem actual_function_curvature_covariance (g : E → R) (A : D → E → R)
    (e : D → E) (p : E) (u : Rˣ) (hg : g p = (u : R))
    (smooth : ContDiffAt ℝ 2 g p) (dA : ∀ j, DifferentiableAt ℝ (A j) p)
    (i j : D) :
    curvature (functionConnectionJet (transformedFunction g A e) e p) i j =
      (u : R) * curvature (functionConnectionJet A e p) i j * ((u⁻¹ : Rˣ) : R) := by
  have hjet : functionConnectionJet (transformedFunction g A e) e p =
      transformConnection (functionFrameJet g e p u hg smooth)
        (functionConnectionJet A e p) := by
    apply connection_jet_ext
    · funext k
      exact actual_transformed_function_value g A e p u hg smooth k
    · funext k l
      exact actual_transformed_function_derivative g A e p u hg smooth dA k l
  rw [hjet]
  exact actual_curvature_change_of_frame _ _ i j

end AASCKleinGordon.StructuralSM.PhysicalConnection
