import SSMPhysicalConnectionAffineResponse

/-! The linear part of the actual full-jet gauge response has a constructed
inverse. No desired invertibility or probe-preservation certificate is an
input. This is a local field-coordinate result, not original-probe coverage. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalConnection

variable {D R : Type*} [Ring R] [Algebra ℂ R]

def frameResponseLinearInverse (G : FrameJet D R) :
    ConnectionResponse D R →ₗ[ℂ] ConnectionResponse D R where
  toFun y :=
    (fun j => (((G.frame⁻¹ : Rˣ) : R) * y.1 j) * (G.frame : R),
     fun i j => (((G.frame⁻¹ : Rˣ) : R) * y.2 i j) * (G.frame : R) -
       ((G.frame⁻¹ : Rˣ) : R) * G.first i * ((G.frame⁻¹ : Rˣ) : R) *
         y.1 j * (G.frame : R) +
       ((G.frame⁻¹ : Rˣ) : R) * y.1 j * G.first i)
  map_add' x y := by
    apply Prod.ext
    · funext j
      simp [mul_add, add_mul]
    · funext i j
      simp [mul_add, add_mul]
      noncomm_ring
  map_smul' c y := by
    apply Prod.ext
    · funext j
      simp
    · funext i j
      simp [smul_add, smul_sub]

theorem actual_jet_linear_inverse_left (G : FrameJet D R) (x : ConnectionResponse D R) :
    frameResponseLinearInverse G (frameResponseLinear G x) = x := by
  apply Prod.ext
  · funext j
    simp [frameResponseLinearInverse, frameResponseLinear, mul_assoc]
  · funext i j
    simp [frameResponseLinearInverse, frameResponseLinear, inverseDerivative,
      mul_add, add_mul, mul_assoc]
    noncomm_ring

theorem actual_jet_linear_inverse_right (G : FrameJet D R) (x : ConnectionResponse D R) :
    frameResponseLinear G (frameResponseLinearInverse G x) = x := by
  apply Prod.ext
  · funext j
    simp [frameResponseLinearInverse, frameResponseLinear, mul_assoc]
  · funext i j
    simp [frameResponseLinearInverse, frameResponseLinear, inverseDerivative,
      mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
    noncomm_ring

def frameResponseLinearEquiv (G : FrameJet D R) :
    ConnectionResponse D R ≃ₗ[ℂ] ConnectionResponse D R where
  toLinearMap := frameResponseLinear G
  invFun := frameResponseLinearInverse G
  left_inv := actual_jet_linear_inverse_left G
  right_inv := actual_jet_linear_inverse_right G

end AASCKleinGordon.StructuralSM.PhysicalConnection
