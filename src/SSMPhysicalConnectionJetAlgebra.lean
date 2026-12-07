import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Group.Units.Defs

/-! Algebra of actual local connection jets. The change-of-frame input is its
value, first derivatives and symmetric second derivatives. Curvature covariance
is a conclusion, not a field. The generic unit calculation is later restricted
to the actual SU(3), SU(2), U(1) matrices. No claim that every abstract jet is a
geometric function jet or an original admitted source is made here. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalConnection

variable {D R : Type*} [Ring R]

structure ConnectionJet (D R : Type*) where
  value : D → R
  derivative : D → D → R

def curvature (A : ConnectionJet D R) (i j : D) : R :=
  A.derivative i j - A.derivative j i +
    A.value i * A.value j - A.value j * A.value i

theorem curvature_antisymmetric (A : ConnectionJet D R) (i j : D) :
    curvature A j i = -curvature A i j := by
  unfold curvature
  noncomm_ring

structure FrameJet (D R : Type*) [Ring R] where
  frame : Rˣ
  first : D → R
  second : D → D → R
  schwarz : ∀ i j, second i j = second j i

def inverseDerivative (G : FrameJet D R) (i : D) : R :=
  -((G.frame⁻¹ : Rˣ) : R) * G.first i * ((G.frame⁻¹ : Rˣ) : R)

def transformConnection (G : FrameJet D R) (A : ConnectionJet D R) :
    ConnectionJet D R where
  value j := (G.frame : R) * A.value j * ((G.frame⁻¹ : Rˣ) : R) -
    G.first j * ((G.frame⁻¹ : Rˣ) : R)
  derivative i j :=
    G.first i * A.value j * ((G.frame⁻¹ : Rˣ) : R) +
    (G.frame : R) * A.derivative i j * ((G.frame⁻¹ : Rˣ) : R) +
    (G.frame : R) * A.value j * inverseDerivative G i -
    G.second i j * ((G.frame⁻¹ : Rˣ) : R) -
    G.first j * inverseDerivative G i

theorem actual_curvature_change_of_frame (G : FrameJet D R)
    (A : ConnectionJet D R) (i j : D) :
    curvature (transformConnection G A) i j =
      (G.frame : R) * curvature A i j * ((G.frame⁻¹ : Rˣ) : R) := by
  simp only [curvature, transformConnection, inverseDerivative,
    G.schwarz i j, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul,
    mul_assoc, Units.inv_mul_cancel_left]
  noncomm_ring

def constantFrame (g : Rˣ) : FrameJet D R where
  frame := g
  first _ := 0
  second _ _ := 0
  schwarz _ _ := rfl

theorem constant_frame_value (g : Rˣ) (A : ConnectionJet D R) (i : D) :
    (transformConnection (constantFrame g) A).value i =
      (g : R) * A.value i * ((g⁻¹ : Rˣ) : R) := by
  simp [transformConnection, constantFrame]

theorem constant_frame_derivative (g : Rˣ) (A : ConnectionJet D R) (i j : D) :
    (transformConnection (constantFrame g) A).derivative i j =
      (g : R) * A.derivative i j * ((g⁻¹ : Rˣ) : R) := by
  simp [transformConnection, constantFrame, inverseDerivative]

end AASCKleinGordon.StructuralSM.PhysicalConnection
