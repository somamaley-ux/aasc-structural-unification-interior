import SSMPhysicalConnectionJetAlgebra
import SSMSpecialUnitaryRestriction

/-! Actual SM-group matrix values with their explicit local derivative data.
The group is the physical SU(3) × SU(2) × U(1), not five-family flavor change.
These are raw jets: geometric realizability or full original source admission
is not inferred from their names. C²-function jets are handled separately.
Curvature and its covariance are computed, not received as fields. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.ActualGauge

abbrev ColorMatrix := Matrix (Fin 3) (Fin 3) ℂ
abbrev WeakMatrix := Matrix (Fin 2) (Fin 2) ℂ

def colorUnit (g : SMGroup) : ColorMatrixˣ := Unitary.toUnits (specialToUnitary 3 g.1)
def weakUnit (g : SMGroup) : WeakMatrixˣ := Unitary.toUnits (specialToUnitary 2 g.2.1)
def abelianUnit (g : SMGroup) : ℂˣ := Unitary.toUnits g.2.2

structure SMConnectionJet where
  color : ConnectionJet (Fin 4) ColorMatrix
  weak : ConnectionJet (Fin 4) WeakMatrix
  abelian : ConnectionJet (Fin 4) ℂ

structure SMFrameJet where
  value : SMGroup
  colorFirst : Fin 4 → ColorMatrix
  colorSecond : Fin 4 → Fin 4 → ColorMatrix
  colorSchwarz : ∀ i j, colorSecond i j = colorSecond j i
  weakFirst : Fin 4 → WeakMatrix
  weakSecond : Fin 4 → Fin 4 → WeakMatrix
  weakSchwarz : ∀ i j, weakSecond i j = weakSecond j i
  abelianFirst : Fin 4 → ℂ
  abelianSecond : Fin 4 → Fin 4 → ℂ
  abelianSchwarz : ∀ i j, abelianSecond i j = abelianSecond j i

def SMFrameJet.colorJet (G : SMFrameJet) : FrameJet (Fin 4) ColorMatrix where
  frame := colorUnit G.value
  first := G.colorFirst
  second := G.colorSecond
  schwarz := G.colorSchwarz

def SMFrameJet.weakJet (G : SMFrameJet) : FrameJet (Fin 4) WeakMatrix where
  frame := weakUnit G.value
  first := G.weakFirst
  second := G.weakSecond
  schwarz := G.weakSchwarz

def SMFrameJet.abelianJet (G : SMFrameJet) : FrameJet (Fin 4) ℂ where
  frame := abelianUnit G.value
  first := G.abelianFirst
  second := G.abelianSecond
  schwarz := G.abelianSchwarz

def transformSMConnection (G : SMFrameJet) (A : SMConnectionJet) : SMConnectionJet where
  color := transformConnection G.colorJet A.color
  weak := transformConnection G.weakJet A.weak
  abelian := transformConnection G.abelianJet A.abelian

theorem actual_sm_curvature_covariance (G : SMFrameJet) (A : SMConnectionJet)
    (i j : Fin 4) :
    curvature (transformSMConnection G A).color i j =
        (colorUnit G.value : ColorMatrix) * curvature A.color i j *
          ((colorUnit G.value)⁻¹ : ColorMatrixˣ) ∧
    curvature (transformSMConnection G A).weak i j =
        (weakUnit G.value : WeakMatrix) * curvature A.weak i j *
          ((weakUnit G.value)⁻¹ : WeakMatrixˣ) ∧
    curvature (transformSMConnection G A).abelian i j = curvature A.abelian i j := by
  refine ⟨actual_curvature_change_of_frame _ _ i j,
    actual_curvature_change_of_frame _ _ i j, ?_⟩
  change curvature (transformConnection G.abelianJet A.abelian) i j = _
  rw [actual_curvature_change_of_frame]
  change (abelianUnit G.value : ℂ) * curvature A.abelian i j *
    (((abelianUnit G.value)⁻¹ : ℂˣ) : ℂ) = _
  rw [mul_comm (abelianUnit G.value : ℂ), mul_assoc, Units.mul_inv, mul_one]

theorem actual_color_determinant_one (G : SMFrameJet) :
    (colorUnit G.value : ColorMatrix).det = 1 := G.value.1.prop.2

theorem actual_weak_determinant_one (G : SMFrameJet) :
    (weakUnit G.value : WeakMatrix).det = 1 := G.value.2.1.prop.2

end AASCKleinGordon.StructuralSM.PhysicalConnection
