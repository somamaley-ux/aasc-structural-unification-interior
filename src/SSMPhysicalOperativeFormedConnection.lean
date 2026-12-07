import SSMPhysicalOperativeSMFields
import SSMPhysicalSMFunctionJets
import SSMPhysicalPotentialCurvatureStratum
import SSMPhysicalSpecialUnitaryStratum

/-! Actual differentiable physical potential functions form the operative
connection response. This is not an assumption that arbitrary formal jets
are realized. Point membership is the actual original spacetime domain. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.RetainedSource

def originalCoordinateDirection (i : Fin 4) : CoordinatePoint := Pi.single i 1

structure FormedConnectionAt (p : CoordinatePoint) where
  color : Fin 4 → CoordinatePoint → ColorMatrix
  weak : Fin 4 → CoordinatePoint → WeakMatrix
  abelian : Fin 4 → CoordinatePoint → ℂ
  colorRegular : ∀ i, DifferentiableAt ℝ (color i) p
  weakRegular : ∀ i, DifferentiableAt ℝ (weak i) p
  abelianRegular : ∀ i, DifferentiableAt ℝ (abelian i) p
  colorSkew : ∀ i q, star (color i q) = -(color i q)
  colorTrace : ∀ i q, Matrix.trace (color i q) = 0
  weakSkew : ∀ i q, star (weak i q) = -(weak i q)
  weakTrace : ∀ i q, Matrix.trace (weak i q) = 0
  abelianSkew : ∀ i q, star (abelian i q) = -(abelian i q)

def formedConnectionJet (p : CoordinatePoint) (A : FormedConnectionAt p) : SMConnectionJet where
  color := functionConnectionJet A.color originalCoordinateDirection p
  weak := functionConnectionJet A.weak originalCoordinateDirection p
  abelian := functionConnectionJet A.abelian originalCoordinateDirection p

theorem actual_formed_color_curvature_stratum (p : CoordinatePoint)
    (A : FormedConnectionAt p) (i j : Fin 4) :
    let F := curvature (formedConnectionJet p A).color i j
    star F = -F ∧ Matrix.trace F = 0 :=
  actual_potential_function_curvature_stratum A.color originalCoordinateDirection p
    A.colorRegular A.colorSkew A.colorTrace i j

theorem actual_formed_weak_curvature_stratum (p : CoordinatePoint)
    (A : FormedConnectionAt p) (i j : Fin 4) :
    let F := curvature (formedConnectionJet p A).weak i j
    star F = -F ∧ Matrix.trace F = 0 :=
  actual_potential_function_curvature_stratum A.weak originalCoordinateDirection p
    A.weakRegular A.weakSkew A.weakTrace i j

theorem actual_formed_color_function_covariance (p : CoordinatePoint)
    (A : FormedConnectionAt p) (g : SMGaugeFunctionAt p) (i j : Fin 4) :
    curvature (functionConnectionJet
      (transformedFunction (colorFunction g.value) A.color originalCoordinateDirection)
      originalCoordinateDirection p) i j =
      (colorUnit (g.value p) : ColorMatrix) *
        curvature (formedConnectionJet p A).color i j *
        (((colorUnit (g.value p))⁻¹ : ColorMatrixˣ) : ColorMatrix) :=
  actual_color_function_curvature originalCoordinateDirection p g A.color A.colorRegular i j

theorem actual_formed_weak_function_covariance (p : CoordinatePoint)
    (A : FormedConnectionAt p) (g : SMGaugeFunctionAt p) (i j : Fin 4) :
    curvature (functionConnectionJet
      (transformedFunction (weakFunction g.value) A.weak originalCoordinateDirection)
      originalCoordinateDirection p) i j =
      (weakUnit (g.value p) : WeakMatrix) *
        curvature (formedConnectionJet p A).weak i j *
        (((weakUnit (g.value p))⁻¹ : WeakMatrixˣ) : WeakMatrix) :=
  actual_weak_function_curvature originalCoordinateDirection p g A.weak A.weakRegular i j

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def formedSource (x : NeutralSource a s Ω n I) (p : CoordinatePoint)
    (_originalPoint : p ∈ Ω) (A : FormedConnectionAt p) : PhysicalSource a s Ω n I :=
  fromNeutralField a s Ω n I x (formedConnectionJet p A)

theorem actual_formed_source_old_gate (x : NeutralSource a s Ω n I) (p : CoordinatePoint)
    (originalPoint : p ∈ Ω) (A : FormedConnectionAt p) :
    SSMOriginalReceivingRawResponseGrammar.gate a s Ω n PhysicalFieldResponse
        (NeutralSource a s Ω n I) (formedSource a s Ω n I x p originalPoint A) ↔
      neutralSourceGate a s Ω n I x := Iff.rfl

theorem actual_formed_source_same_original_eh (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (p : CoordinatePoint)
    (originalPoint : p ∈ Ω) (A : FormedConnectionAt p) :
    physicalFieldReadout a s Ω n I law (formedSource a s Ω n I x p originalPoint A) p =
      sourceCurvatureReadout a s Ω n I law x p (formedConnectionJet p A) := by
  change sourceCurvatureReadout a s Ω n I law
      (currentNeutral a s Ω n I (fromNeutralField a s Ω n I x (formedConnectionJet p A))) p
      (responseConnection (physicalResponse (formedConnectionJet p A))) = _
  rw [actual_initial_neutral_readback, actual_connection_response_readback]

end AASCKleinGordon.StructuralSM.PhysicalOperative
