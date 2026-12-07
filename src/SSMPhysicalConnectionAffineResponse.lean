import SSMPhysicalConnectionJetAlgebra
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod

/-! The ENTIRE connection first jet changes by a constructed complex-linear
map followed by a constructed translation. This is the actual primitive data
needed by the source-neutral linear/translate response grammar; no desired
intertwiner or compatibility predicate is supplied. Physical real strata and
the original complete-probe envelope remain separately typed obligations. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalConnection

variable {D R : Type*} [Ring R] [Algebra ℂ R]

abbrev ConnectionResponse (D R : Type*) := (D → R) × (D → D → R)

def responseJet (x : ConnectionResponse D R) : ConnectionJet D R := ⟨x.1,x.2⟩
def jetResponse (A : ConnectionJet D R) : ConnectionResponse D R := ⟨A.value,A.derivative⟩

def frameResponseLinear (G : FrameJet D R) :
    ConnectionResponse D R →ₗ[ℂ] ConnectionResponse D R where
  toFun x :=
    (fun j => (G.frame : R) * x.1 j * ((G.frame⁻¹ : Rˣ) : R),
     fun i j => G.first i * x.1 j * ((G.frame⁻¹ : Rˣ) : R) +
       (G.frame : R) * x.2 i j * ((G.frame⁻¹ : Rˣ) : R) +
       (G.frame : R) * x.1 j * inverseDerivative G i)
  map_add' x y := by
    apply Prod.ext
    · funext j
      simp [mul_add, add_mul]
    · funext i j
      simp [mul_add, add_mul]
      noncomm_ring
  map_smul' c x := by
    apply Prod.ext
    · funext j
      simp
    · funext i j
      simp [smul_add]

def frameResponseTranslation (G : FrameJet D R) : ConnectionResponse D R :=
  (fun j => -(G.first j * ((G.frame⁻¹ : Rˣ) : R)),
   fun i j => -(G.second i j * ((G.frame⁻¹ : Rˣ) : R)) -
     G.first j * inverseDerivative G i)

theorem actual_entire_connection_jet_is_affine (G : FrameJet D R)
    (x : ConnectionResponse D R) :
    jetResponse (transformConnection G (responseJet x)) =
      frameResponseLinear G x + frameResponseTranslation G := by
  apply Prod.ext
  · funext j
    simp [jetResponse, transformConnection, responseJet,
      frameResponseLinear, frameResponseTranslation, sub_eq_add_neg]
  · funext i j
    simp [jetResponse, transformConnection, responseJet,
      frameResponseLinear, frameResponseTranslation]
    noncomm_ring

theorem actual_primitive_linear_then_translation (G : FrameJet D R)
    (A : ConnectionJet D R) :
    responseJet (frameResponseLinear G (jetResponse A) + frameResponseTranslation G) =
      transformConnection G A := by
  have h := actual_entire_connection_jet_is_affine G (jetResponse A)
  have read := congrArg responseJet h
  exact read.symm

end AASCKleinGordon.StructuralSM.PhysicalConnection
