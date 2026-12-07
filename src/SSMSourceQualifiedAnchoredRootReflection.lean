import SSMGenerationWeakCPResponse
import SSMGenerationChargedInventory

/-! Actual labelled-root transport derived from a simple anchor equation.
This is a new receiver helper, outside the frozen14 general-Majorana block.
The premise is an actual anchor matrix arrow; projector transport is proved.
No generic classifier, root-compatibility or scientific-admission certificate.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open Matrix
open AASCKleinGordon.StructuralSM GenerationPacket
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem actual_conjugation_compose (U V : unitary (Matrix I I ℂ)) (A : Matrix I I ℂ) :
    Flavor.conjugate (U*V) A = Flavor.conjugate U (Flavor.conjugate V A) := by
  unfold Flavor.conjugate
  change ((U : Matrix I I ℂ) * (V : Matrix I I ℂ)) * A *
    star ((U : Matrix I I ℂ) * (V : Matrix I I ℂ)) = _
  simp only [Matrix.star_mul, Matrix.mul_assoc]

theorem actual_conjugation_inverse_left (U : unitary (Matrix I I ℂ)) (A : Matrix I I ℂ) :
    Flavor.conjugate (star U) (Flavor.conjugate U A) = A := by
  simp only [Flavor.conjugate, Unitary.coe_star, star_star, Matrix.mul_assoc,
    Unitary.coe_star_mul_self, mul_one]
  rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self, one_mul]

theorem actual_conjugation_inverse_right (U : unitary (Matrix I I ℂ)) (A : Matrix I I ℂ) :
    Flavor.conjugate U (Flavor.conjugate (star U) A) = A := by
  simpa only [star_star] using actual_conjugation_inverse_left (star U) A

theorem actual_simple_anchor_fixes_labelled_projector
    (d : I → ℂ) (simple : Function.Injective d) (U : unitary (Matrix I I ℂ))
    (anchor : Flavor.conjugate U (diagonal d) = diagonal d) (i : I) :
    Flavor.conjugate U (lineProjector i) = lineProjector i := by
  have hU := unitary_commuting_diagonal d simple U anchor
  have commute : (U : Matrix I I ℂ) * lineProjector i =
      lineProjector i * (U : Matrix I I ℂ) := by
    rw [hU, lineProjector_eq_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    ext j
    exact mul_comm _ _
  unfold Flavor.conjugate
  rw [commute, Matrix.mul_assoc, U.property.2, mul_one]

theorem actual_anchor_arrow_transports_labelled_root
    (d : I → ℂ) (simple : Function.Injective d)
    (F G U : unitary (Matrix I I ℂ))
    (anchor : Flavor.conjugate U (Flavor.conjugate F (diagonal d)) =
      Flavor.conjugate G (diagonal d)) (i : I) :
    Flavor.conjugate U (Flavor.conjugate F (lineProjector i)) =
      Flavor.conjugate G (lineProjector i) := by
  let V := star G * U * F
  have relative : Flavor.conjugate V (diagonal d) = diagonal d := by
    dsimp only [V]
    rw [actual_conjugation_compose, actual_conjugation_compose, anchor,
      actual_conjugation_inverse_left]
  have fixed := actual_simple_anchor_fixes_labelled_projector d simple V relative i
  have restored := congrArg (Flavor.conjugate G) fixed
  dsimp only [V] at restored
  rw [actual_conjugation_compose, actual_conjugation_compose,
    actual_conjugation_inverse_right] at restored
  exact restored

end AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
