import SSMSourceQualifiedFiveUnitaryStabilizer
import Mathlib.GroupTheory.GroupAction.Defs

/-! Actual algebraic residual group, not just a dimension or phase count.
The second factor is the concrete two-sign subgroup of unitary complex numbers.
No anomaly-free quantum/global interpretation or Lie-dimension theorem follows
from this algebraic coefficient stabilizer. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open Matrix
open AASCKleinGordon.StructuralSM Flavor MatrixGram
variable {I : Type*} [Fintype I] [DecidableEq I]

def scalarPhaseHom : unitary ℂ →* unitary (Mat I) where
  toFun := scalarPhase
  map_one' := by
    apply Subtype.ext
    exact diagonal_one
  map_mul' z w := by
    apply Subtype.ext
    change diagonal (fun _ : I => (z : ℂ) * (w : ℂ)) =
      diagonal (fun _ : I => (z : ℂ)) * diagonal (fun _ : I => (w : ℂ))
    rw [diagonal_mul_diagonal]

theorem scalarPhase_injective [Nonempty I] : Function.Injective (scalarPhase (I := I)) := by
  intro z w same
  let base : I := Classical.choice inferInstance
  apply Subtype.ext
  have h := congrArg (fun U : unitary (Mat I) => (U : Mat I) base base) same
  simpa only [scalarPhase, diagonal_apply_eq] using h

def quarkCommonPhaseHom : unitary ℂ →* FlavorGroup I where
  toFun := quarkCommonPhase
  map_one' := Prod.ext scalarPhaseHom.map_one (Prod.ext scalarPhaseHom.map_one scalarPhaseHom.map_one)
  map_mul' z w := Prod.ext (scalarPhaseHom.map_mul z w)
    (Prod.ext (scalarPhaseHom.map_mul z w) (scalarPhaseHom.map_mul z w))

def involutivePhases : Subgroup (unitary ℂ) where
  carrier := {z | (z : ℂ) ^ 2 = 1}
  one_mem' := by change (1 : ℂ) ^ 2 = 1; norm_num
  mul_mem' := by
    intro z w hz hw
    change ((z : ℂ) * (w : ℂ)) ^ 2 = 1
    rw [mul_pow, hz, hw, one_mul]
  inv_mem' := by
    intro z hz
    change ((z⁻¹ : unitary ℂ) : ℂ) ^ 2 = 1
    rw [Unitary.coe_inv, inv_pow, hz, inv_one]

theorem involutive_phase_has_exact_sign (z : involutivePhases) :
    (z.val : ℂ) = 1 ∨ (z.val : ℂ) = -1 :=
  (phase_square_one_iff_sign z.val).mp z.property

def fiveResidualEmbedding : unitary ℂ × involutivePhases →* FiveUnitaryCoefficientGroup I where
  toFun r := (quarkCommonPhase r.1, (scalarPhase r.2.val, scalarPhase r.2.val))
  map_one' := Prod.ext quarkCommonPhaseHom.map_one
    (Prod.ext scalarPhaseHom.map_one scalarPhaseHom.map_one)
  map_mul' r s := Prod.ext (quarkCommonPhaseHom.map_mul r.1 s.1)
    (Prod.ext (scalarPhaseHom.map_mul r.2.val s.2.val) (scalarPhaseHom.map_mul r.2.val s.2.val))

theorem fiveResidualEmbedding_injective [Nonempty I] :
    Function.Injective (fiveResidualEmbedding (I := I)) := by
  intro r s same
  apply Prod.ext
  · apply scalarPhase_injective (I := I)
    exact congrArg (fun g : FiveUnitaryCoefficientGroup I => g.1.1) same
  · apply Subtype.ext
    apply scalarPhase_injective (I := I)
    exact congrArg (fun g : FiveUnitaryCoefficientGroup I => g.2.1) same

theorem every_residual_element_fixes_packet (Y : ChargedNeutralPacket I)
    (r : unitary ℂ × involutivePhases) : fiveResidualEmbedding (I := I) r • Y = Y := by
  apply (five_unitary_coefficient_fixed_iff (fiveResidualEmbedding (I := I) r) Y).mpr
  constructor
  · exact quark_common_phase_fixes r.1 Y.quark
  · apply Subtype.ext
    apply MajoranaPair.ext
    · exact scalar_phase_fixes_matrix r.2.val Y.lepton.val.charged
    · change neutralCongruence (scalarPhase r.2.val) Y.lepton.val.neutral = _
      by_cases zero : Y.lepton.val.neutral = 0
      · simp [zero, neutralCongruence]
      · exact (scalar_congruence_iff_phase_square _ zero r.2.val).mpr r.2.property

def residualIntoStabilizer (Y : ChargedNeutralPacket I) :
    unitary ℂ × involutivePhases →* MulAction.stabilizer (FiveUnitaryCoefficientGroup I) Y where
  toFun r := ⟨fiveResidualEmbedding r, every_residual_element_fixes_packet Y r⟩
  map_one' := Subtype.ext fiveResidualEmbedding.map_one
  map_mul' r s := Subtype.ext (fiveResidualEmbedding.map_mul r s)

def actual_simple_linked_residual_group [Nonempty I]
    (Y : ChargedNeutralPacket I) (du de : I → ℂ)
    (simpleUp : Function.Injective du) (simpleCharged : Function.Injective de)
    (upAnchor : Y.quark.up * star Y.quark.up = diagonal du)
    (chargedAnchor : Y.lepton.val.charged * star Y.lepton.val.charged = diagonal de)
    (downLinked : ∀ i j, i ≠ j → (Y.quark.down * star Y.quark.down) i j ≠ 0)
    (neutralLinked : ∀ i j, i ≠ j → (star Y.lepton.val.neutral * Y.lepton.val.neutral) i j ≠ 0)
    (upFullRank : IsUnit Y.quark.up) (downFullRank : IsUnit Y.quark.down)
    (chargedFullRank : IsUnit Y.lepton.val.charged) (neutralNonzero : Y.lepton.val.neutral ≠ 0) :
    unitary ℂ × involutivePhases ≃* MulAction.stabilizer (FiveUnitaryCoefficientGroup I) Y :=
  MulEquiv.ofBijective (residualIntoStabilizer Y) ⟨by
    intro r s h
    exact fiveResidualEmbedding_injective (congrArg Subtype.val h), by
    intro g
    obtain ⟨q, l, same, hs⟩ :=
      (five_unitary_simple_linked_stabilizer Y du de simpleUp simpleCharged upAnchor
        chargedAnchor downLinked neutralLinked upFullRank downFullRank chargedFullRank
        neutralNonzero g.val).mp g.property
    exact ⟨(q, ⟨l, hs⟩), Subtype.ext same.symm⟩⟩

end AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
