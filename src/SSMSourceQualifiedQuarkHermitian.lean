import SSMSourceQualifiedPhysicalComponentHermitian

/-! The actual quark tensor-coordinate action is a unitary tensor product
times its declared unit phase, derived on a basis then on all coordinates. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge

open Matrix ActualGauge InvariantTrilinears
open scoped BigOperators TensorProduct Kronecker

theorem quark_coordinates_inverse_single (i : Fin 3) (a : Fin 2) :
    quarkCoordinates.symm (Pi.single (i,a) (1 : ℂ)) =
      (Pi.single i (1 : ℂ) : Color) ⊗ₜ[ℂ] (Pi.single a (1 : ℂ) : Doublet) := by
  apply quarkCoordinates.injective
  ext p
  rw [LinearEquiv.apply_symm_apply, quark_coordinates_pure]
  rcases p with ⟨c,b⟩
  by_cases hc : c = i <;> by_cases hb : b = a <;>
    simp [Pi.single_apply, hc, hb, Prod.ext_iff]

theorem actual_quark_single_component (g : SMGroup) (j p : Fin 3 × Fin 2) :
    componentQuark g (Pi.single j 1) p =
      (g.2.2 : ℂ) * g.1.val p.1 j.1 * g.2.1.val p.2 j.2 := by
  rcases p with ⟨c,a⟩
  change quarkCoordinates (smQuark g (quarkCoordinates.symm (Pi.single j 1))) (c,a) = _
  rw [quark_coordinates_inverse_single]
  change quarkCoordinates (quarkRepresentation (ambientInclusion g)
    (Pi.single j.1 1 ⊗ₜ[ℂ] Pi.single j.2 1)) (c,a) = _
  rw [quark_pure_tensor, map_smul]
  simp [ambientInclusion, quark_coordinates_pure, actual_color_matrix_action,
    actual_weak_matrix_action, smul_eq_mul, mul_assoc]

theorem actual_quark_kronecker_coordinates (g : SMGroup) (x : Fin 3 × Fin 2 → ℂ) :
    componentQuark g x = (g.2.2 : ℂ) • ((g.1.val ⊗ₖ g.2.1.val) *ᵥ x) := by
  have hx : x = ∑ j, x j • (Pi.single j (1 : ℂ) : Fin 3 × Fin 2 → ℂ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp only [map_smul]
  ext p
  change (∑ j, x j * componentQuark g (Pi.single j 1) p) =
    (g.2.2 : ℂ) * ∑ j, (g.1.val ⊗ₖ g.2.1.val) p j * x j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [actual_quark_single_component]
  simp only [Matrix.kroneckerMap_apply]
  ring

theorem actual_quark_preserves_standardHermitian (g : SMGroup)
    (x y : Fin 3 × Fin 2 → ℂ) :
    standardHermitian (componentQuark g x) (componentQuark g y) = standardHermitian x y := by
  rw [actual_quark_kronecker_coordinates, actual_quark_kronecker_coordinates]
  rw [standardHermitian_phase g.2.2]
  exact actual_unitary_preserves_standardHermitian
    ⟨g.1.val ⊗ₖ g.2.1.val, Matrix.kronecker_mem_unitary g.1.prop.1 g.2.1.prop.1⟩ x y

end AASCKleinGordon.StructuralSM.GradedGauge
