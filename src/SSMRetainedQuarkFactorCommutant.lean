import SSMRetainedGaugeMultiplicityCommutant

/-! The quark gauge-factor commutant is derived from the two actual
special-unitary factors. The two-factor block form is a conclusion.
This is a coordinate algebra lemma; its interpretation in the actual
received chiral representation and original source admission are separate.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open Matrix
open scoped Kronecker

theorem actual_quark_factor_commutant_scalar
    (M : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ)
    (color : ∀ U : Matrix.specialUnitaryGroup (Fin 3) ℂ,
      (U.val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * M =
        M * (U.val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    (weak : ∀ V : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ V.val) * M =
        M * ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ V.val)) :
    ∃ c : ℂ, M = c • (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) := by
  obtain ⟨F,formed⟩ := actual_color_amplified_commutant M color
  have weakF (V : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      V.val * F = F * V.val := by
    have equation := weak V
    rw [formed,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul] at equation
    simp only [Matrix.one_mul] at equation
    exact multiplicity_matrix_unique (0 : Fin 3) _ _ equation
  obtain ⟨c,scalar⟩ := actual_weak_factor_commutant_scalar F weakF
  refine ⟨c,?_⟩
  rw [formed,scalar]
  ext ⟨i,p⟩ ⟨j,q⟩
  by_cases h : i = j <;> by_cases k : p = q <;> simp [h,k]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem actual_quark_amplified_commutant
    (M : Matrix ((Fin 3 × Fin 2) × I) ((Fin 3 × Fin 2) × I) ℂ)
    (color : ∀ U : Matrix.specialUnitaryGroup (Fin 3) ℂ,
      gaugeAmplification (I:=I) (U.val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * M =
        M * gaugeAmplification (I:=I) (U.val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    (weak : ∀ V : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      gaugeAmplification (I:=I) ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ V.val) * M =
        M * gaugeAmplification (I:=I) ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ V.val)) :
    ∃ F : Matrix I I ℂ,
      M = (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) ⊗ₖ F := by
  apply scalar_blocks_construct_multiplicity_matrix ((0,0) : Fin 3 × Fin 2) M
  intro p q
  apply actual_quark_factor_commutant_scalar
  · intro U
    exact actual_amplified_commutation_restricts_to_blocks _ M (color U) p q
  · intro V
    exact actual_amplified_commutation_restricts_to_blocks _ M (weak V) p q

theorem actual_quark_unitary_commutant_iff
    (M : Matrix.unitaryGroup ((Fin 3 × Fin 2) × I) ℂ) :
    ((∀ U : Matrix.specialUnitaryGroup (Fin 3) ℂ,
        gaugeAmplification (I:=I) (U.val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * M.val =
          M.val * gaugeAmplification (I:=I) (U.val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
      (∀ V : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        gaugeAmplification (I:=I) ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ V.val) * M.val =
          M.val * gaugeAmplification (I:=I) ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ V.val))) ↔
    ∃ F : Matrix.unitaryGroup I ℂ,
      M.val = (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) ⊗ₖ F.val := by
  constructor
  · rintro ⟨color,weak⟩
    obtain ⟨F,formed⟩ := actual_quark_amplified_commutant M.val color weak
    refine ⟨⟨F,actual_unitary_multiplicity_recovered ((0,0) : Fin 3 × Fin 2) F ?_⟩,formed⟩
    rw [← formed]
    exact M.prop
  · rintro ⟨F,formed⟩
    rw [formed]
    exact ⟨fun U => actual_multiplicity_matrix_commutes _ F.val,
      fun V => actual_multiplicity_matrix_commutes _ F.val⟩

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
