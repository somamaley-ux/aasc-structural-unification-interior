import SSMRetainedChiralBlockCommutant
import SSMGradedGaugeComponents

/-! Explicit canonical kinetic Hermitian form on the received gauge factors.
This fixes the unitary meaning for the massless commutant target. It does
not supply an interacting fermion kinetic operator, quantum current or
original source-admission certificate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open LocalLaw ActualGauge InvariantTrilinears GradedGauge

def ChiralGaugeIndex : ChiralSpecies → Type
  | .quarkDoublet => Fin 3 × Fin 2
  | .upConjugate | .downConjugate => Fin 3
  | .leptonDoublet => Fin 2
  | .chargedConjugate => Unit

instance (f : ChiralSpecies) : Fintype (ChiralGaugeIndex f) := by
  cases f <;> dsimp [ChiralGaugeIndex] <;> infer_instance

instance (f : ChiralSpecies) : DecidableEq (ChiralGaugeIndex f) := by
  cases f <;> dsimp [ChiralGaugeIndex] <;> infer_instance

def chiralGaugeCoordinates (f : ChiralSpecies) :
    ChiralGaugeCarrier f ≃ₗ[ℂ] (ChiralGaugeIndex f → ℂ) := by
  cases f
  · exact quarkCoordinates
  · exact dualCoordinates (Fin 3)
  · exact dualCoordinates (Fin 3)
  · exact LinearEquiv.refl ℂ Doublet
  · exact {
      toFun := fun z _ => z
      invFun := fun x => x ()
      left_inv := fun _ => rfl
      right_inv := by intro x;funext u;cases u;rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def chiralGaugeAnchor : (f : ChiralSpecies) → ChiralGaugeIndex f
  | .quarkDoublet => (0,0)
  | .upConjugate | .downConjugate => (0 : Fin 3)
  | .leptonDoublet => (0 : Fin 2)
  | .chargedConjugate => ()

def chiralUnitProbe (f : ChiralSpecies) : ChiralGaugeCarrier f :=
  (chiralGaugeCoordinates f).symm (Pi.single (chiralGaugeAnchor f) 1)

def chiralHermitian (f : ChiralSpecies) (x y : ChiralGaugeCarrier f) : ℂ :=
  ∑ k,star (chiralGaugeCoordinates f x k) * chiralGaugeCoordinates f y k

theorem actual_chiral_probe_norm_one (f : ChiralSpecies) :
    chiralHermitian f (chiralUnitProbe f) (chiralUnitProbe f) = 1 := by
  simp [chiralHermitian,chiralUnitProbe,Pi.single_apply,apply_ite]

theorem actual_chiral_hermitian_smul (f : ChiralSpecies) (c d : ℂ)
    (x y : ChiralGaugeCarrier f) :
    chiralHermitian f (c • x) (d • y) = star c * d * chiralHermitian f x y := by
  simp only [chiralHermitian,map_smul,Pi.smul_apply,smul_eq_mul,star_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

@[simp] theorem actual_chiral_hermitian_zero_left (f : ChiralSpecies)
    (y : ChiralGaugeCarrier f) : chiralHermitian f 0 y = 0 := by
  simp [chiralHermitian]

@[simp] theorem actual_chiral_hermitian_zero_right (f : ChiralSpecies)
    (x : ChiralGaugeCarrier f) : chiralHermitian f x 0 = 0 := by
  simp [chiralHermitian]

def chiralKineticForm {I : Type} [Fintype I] (x y : ChiralFamilyCarrier I) : ℂ :=
  ∑ f : ChiralSpecies,∑ i : I,chiralHermitian f (x f i) (y f i)

theorem actual_kinetic_form_single {I : Type} [Fintype I] [DecidableEq I]
    (f : ChiralSpecies) (i j : I) (x y : ChiralGaugeCarrier f) :
    chiralKineticForm (chiralFamilyInsert f i x) (chiralFamilyInsert f j y) =
      if i = j then chiralHermitian f x y else 0 := by
  classical
  unfold chiralKineticForm
  rw [Finset.sum_eq_single f]
  · by_cases same : i = j
    · subst j
      simp [chiralFamilyInsert,LinearMap.coe_single,Pi.single_apply,apply_ite]
    · simp [chiralFamilyInsert,LinearMap.coe_single,Pi.single_apply,apply_ite,same,Ne.symm same]
  · intro g _ different
    simp [chiralFamilyInsert,LinearMap.coe_single,Ne.symm different]
  · intro missing
    exact False.elim (missing (Finset.mem_univ f))

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
