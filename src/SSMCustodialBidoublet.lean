import SSMHiggsBackgroundStabilizer

/-! The literal bidoublet of the SAME old complex Higgs doublet.
The right action will be real linear, not a new complex-linear Higgs field.
This file does not assert a physical custodial or vacuum/source license. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialScalar
open Matrix

abbrev Higgs := LocalLaw.Higgs.Doublet
abbrev TwoMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

def tilde (H : Higgs) : Higgs := (star H.2, -star H.1)

def phi (H : Higgs) : TwoMatrix :=
  !![star H.2, H.1; -star H.1, H.2]

def fromMatrix (M : TwoMatrix) : Higgs := (M 0 1, M 1 1)

@[simp] theorem from_phi (H : Higgs) : fromMatrix (phi H) = H := rfl

theorem phi_injective : Function.Injective phi :=
  Function.LeftInverse.injective from_phi

theorem literal_first_column (H : Higgs) :
    (phi H 0 0, phi H 1 0) = tilde H := rfl

theorem literal_second_column (H : Higgs) :
    (phi H 0 1, phi H 1 1) = H := rfl

theorem phi_add (H K : Higgs) : phi (H+K) = phi H+phi K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phi]
  ring

theorem phi_real_smul (c : ℝ) (H : Higgs) : phi (c • H) = c • phi H := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phi]

def phiRealLinear : Higgs →ₗ[ℝ] TwoMatrix where
  toFun := phi
  map_add' := phi_add
  map_smul' := phi_real_smul

def multiplyHiggs (H K : Higgs) : Higgs :=
  (star H.2*K.1 + H.1*K.2, -star H.1*K.1 + H.2*K.2)

theorem phi_mul (H K : Higgs) : phi (multiplyHiggs H K) = phi H*phi K := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phi, multiplyHiggs, Matrix.mul_apply, Fin.sum_univ_two]
  ring

def conjugateHiggs (H : Higgs) : Higgs := (-H.1, star H.2)

theorem phi_star (H : Higgs) : phi (conjugateHiggs H) = star (phi H) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phi, conjugateHiggs]

theorem phi_gram (H : Higgs) :
    star (phi H)*phi H = (LocalLaw.Higgs.normSquared H : ℂ) • (1 : TwoMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phi, LocalLaw.Higgs.normSquared, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.normSq_eq_conj_mul_self, Complex.ofReal_add, smul_eq_mul] <;> ring

theorem phi_background (v : ℝ) :
    phi (LocalLaw.Higgs.background v) = ((v/Real.sqrt 2 : ℝ) : ℂ) • (1 : TwoMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phi, LocalLaw.Higgs.background, smul_eq_mul]

end AASCKleinGordon.StructuralSM.CustodialScalar
