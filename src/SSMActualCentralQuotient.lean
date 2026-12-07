import SSMSpecialUnitaryRestriction
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! Concrete central elements in the actual special-unitary gauge group.
Their action on every fixed local carrier is proved to be the identity.
This does not identify the whole common kernel or establish original source
admission. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualGauge

def scalarUnitary (n : ℕ) (z : unitary ℂ) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal (fun _ => (z:ℂ)), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    change Matrix.diagonal (fun _ : Fin n => (z:ℂ)*star (z:ℂ))=1
    have hs : (z:ℂ)*star (z:ℂ)=1 := by
      simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self z
    rw [hs,Matrix.diagonal_one]⟩

def scalarSpecial (n : ℕ) (z : unitary ℂ) (hz : (z:ℂ)^n=1) :
    Matrix.specialUnitaryGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal (fun _ => (z:ℂ)), (scalarUnitary n z).prop,
    by simpa [Matrix.det_diagonal] using hz⟩

theorem scalarSpecial_action (n : ℕ) (z : unitary ℂ) (hz : (z:ℂ)^n=1) :
    specialLinearAction n (scalarSpecial n z hz)=scale (Unitary.toUnits z) := by
  apply LinearEquiv.ext
  intro x
  ext i
  change (Matrix.diagonal (fun _ : Fin n => (z:ℂ))).mulVec x i=(z:ℂ)*x i
  simp

theorem central_color_determinant (z : unitary ℂ) (hz : z^6=1) :
    ((z^2:unitary ℂ):ℂ)^3=1 := by
  have h : (z:ℂ)^6=1 := by
    simpa only [SubmonoidClass.coe_pow] using
      congrArg (fun u : unitary ℂ => (u:ℂ)) hz
  simpa [SubmonoidClass.coe_pow,← pow_mul] using h

theorem central_weak_determinant (z : unitary ℂ) (hz : z^6=1) :
    ((z^3:unitary ℂ):ℂ)^2=1 := by
  have h : (z:ℂ)^6=1 := by
    simpa only [SubmonoidClass.coe_pow] using
      congrArg (fun u : unitary ℂ => (u:ℂ)) hz
  simpa [SubmonoidClass.coe_pow,← pow_mul] using h

def centralSM (z : unitary ℂ) (hz : z^6=1) : SMGroup :=
  (scalarSpecial 3 (z^2) (central_color_determinant z hz),
    scalarSpecial 2 (z^3) (central_weak_determinant z hz),z)

theorem centralSM_ambient (z : unitary ℂ) (hz : z^6=1) :
    ambientInclusion (centralSM z hz)=central (Unitary.toUnits z) := by
  apply Prod.ext
  · change specialLinearAction 3 (scalarSpecial 3 (z^2) (central_color_determinant z hz))=
      scale ((Unitary.toUnits z)^2)
    rw [scalarSpecial_action,map_pow]
  · apply Prod.ext
    · change specialLinearAction 2 (scalarSpecial 2 (z^3) (central_weak_determinant z hz))=
        scale ((Unitary.toUnits z)^3)
      rw [scalarSpecial_action,map_pow]
    · rfl

theorem centralSM_acts_trivially (z : unitary ℂ) (hz : z^6=1) :
    smQuark (centralSM z hz)=1 ∧ smUp (centralSM z hz)=1 ∧
    smDown (centralSM z hz)=1 ∧ smLepton (centralSM z hz)=1 ∧
    smCharged (centralSM z hz)=1 ∧ smHiggs (centralSM z hz)=1 := by
  have hu : (Unitary.toUnits z)^6=1 := by
    rw [← map_pow,hz,map_one]
  simp only [smQuark,smUp,smDown,smLepton,smCharged,smHiggs,
    MonoidHom.comp_apply,centralSM_ambient]
  exact ⟨central_quark_trivial _ hu,central_up_trivial _ hu,
    central_down_trivial _,central_lepton_trivial _,central_charged_trivial _ hu,
    central_higgs_trivial _ hu⟩

end AASCKleinGordon.StructuralSM.ActualGauge
