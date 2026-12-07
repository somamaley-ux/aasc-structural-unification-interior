import SSMHiggsGlobalStabilizer
import SSMHiggsRadialPolynomial

/-! Exact comparison of the actual potential-minimizing background with the
global group stabilizer. The positive branch parameters are inputs; their
original neutral order/deformation admission is not inferred from the minimum.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualGauge
open InvariantTrilinears

def higgsCoordinates : LocalLaw.Higgs.Doublet ≃ₗ[ℂ] Doublet where
  toFun H := ![H.1,H.2]
  invFun H := (H 0,H 1)
  left_inv H := rfl
  right_inv H := by ext i; fin_cases i <;> rfl
  map_add' H K := by ext i; fin_cases i <;> rfl
  map_smul' c H := by ext i; fin_cases i <;> rfl

def realizedHiggsBackground (v : ℝ) : Doublet :=
  higgsCoordinates (LocalLaw.Higgs.background v)

theorem realized_background_is_scaled_lower (v : ℝ) :
    realizedHiggsBackground v=((v/Real.sqrt 2:ℝ):ℂ) • lower := by
  ext i
  fin_cases i <;> simp [realizedHiggsBackground,higgsCoordinates,LocalLaw.Higgs.background,lower]

theorem realized_background_stabilizer (v : ℝ) (hv : 0<v) (g : SMGroup) :
    smHiggs g (realizedHiggsBackground v)=realizedHiggsBackground v ↔
      g.2.1.val=Matrix.diagonal ![((g.2.2:unitary ℂ):ℂ)^3,
        (((g.2.2:unitary ℂ):ℂ)^3)⁻¹] := by
  have hc : ((v/Real.sqrt 2:ℝ):ℂ)≠0 := by
    exact_mod_cast div_ne_zero (ne_of_gt hv) LocalLaw.Higgs.sqrt_two_nonzero
  rw [realized_background_is_scaled_lower,map_smul]
  rw [← global_higgs_stabilizer]
  constructor
  · intro h
    have hh := congrArg (fun H : Doublet => (((v/Real.sqrt 2:ℝ):ℂ)⁻¹) • H) h
    simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using hh
  · intro h
    exact congrArg (fun H : Doublet => ((v/Real.sqrt 2:ℝ):ℂ) • H) h

theorem actual_positive_branch_background_receipt (law : LocalLaw.LocalLawParameters) :
    LocalLaw.Higgs.potential law.higgsLambda law.higgsV
      (higgsCoordinates.symm (realizedHiggsBackground law.higgsV))=0 ∧
    realizedHiggsBackground law.higgsV≠0 ∧
    ∀ g : SMGroup, smHiggs g (realizedHiggsBackground law.higgsV)=
      realizedHiggsBackground law.higgsV ↔
      g.2.1.val=Matrix.diagonal ![((g.2.2:unitary ℂ):ℂ)^3,
        (((g.2.2:unitary ℂ):ℂ)^3)⁻¹] := by
  refine ⟨?_,?_,fun g => realized_background_stabilizer _ law.higgsV_pos g⟩
  · simpa only [realizedHiggsBackground,LinearEquiv.symm_apply_apply] using
      LocalLaw.Higgs.background_minimum law.higgsLambda law.higgsV
  · intro h
    apply LocalLaw.Higgs.background_nonzero _ law.higgsV_pos
    apply higgsCoordinates.injective
    simpa only [realizedHiggsBackground,map_zero] using h

end AASCKleinGordon.StructuralSM.ActualGauge
