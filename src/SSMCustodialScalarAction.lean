import SSMCustodialBidoublet

/-! Constructed real custodial action on the same old Higgs doublet.
SU(2) defining equations supply the bidoublet range; range preservation is
proved here, not an action-compatibility certificate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialScalar
open Matrix

theorem su2_entries (A : SU2) :
    A.val 1 1 = star (A.val 0 0) ∧ A.val 1 0 = -star (A.val 0 1) := by
  have hU := Matrix.mem_unitaryGroup_iff.mp A.prop.1
  have h00 := congrArg (fun M : TwoMatrix => M 0 0) hU
  have h10 := congrArg (fun M : TwoMatrix => M 1 0) hU
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply] at h00 h10
  change A.val 0 0*star (A.val 0 0)+A.val 0 1*star (A.val 0 1)=1 at h00
  change A.val 1 0*star (A.val 0 0)+A.val 1 1*star (A.val 0 1)=0 at h10
  have hd : A.val.det = 1 := A.prop.2
  rw [Matrix.det_fin_two] at hd
  constructor
  · calc
      A.val 1 1 = A.val 1 1 * (A.val 0 0*star (A.val 0 0) +
          A.val 0 1*star (A.val 0 1)) := by rw [h00, mul_one]
      _ = star (A.val 0 0) * (A.val 0 0*A.val 1 1 - A.val 0 1*A.val 1 0) +
          A.val 0 1 * (A.val 1 0*star (A.val 0 0) + A.val 1 1*star (A.val 0 1)) := by ring
      _ = star (A.val 0 0) := by rw [hd, h10]; ring
  · calc
      A.val 1 0 = A.val 1 0 * (A.val 0 0*star (A.val 0 0) +
          A.val 0 1*star (A.val 0 1)) := by rw [h00, mul_one]
      _ = A.val 0 0 * (A.val 1 0*star (A.val 0 0) + A.val 1 1*star (A.val 0 1)) -
          star (A.val 0 1) * (A.val 0 0*A.val 1 1 - A.val 0 1*A.val 1 0) := by ring
      _ = -star (A.val 0 1) := by rw [hd, h10]; ring

theorem su2_is_bidoublet (A : SU2) : phi (fromMatrix A.val) = A.val := by
  obtain ⟨h11,h10⟩ := su2_entries A
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phi, fromMatrix, h11, h10]

def action (L R : SU2) (H : Higgs) : Higgs :=
  fromMatrix (L.val*phi H*star R.val)

theorem action_matrix (L R : SU2) (H : Higgs) :
    phi (action L R H) = L.val*phi H*star R.val := by
  have hR : star R.val = (R⁻¹).val := rfl
  rw [action, hR, ← su2_is_bidoublet L, ← su2_is_bidoublet (R⁻¹),
    ← phi_mul, ← phi_mul, from_phi]

theorem action_one (H : Higgs) : action 1 1 H = H := by
  apply phi_injective
  rw [action_matrix]
  simp

theorem action_comp (L R L' R' : SU2) (H : Higgs) :
    action L R (action L' R' H) = action (L*L') (R*R') H := by
  apply phi_injective
  rw [action_matrix, action_matrix, action_matrix]
  change L.val * (L'.val*phi H*star R'.val) * star R.val =
    (L.val*L'.val)*phi H*star (R.val*R'.val)
  simp only [Matrix.star_mul, Matrix.mul_assoc]

theorem action_add (L R : SU2) (H K : Higgs) :
    action L R (H+K) = action L R H+action L R K := by
  apply phi_injective
  rw [phi_add, action_matrix, action_matrix, action_matrix, phi_add]
  simp only [Matrix.mul_add, Matrix.add_mul]

theorem action_real_smul (L R : SU2) (c : ℝ) (H : Higgs) :
    action L R (c • H) = c • action L R H := by
  apply phi_injective
  rw [phi_real_smul, action_matrix, action_matrix, phi_real_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

def actionRealLinear (L R : SU2) : Higgs →ₗ[ℝ] Higgs where
  toFun := action L R
  map_add' := action_add L R
  map_smul' := action_real_smul L R

def actionRealEquiv (L R : SU2) : Higgs ≃ₗ[ℝ] Higgs where
  toLinearMap := actionRealLinear L R
  invFun := action L⁻¹ R⁻¹
  left_inv H := by
    change action L⁻¹ R⁻¹ (action L R H) = H
    rw [action_comp]
    simpa using action_one H
  right_inv H := by
    change action L R (action L⁻¹ R⁻¹ H) = H
    rw [action_comp]
    simpa using action_one H

end AASCKleinGordon.StructuralSM.CustodialScalar
