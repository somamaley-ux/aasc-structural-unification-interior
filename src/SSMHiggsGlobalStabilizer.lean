import SSMSpecialUnitaryRestriction

/-! Global Higgs stabilizer on the received fixed doublet. This is a
group-action result, separate from its source admission and neutral ancestor
order/deformation duties. No physical vacuum state is inferred. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualGauge
open Matrix InvariantTrilinears

theorem special_unitary_second_column
    (A : Matrix.specialUnitaryGroup (Fin 2) ℂ) (c : ℂ) (hc : c≠0)
    (h01 : A.val 0 1=0) (h11 : A.val 1 1=c) :
    A.val=Matrix.diagonal ![c⁻¹,c] := by
  have hd : A.val.det=1 := A.prop.2
  rw [Matrix.det_fin_two,h01,h11] at hd
  have h00 : A.val 0 0=c⁻¹ := by
    apply (mul_right_cancel₀ hc)
    simpa [hc] using hd
  have hu := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1)
    ((Matrix.mem_unitaryGroup_iff.mp A.prop.1))
  have h10 : A.val 1 0=0 := by
    have hz : A.val 0 0*star (A.val 1 0)=0 := by
      simpa [Matrix.mul_apply,Fin.sum_univ_succ,h01,
        Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply] using hu
    have hn : A.val 0 0≠0 := by rw [h00]; exact inv_ne_zero hc
    have hs := (mul_eq_zero.mp hz).resolve_left hn
    exact star_eq_zero.mp hs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00,h01,h10,h11]

theorem global_higgs_stabilizer (g : SMGroup) :
    smHiggs g lower=lower ↔
      g.2.1.val=Matrix.diagonal ![((g.2.2:unitary ℂ):ℂ)^3,
        (((g.2.2:unitary ℂ):ℂ)^3)⁻¹] := by
  let z : ℂ := g.2.2
  have hz : z≠0 := (Unitary.toUnits g.2.2).ne_zero
  have hz3 : z^3≠0 := pow_ne_zero _ hz
  have ha : smHiggs g lower=(z^3) • g.2.1.val.mulVec lower := rfl
  constructor
  · intro h
    rw [ha] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h01 : g.2.1.val 0 1=0 := by
      have hh : z^3*g.2.1.val 0 1=0 := by
        simpa [lower,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using h0
      exact (mul_eq_zero.mp hh).resolve_left hz3
    have h11 : g.2.1.val 1 1=(z^3)⁻¹ := by
      have hh : z^3*g.2.1.val 1 1=1 := by
        simpa [lower,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using h1
      exact (eq_inv_of_mul_eq_one_right hh)
    simpa [z] using special_unitary_second_column g.2.1 ((z^3)⁻¹)
      (inv_ne_zero hz3) h01 h11
  · intro h
    rw [ha,h]
    ext i
    fin_cases i <;> simp [lower,hz3,z,Matrix.mulVec_diagonal]

end AASCKleinGordon.StructuralSM.ActualGauge
