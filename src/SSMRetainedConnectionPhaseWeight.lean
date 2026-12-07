import SSMRetainedActualGaugeInverseCurve
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Scalar character cancellation and the weighted fundamental connection
image. Raw connection and raw derivative entries are inputs; the transformed
representation connection identity is a proved output. This successor is
outside the frozen six-module gauge-curve packet. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
open Matrix GaugeTori

theorem character_right_unitary (z : unitary ℂ) (q : ℤ) :
    (z:ℂ)^q * star ((z:ℂ)^q) = 1 := by
  simpa only [Unitary.coe_star,Unitary.coe_zpow] using Unitary.coe_mul_star_self (z^q)

theorem character_left_unitary (z : unitary ℂ) (q : ℤ) :
    star ((z:ℂ)^q) * (z:ℂ)^q = 1 := by
  simpa only [Unitary.coe_zpow] using Unitary.coe_star_mul_self (z^q)

theorem character_velocity_cancel (z : unitary ℂ) (q : ℤ) (dz : ℂ) :
    characterVelocity q (z:ℂ) dz * star ((z:ℂ)^q) =
      (q:ℂ) * dz * star (z:ℂ) := by
  have group : z^(q-1) * (z^q)⁻¹ = z⁻¹ := by
    rw [_root_.zpow_sub,zpow_one,mul_right_comm,mul_inv_cancel,one_mul]
  have scalar := congrArg (fun w : unitary ℂ => (w:ℂ)) group
  have cancel : (z:ℂ)^(q-1) * star ((z:ℂ)^q) = star (z:ℂ) := by
    simpa only [Submonoid.coe_mul,← Unitary.star_eq_inv,Unitary.coe_star,
      Unitary.coe_zpow] using scalar
  unfold characterVelocity
  calc
    (q:ℂ)*(z:ℂ)^(q-1)*dz*star ((z:ℂ)^q) =
        (q:ℂ)*dz*((z:ℂ)^(q-1)*star ((z:ℂ)^q)) := by ring
    _ = (q:ℂ)*dz*star (z:ℂ) := by rw [cancel]

theorem character_velocity_cancel_left (z : unitary ℂ) (q : ℤ) (dz : ℂ) :
    star ((z:ℂ)^q) * characterVelocity q (z:ℂ) dz =
      (q:ℂ) * dz * star (z:ℂ) := by
  rw [mul_comm]
  exact character_velocity_cancel z q dz

theorem weighted_fundamental_connection_image
    {n : Type} [Fintype n] [DecidableEq n]
    (z : unitary ℂ) (q : ℤ) (C : unitary (Matrix n n ℂ))
    (B dC : Matrix n n ℂ) (b dz : ℂ) :
    (C:Matrix n n ℂ)*B*(C:Matrix n n ℂ)ᴴ - dC*(C:Matrix n n ℂ)ᴴ +
      ((q:ℂ)*(b-dz*star (z:ℂ))) • (1:Matrix n n ℂ) =
      (((z:ℂ)^q) • (C:Matrix n n ℂ)) *
        (B+((q:ℂ)*b) • (1:Matrix n n ℂ)) *
        (star ((z:ℂ)^q) • (C:Matrix n n ℂ)ᴴ) -
      (characterVelocity q (z:ℂ) dz • (C:Matrix n n ℂ) +
        ((z:ℂ)^q) • dC) *
        (star ((z:ℂ)^q) • (C:Matrix n n ℂ)ᴴ) := by
  have unitaryC : (C:Matrix n n ℂ)*(C:Matrix n n ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self C
  simp only [mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,mul_one,unitaryC,
    character_left_unitary,character_velocity_cancel_left,one_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  linear_combination -((q:ℂ)*b*(1:Matrix n n ℂ) i j) * character_right_unitary z q

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
