import SSMRetainedActualGaugeInverseCurve
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Actual tensor factor cancellation for the quark connection image.
Both factor unitarities are used directly; no connection-image square is
assumed. Raw connections and raw derivatives may be arbitrary matrices. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
open Matrix
open scoped Kronecker

theorem tensor_connection_conjugation
    {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (C : unitary (Matrix n n ℂ)) (W : unitary (Matrix m m ℂ))
    (B : Matrix n n ℂ) (A : Matrix m m ℂ) :
    ((C:Matrix n n ℂ) ⊗ₖ (W:Matrix m m ℂ)) *
      (B ⊗ₖ (1:Matrix m m ℂ) + (1:Matrix n n ℂ) ⊗ₖ A) *
      ((C:Matrix n n ℂ) ⊗ₖ (W:Matrix m m ℂ))ᴴ =
      ((C:Matrix n n ℂ)*B*(C:Matrix n n ℂ)ᴴ) ⊗ₖ (1:Matrix m m ℂ) +
        (1:Matrix n n ℂ) ⊗ₖ ((W:Matrix m m ℂ)*A*(W:Matrix m m ℂ)ᴴ) := by
  have c : (C:Matrix n n ℂ)*(C:Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self C
  have w : (W:Matrix m m ℂ)*(W:Matrix m m ℂ)ᴴ = 1 := Unitary.coe_mul_star_self W
  rw [Matrix.conjTranspose_kronecker,mul_add,add_mul]
  simp only [← Matrix.mul_kronecker_mul,mul_one,c,w]

theorem tensor_connection_derivative_cancellation
    {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (C : unitary (Matrix n n ℂ)) (W : unitary (Matrix m m ℂ))
    (dC : Matrix n n ℂ) (dW : Matrix m m ℂ) :
    (dC ⊗ₖ (W:Matrix m m ℂ) + (C:Matrix n n ℂ) ⊗ₖ dW) *
      ((C:Matrix n n ℂ) ⊗ₖ (W:Matrix m m ℂ))ᴴ =
      (dC*(C:Matrix n n ℂ)ᴴ) ⊗ₖ (1:Matrix m m ℂ) +
        (1:Matrix n n ℂ) ⊗ₖ (dW*(W:Matrix m m ℂ)ᴴ) := by
  have c : (C:Matrix n n ℂ)*(C:Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self C
  have w : (W:Matrix m m ℂ)*(W:Matrix m m ℂ)ᴴ = 1 := Unitary.coe_mul_star_self W
  rw [Matrix.conjTranspose_kronecker,add_mul]
  simp only [← Matrix.mul_kronecker_mul,c,w]

theorem tensor_affine_connection_image
    {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (C : unitary (Matrix n n ℂ)) (W : unitary (Matrix m m ℂ))
    (B dC : Matrix n n ℂ) (A dW : Matrix m m ℂ) :
    (((C:Matrix n n ℂ)*B*(C:Matrix n n ℂ)ᴴ - dC*(C:Matrix n n ℂ)ᴴ) ⊗ₖ
        (1:Matrix m m ℂ)) +
      ((1:Matrix n n ℂ) ⊗ₖ
        ((W:Matrix m m ℂ)*A*(W:Matrix m m ℂ)ᴴ - dW*(W:Matrix m m ℂ)ᴴ)) =
    ((C:Matrix n n ℂ) ⊗ₖ (W:Matrix m m ℂ)) *
      (B ⊗ₖ (1:Matrix m m ℂ) + (1:Matrix n n ℂ) ⊗ₖ A) *
      ((C:Matrix n n ℂ) ⊗ₖ (W:Matrix m m ℂ))ᴴ -
    (dC ⊗ₖ (W:Matrix m m ℂ) + (C:Matrix n n ℂ) ⊗ₖ dW) *
      ((C:Matrix n n ℂ) ⊗ₖ (W:Matrix m m ℂ))ᴴ := by
  rw [tensor_connection_conjugation,tensor_connection_derivative_cancellation]
  ext i j
  simp only [Matrix.kroneckerMap_apply,Matrix.add_apply,Matrix.sub_apply]
  ring

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
