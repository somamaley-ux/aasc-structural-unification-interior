import SSMRetainedActualGaugeInverseCurve

/-! The dual color connection is the entrywise conjugate of the original
raw connection update. These are actual matrix algebra identities. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
open Matrix

theorem matrix_conjugate_mul {n : Type} [Fintype n]
    (A B : Matrix n n ℂ) : (A*B).map star = A.map star * B.map star := by
  change (A*B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ)
  exact Matrix.map_mul

theorem matrix_conjugate_sub {n : Type} (A B : Matrix n n ℂ) :
    (A-B).map star = A.map star - B.map star := by
  ext i j
  exact star_sub _ _

theorem matrix_conjugate_adjoint {n : Type} (A : Matrix n n ℂ) :
    Aᴴ.map star = (A.map star)ᴴ := by
  ext i j
  rfl

theorem conjugate_raw_connection_update {n : Type} [Fintype n]
    (C B dC : Matrix n n ℂ) :
    (C*B*Cᴴ-dC*Cᴴ).map star =
      C.map star * B.map star * (C.map star)ᴴ -
        dC.map star * (C.map star)ᴴ := by
  rw [matrix_conjugate_sub,matrix_conjugate_mul,matrix_conjugate_mul,
    matrix_conjugate_mul,matrix_conjugate_adjoint]

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
