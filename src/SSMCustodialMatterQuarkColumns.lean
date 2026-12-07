import SSMCustodialMatterEvenProfile

/-! The actual two columns in the retained all-left charged coefficient.
The right-conjugate quark action is derived from SU2, not identified with
the old SMGroup action whose two hypercharges differ. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open Matrix CustodialScalar

def quarkColumns (x : HiggsProfile) : TwoMatrix :=
  !![x (.inl 1),x (.inr 0); -x (.inl 0),x (.inr 1)]

def conjugateRightMatrix (R : SU2) : TwoMatrix := fun i j => star (R.val i j)

theorem actual_quark_columns_conjugate_phi (H : Higgs) :
    quarkColumns (realProfile H)=fun i j => star (phi H i j) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarkColumns,realProfile,phi]

theorem actual_quark_columns_right (R : SU2) (x : HiggsProfile) :
    quarkColumns (profileRight R x)=quarkColumns x*R.val.transpose := by
  obtain ⟨h11,h10⟩ := su2_entries R
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quarkColumns,profileRight,formalPhi,formalUnphi,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply,h11,h10] <;> ring

theorem actual_transpose_conjugate_inverse (R : SU2) :
    R.val.transpose*conjugateRightMatrix R=1 := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp R.prop.1
  ext i j
  have h := congrArg (fun M : TwoMatrix => star (M i j)) hU
  fin_cases i <;> fin_cases j <;>
    simpa [Matrix.mul_apply,Fin.sum_univ_two,conjugateRightMatrix,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply] using h

theorem actual_conjugate_transpose_inverse (R : SU2) :
    conjugateRightMatrix R*R.val.transpose=1 := by
  have hU := Matrix.mem_unitaryGroup_iff.mp R.prop.1
  ext i j
  have h := congrArg (fun M : TwoMatrix => star (M i j)) hU
  fin_cases i <;> fin_cases j <;>
    simpa [Matrix.mul_apply,Fin.sum_univ_two,conjugateRightMatrix,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply] using h

theorem actual_aligned_quark_column_cancellation (R : SU2) (x : HiggsProfile)
    (q : Fin 2 → ℂ) :
    (quarkColumns (profileRight R x)).mulVec ((conjugateRightMatrix R).mulVec q)=
      (quarkColumns x).mulVec q := by
  rw [actual_quark_columns_right,Matrix.mulVec_mulVec,Matrix.mul_assoc,
    actual_transpose_conjugate_inverse,Matrix.mul_one]

def actualQuarkPairCoefficient (x : HiggsProfile) (u d : ℂ) (a : Fin 2) : ℂ :=
  (∑ b : Fin 2,ChargedSM.epsilon a b*x (.inl b))*u+x (.inr a)*d

theorem actual_existing_quark_coefficient_columns (x : HiggsProfile) (u d : ℂ) :
    actualQuarkPairCoefficient x u d=(quarkColumns x).mulVec ![u,d] := by
  funext a
  fin_cases a <;>
    simp [actualQuarkPairCoefficient,quarkColumns,ChargedSM.epsilon,
      Matrix.mulVec,Fin.sum_univ_two,dotProduct]

end AASCKleinGordon.StructuralSM.CustodialMatter
