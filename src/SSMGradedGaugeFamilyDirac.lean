import SSMGradedGaugeDiracConvention
import SSMGradedGaugeFamilyAlgebra

/-! Literal physical Dirac arrow reexpression and its all-left coefficient
identity. This matrix leaf alone is not the whole-field covariance theorem. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

def entryConjugate (M : Matrix I I ℂ) : Matrix I I ℂ := (star M).transpose

omit [Fintype I] [DecidableEq I] in
theorem entry_conjugate_apply (M : Matrix I I ℂ) (i j : I) :
    entryConjugate I M i j=star (M i j) := rfl

omit [DecidableEq I] in
theorem entry_conjugate_mul (M N : Matrix I I ℂ) :
    entryConjugate I (M*N)=entryConjugate I M*entryConjugate I N := by
  unfold entryConjugate
  rw [star_mul,Matrix.transpose_mul]

omit [Fintype I] [DecidableEq I] in
theorem entry_conjugate_star (M : Matrix I I ℂ) :
    entryConjugate I (star M)=M.transpose := by
  simp only [entryConjugate,star_star]

theorem unitary_transpose_conjugate (U : unitary (Matrix I I ℂ)) :
    (U : Matrix I I ℂ).transpose*entryConjugate I (U : Matrix I I ℂ)=1 := by
  have h := congrArg Matrix.transpose (Unitary.coe_star_mul_self U)
  rw [Matrix.transpose_mul,Matrix.transpose_one] at h
  exact h

def physicalDiracFamilyRebase (F : GenerationPacket.OriginalFamilyBasis I)
    (Y : ChargedSM.YukawaParameters I) : ChargedSM.YukawaParameters I where
  up := (F.quarkLeft : Matrix I I ℂ)*Matrix.of Y.up*star (F.upRight : Matrix I I ℂ)
  down := (F.quarkLeft : Matrix I I ℂ)*Matrix.of Y.down*star (F.downRight : Matrix I I ℂ)
  chargedLepton := (F.leptonLeft : Matrix I I ℂ)*Matrix.of Y.chargedLepton*star (F.chargedRight : Matrix I I ℂ)

def chiralFamilyTransform (F : GenerationPacket.OriginalFamilyBasis I)
    (Y : ChargedSM.YukawaParameters I) : ChargedSM.YukawaParameters I where
  up := (F.quarkLeft : Matrix I I ℂ).transpose*Matrix.of Y.up*entryConjugate I (F.upRight : Matrix I I ℂ)
  down := (F.quarkLeft : Matrix I I ℂ).transpose*Matrix.of Y.down*entryConjugate I (F.downRight : Matrix I I ℂ)
  chargedLepton := (F.leptonLeft : Matrix I I ℂ).transpose*Matrix.of Y.chargedLepton*
    entryConjugate I (F.chargedRight : Matrix I I ℂ)

theorem dirac_chiral_row_cancellation (U V : unitary (Matrix I I ℂ)) (Y : Matrix I I ℂ) :
    (U : Matrix I I ℂ).transpose*
      entryConjugate I ((U : Matrix I I ℂ)*Y*star (V : Matrix I I ℂ))*
        entryConjugate I (V : Matrix I I ℂ)=entryConjugate I Y := by
  rw [entry_conjugate_mul,entry_conjugate_mul,entry_conjugate_star]
  calc
    _=((U : Matrix I I ℂ).transpose*entryConjugate I (U : Matrix I I ℂ))*
        entryConjugate I Y*((V : Matrix I I ℂ).transpose*entryConjugate I (V : Matrix I I ℂ)) := by
      simp only [Matrix.mul_assoc]
    _=_ := by rw [unitary_transpose_conjugate,unitary_transpose_conjugate,one_mul,mul_one]

theorem physical_dirac_chiral_family_square (F : GenerationPacket.OriginalFamilyBasis I)
    (Y : ChargedSM.YukawaParameters I) :
    chiralFamilyTransform I F (diracToChiralYukawa I (physicalDiracFamilyRebase I F Y))=
      diracToChiralYukawa I Y := by
  apply dirac_yukawa_parameters_ext
  · change (F.quarkLeft : Matrix I I ℂ).transpose*
      entryConjugate I ((F.quarkLeft : Matrix I I ℂ)*Matrix.of Y.up*star (F.upRight : Matrix I I ℂ))*
        entryConjugate I (F.upRight : Matrix I I ℂ)=entryConjugate I (Matrix.of Y.up)
    exact dirac_chiral_row_cancellation I F.quarkLeft F.upRight (Matrix.of Y.up)
  · change (F.quarkLeft : Matrix I I ℂ).transpose*
      entryConjugate I ((F.quarkLeft : Matrix I I ℂ)*Matrix.of Y.down*star (F.downRight : Matrix I I ℂ))*
        entryConjugate I (F.downRight : Matrix I I ℂ)=entryConjugate I (Matrix.of Y.down)
    exact dirac_chiral_row_cancellation I F.quarkLeft F.downRight (Matrix.of Y.down)
  · change (F.leptonLeft : Matrix I I ℂ).transpose*
      entryConjugate I ((F.leptonLeft : Matrix I I ℂ)*Matrix.of Y.chargedLepton*
        star (F.chargedRight : Matrix I I ℂ))*
        entryConjugate I (F.chargedRight : Matrix I I ℂ)=entryConjugate I (Matrix.of Y.chargedLepton)
    exact dirac_chiral_row_cancellation I F.leptonLeft F.chargedRight (Matrix.of Y.chargedLepton)

end AASCKleinGordon.StructuralSM.GradedGauge
