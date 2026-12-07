import SSMGenerationUniformJointReceipt

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open scoped ComplexOrder MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem factor_isUnit_of_positive_response (X : Matrix I I ℂ)
    (h : (X * star X).PosDef) : IsUnit X := by
  apply (Matrix.isUnit_iff_isUnit_det X).mpr
  have hd := (Matrix.isUnit_iff_isUnit_det (X * star X)).mp h.isUnit
  rw [Matrix.det_mul] at hd
  exact isUnit_of_mul_isUnit_left hd

theorem upYukawa_isUnit : IsUnit (upYukawa (I := I)) := by
  apply factor_isUnit_of_positive_response
  rw [upYukawa_receipt]
  exact upResponse_posDef

theorem uniformChargedFactor_isUnit (z : EdgePhases I) : IsUnit (uniformChargedFactor z) := by
  apply factor_isUnit_of_positive_response
  rw [uniformChargedFactor_receipt]
  exact uniformChargedResponse_posDef z

theorem leptonYukawa_isUnit : IsUnit (leptonYukawa (I := I)) := by
  apply factor_isUnit_of_positive_response
  rw [leptonYukawa_receipt]
  exact leptonResponse_posDef

theorem neutralMajoranaFactor_isUnit : IsUnit (neutralMajoranaFactor (I := I)) := by
  apply factor_isUnit_of_positive_response
  rw [neutralMajoranaFactor_star, neutralMajoranaFactor_square]
  exact neutralResponse_posDef

end AASCKleinGordon.StructuralSM.GenerationPacket
