import SSMGenerationUniformJointReceipt
import SSMChargedSMOperations

/-! Actual coefficient adapter into the retained typed charged-law algebra.
It supplies constructed matrices, not a premise that source admission succeeded. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def chargedParameters (z : EdgePhases I) : ChargedSM.YukawaParameters I :=
  { up := upYukawa
    down := uniformChargedFactor z
    chargedLepton := leptonYukawa }

@[simp] theorem chargedParameters_up (z : EdgePhases I) : (chargedParameters z).up = upYukawa := rfl
@[simp] theorem chargedParameters_down (z : EdgePhases I) :
    (chargedParameters z).down = uniformChargedFactor z := rfl
@[simp] theorem chargedParameters_lepton (z : EdgePhases I) :
    (chargedParameters z).chargedLepton = leptonYukawa := rfl

noncomputable def actualChargedOperation (z : EdgePhases I) : ChargedSM.LawAlgebra I :=
  ChargedSM.chargedOperation I (chargedParameters z)

theorem actualChargedOperation_receipt (z : EdgePhases I) :
    actualChargedOperation z = ChargedSM.chargedOperation I
      { up := upYukawa, down := uniformChargedFactor z, chargedLepton := leptonYukawa } := rfl

end AASCKleinGordon.StructuralSM.GenerationPacket
