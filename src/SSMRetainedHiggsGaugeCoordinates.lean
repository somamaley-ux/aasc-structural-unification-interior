import SSMRetainedHiggsCurrentReceiver
import SSMHiggsBackgroundStabilizer

/-! Literal comparison between the pair-valued kinetic Higgs and the same
Fin-two represented Higgs used by the retained gauge action. No source
admission follows from this coordinate equivalence. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource

theorem actual_current_higgs_character_coordinate_square (z : unitary ℂ)
    (H : LocalLaw.Higgs.Doublet) :
    ActualGauge.smHiggs (1,1,z) (ActualGauge.higgsCoordinates H) =
      ActualGauge.higgsCoordinates ((z : ℂ)^3 • H) := by
  rw [actual_higgs_pure_hypercharge_character,map_smul]

theorem actual_current_higgs_direction_coordinate_square
    (B : AbelianConnectionJet) (H : LocalLaw.Higgs.Doublet) (i : Fin 4) :
    ActualGauge.higgsCoordinates (higgsGaugeDirection B H i) =
      (-(Complex.I * (3 * B i : ℝ))) • ActualGauge.higgsCoordinates H := by
  ext j
  fin_cases j <;> rfl

theorem actual_current_higgs_covariant_coordinate_square
    (A : AbelianConnectionJet) (H : LocalLaw.Higgs.Doublet) (dH : HiggsJet) (i : Fin 4) :
    ActualGauge.higgsCoordinates (higgsCovariantJet A H dH i) =
      ActualGauge.higgsCoordinates (dH i) -
        (Complex.I * (3 * A i : ℝ)) • ActualGauge.higgsCoordinates H := by
  rw [higgsCovariantJet,map_add,actual_current_higgs_direction_coordinate_square,
    neg_smul,sub_eq_add_neg]

end AASCKleinGordon.StructuralSM.RetainedSource
