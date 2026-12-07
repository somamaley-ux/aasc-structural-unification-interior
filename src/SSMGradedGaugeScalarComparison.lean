import SSMGradedGaugeFamilyContractions
import SSMGradedGaugeCoordinateContractions

/-! Explicit component formula for the actual arbitrary-family contraction.
The subsequent equality with the retained coefficientEvaluation is a separate
finite coefficient identity, not an input to this theorem. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u

def chargedComponentFormula (I : Type u) [Fintype I]
    (Y : ChargedSM.YukawaParameters I) (H : ChargedSM.EvenIndex → ℂ)
    (x y : OddIndex I → ℂ) : ℂ :=
  ∑ i : I,∑ j : I,∑ s : Fin 2,∑ t : Fin 2,ChargedSM.epsilon s t *
    (Y.up i j*(∑ c : Fin 3,∑ a : Fin 2,∑ b : Fin 2,
      x (.inl (.inl (i,c,a,s),false))*y (.inr (.inl (j,c,t),false))*
        ChargedSM.epsilon a b*H (.inl b))+
     Y.down i j*(∑ c : Fin 3,∑ a : Fin 2,
      x (.inl (.inl (i,c,a,s),false))*y (.inr (.inr (.inl (j,c,t)),false))*H (.inr a))+
     Y.chargedLepton i j*(∑ a : Fin 2,H (.inr a)*x (.inl (.inr (i,a,s),false)))*
      y (.inr (.inr (.inr (j,t)),false)))

theorem actual_family_component_formula (I : Type u) [Fintype I]
    (Y : ChargedSM.YukawaParameters I) (H : ChargedSM.EvenIndex → ℂ)
    (x y : OddIndex I → ℂ) :
    coordinateFamilyContraction I Y H x y=chargedComponentFormula I Y H x y := by
  unfold coordinateFamilyContraction fullFamilyContraction chargedComponentFormula
  simp only [full_up_coordinate_formula,full_down_coordinate_formula]
  simp only [actualFieldCoordinates,oddComponentCoordinates,evenComponentCoordinates,
    LinearEquiv.coe_mk,LinearEquiv.coe_symm_mk',LinearMap.coe_mk,AddHom.coe_mk,
    LinearEquiv.apply_symm_apply]
  simp only [dual_coordinate_evaluation]
  simp only [LinearEquiv.apply_symm_apply,mul_assoc]

end AASCKleinGordon.StructuralSM.GradedGauge
