import SSMCustodialMatterReducedKinetic
import SSMCustodialMatterCompletedDetectors

/-! Literal MIN receiving statement at the original common-aligned target.
The full completed Yukawa law and actual reduced formed kinetic are retained.
This is downstream of the Kernel, not a converse source-admission argument. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open GradedGauge CustodialScalar PhysicalOperative
universe u
variable (I : Type u) [Fintype I]
attribute [local irreducible] rightFirstLaw rightFirstTensor fermionJetTensorEquiv

def minimalCompletedLaw (sigma : FermionSpinConvention)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p)
    (Y : ChargedSM.YukawaParameters I) : FermionJetLaw I :=
  fermionRealKinetic I sigma (fermionFormedConnection I p (phaseZeroConnection p A))+
    fermionJetLawInclude I (ChargedSM.chargedOperation I Y+
      actualRetainedHc I (ChargedSM.chargedOperation I Y))

theorem actual_MIN_same_original_hc (Y : ChargedSM.YukawaParameters I) :
    actualFermionJetHc I (fermionJetLawInclude I (ChargedSM.chargedOperation I Y))=
      fermionJetLawInclude I (actualRetainedHc I (ChargedSM.chargedOperation I Y)) :=
  fermion_jet_hc_original_square I _

theorem actual_MIN_completed_kinetic_law_invariance_iff
    (sigma : FermionSpinConvention) (p : AASCSemanticExhaustion.CoordinatePoint)
    (A : FormedConnectionAt p) (Y : ChargedSM.YukawaParameters I) :
    (∀ R : SU2,rightFirstLaw I R (minimalCompletedLaw I sigma p A Y)=
      minimalCompletedLaw I sigma p A Y) ↔ Y.up=Y.down ∧ Y.chargedLepton=0 := by
  constructor
  · intro h
    apply (actual_MIN_completed_polynomial_invariance_iff I Y).mp
    intro R
    have e := h R
    unfold minimalCompletedLaw at e
    have hadd : ∀ x y : FermionJetLaw I, rightFirstLaw I R (x+y)=
        rightFirstLaw I R x+rightFirstLaw I R y := fun x y =>
      (rightFirstLaw I R).map_add' x y
    rw [hadd,actual_phase_zero_real_kinetic_invariant,
      actual_right_first_original_square] at e
    apply fermion_jet_law_injective I
    exact add_left_cancel e
  · rintro ⟨ha,he⟩ R
    unfold minimalCompletedLaw
    have hadd : ∀ x y : FermionJetLaw I, rightFirstLaw I R (x+y)=
        rightFirstLaw I R x+rightFirstLaw I R y := fun x y =>
      (rightFirstLaw I R).map_add' x y
    rw [hadd,actual_phase_zero_real_kinetic_invariant,
      actual_right_first_original_square]
    rw [(actual_MIN_completed_polynomial_invariance_iff I Y).mpr ⟨ha,he⟩ R]

end AASCKleinGordon.StructuralSM.CustodialMatter
