import SSMCustodialMatterFirstJetGenerators
import SSMCustodialMatterKineticConnection
import SSMCustodialMatterAlignedLaw
import SSMFermionJetLocalGauge

/-! Whole original fermion kinetic and aligned minimal Yukawa laws under
the same constant right action, at the literal external-coupling-zero target. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open Matrix CustodialScalar GradedGauge PhysicalOperative
universe u
variable (I : Type u) [Fintype I]
local instance : DecidableEq I := Classical.decEq _
attribute [local irreducible] rightFirstLaw rightFirstTensor fermionJetTensorEquiv internalRightMatrix

theorem actual_right_first_covariant_image (R : SU2) (A : FermionConnectionOperand I)
    (mu : Fin 4) (a : FermionSpinIndex I) :
    rightFirstLaw I R (fermionCovariantDerivative I A mu a)=
      (fermionRowApply (internalRightMatrix I R⁻¹) (fun k => fermionRawDerivative I mu (k,a.2))+
        (-Complex.I) • fermionRowApply (A mu)
          (fermionRowApply (internalRightMatrix I R⁻¹)
            (fun k => fermionFieldGenerator I (k,a.2) none))) a.1 := by
  rcases a with ⟨a,s⟩
  simp only [fermionCovariantDerivative,Pi.add_apply,fermionRawDerivative,
    fermionConnectionDirection,map_add,map_sum,map_smul,actual_right_first_field,
    fermionRowApply,Pi.smul_apply,Finset.smul_sum,smul_smul,mul_assoc]

theorem actual_right_first_conjugate_pair (R : SU2) (a : FermionSpinIndex I) :
    rightFirstLaw I R (fermionConjugateGenerator I a none)=
      fermionRowApply ((internalRightMatrix I R⁻¹).map star)
        (fun k => fermionConjugateGenerator I (k,a.2) none) a.1 := by
  rcases a with ⟨a,s⟩
  exact actual_right_first_conjugate I R a s none

theorem actual_right_first_half_image (R : SU2)
    (A : FermionConnectionOperand I) (sigma : FermionSpinConvention) :
    rightFirstLaw I R (fermionKineticHalf I sigma A)=
      fermionValuedKinetic sigma
        (fun a => fermionRowApply ((internalRightMatrix I R⁻¹).map star)
          (fun k => fermionConjugateGenerator I (k,a.2) none) a.1)
        (fun mu a => (fermionRowApply (internalRightMatrix I R⁻¹)
            (fun k => fermionRawDerivative I mu (k,a.2))+
          (-Complex.I) • fermionRowApply (A mu)
            (fermionRowApply (internalRightMatrix I R⁻¹)
              (fun k => fermionFieldGenerator I (k,a.2) none))) a.1) := by
  calc
    _=fermionValuedKinetic sigma
        (fun a => rightFirstLaw I R (fermionConjugateGenerator I a none))
        (fun mu a => rightFirstLaw I R (fermionCovariantDerivative I A mu a)) := by
      unfold fermionKineticHalf
      rw [← fermion_valued_kinetic_actual_square,fermion_valued_kinetic_map]
    _=_ := congrArg₂ (fermionValuedKinetic sigma)
      (funext (actual_right_first_conjugate_pair I R))
      (funext (fun mu => funext (actual_right_first_covariant_image I R A mu)))

theorem actual_zero_internal_row (x : FermionInternalIndex I → FermionJetLaw I) :
    fermionRowApply (0 : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) x=0 := by
  funext k
  simp only [fermionRowApply,Matrix.zero_apply,zero_smul,Finset.sum_const_zero,Pi.zero_apply]

theorem constant_unitary_kinetic_square
    (U : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ)
    (hU : U.conjTranspose*U=1) (A : FermionConnectionOperand I)
    (sigma : FermionSpinConvention) :
    fermionValuedKinetic sigma
      (fun a => fermionRowApply (U.map star) (fun k => fermionConjugateGenerator I (k,a.2) none) a.1)
      (fun mu a => (fermionRowApply U (fun k => fermionRawDerivative I mu (k,a.2))+
        (-Complex.I) • fermionRowApply (fermionTransformedPotential U U.conjTranspose 0 (A mu))
          (fermionRowApply U (fun k => fermionFieldGenerator I (k,a.2) none))) a.1)=
      fermionKineticHalf I sigma A := by
  have h := fermion_local_kinetic_polynomial_square I sigma U U.conjTranspose
    (fun _ => 0) hU hU A
  simpa only [actual_zero_internal_row,add_zero] using h

theorem actual_right_first_kinetic_transformed_square (R : SU2)
    (A : FermionConnectionOperand I) (sigma : FermionSpinConvention) :
    rightFirstLaw I R (fermionKineticHalf I sigma
      (fun mu => fermionTransformedPotential (internalRightMatrix I R⁻¹)
        (internalRightMatrix I R⁻¹).conjTranspose 0 (A mu)))=
      fermionKineticHalf I sigma A := by
  rw [actual_right_first_half_image]
  exact constant_unitary_kinetic_square I _ (actual_right_internal_star_inverse I R⁻¹) A sigma

theorem actual_phase_zero_kinetic_half_invariant (R : SU2)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p)
    (sigma : FermionSpinConvention) :
    rightFirstLaw I R (fermionKineticHalf I sigma
      (fermionFormedConnection I p (phaseZeroConnection p A)))=
      fermionKineticHalf I sigma (fermionFormedConnection I p (phaseZeroConnection p A)) := by
  have h := actual_right_first_kinetic_transformed_square I R
    (fermionFormedConnection I p (phaseZeroConnection p A)) sigma
  simpa only [actual_phase_zero_transformed_potential] using h

theorem actual_phase_zero_real_kinetic_invariant (R : SU2)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p)
    (sigma : FermionSpinConvention) :
    rightFirstLaw I R (fermionRealKinetic I sigma
      (fermionFormedConnection I p (phaseZeroConnection p A)))=
      fermionRealKinetic I sigma (fermionFormedConnection I p (phaseZeroConnection p A)) := by
  unfold fermionRealKinetic fermionRealCompletion
  rw [map_smul,map_add,← actual_right_first_law_hc,actual_phase_zero_kinetic_half_invariant]

theorem actual_aligned_MIN_kinetic_and_yukawa (R : SU2)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p)
    (sigma : FermionSpinConvention) (Y : I → I → ℂ) :
    rightFirstLaw I R
      (fermionRealKinetic I sigma (fermionFormedConnection I p (phaseZeroConnection p A))+
        fermionJetLawInclude I (ChargedSM.chargedOperation I (alignedMinimalYukawa I Y)+
          actualRetainedHc I (ChargedSM.chargedOperation I (alignedMinimalYukawa I Y))))=
      fermionRealKinetic I sigma (fermionFormedConnection I p (phaseZeroConnection p A))+
        fermionJetLawInclude I (ChargedSM.chargedOperation I (alignedMinimalYukawa I Y)+
          actualRetainedHc I (ChargedSM.chargedOperation I (alignedMinimalYukawa I Y))) := by
  rw [map_add,actual_phase_zero_real_kinetic_invariant,actual_right_first_original_square,
    actual_aligned_original_plus_hc_invariant]

end AASCKleinGordon.StructuralSM.CustodialMatter
