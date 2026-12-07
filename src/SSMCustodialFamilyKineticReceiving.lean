import SSMCustodialFamilyFieldGenerators
import SSMCustodialMatterMINEndpoints

/-! Actual constant family transport of the SAME full original kinetic and
completed Yukawa law. Matrix unitarity, rows and formed-connection commutation
are derived in the preceding modules, not supplied as preservation inputs. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialFamilyReception
open GradedGauge CustodialMatter Matrix PhysicalOperative
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

theorem actual_family_first_covariant_image (F : GenerationPacket.OriginalFamilyBasis I)
    (A : FermionConnectionOperand I) (mu : Fin 4) (a : FermionSpinIndex I) :
    familyFirstLawEquiv I F (fermionCovariantDerivative I A mu a)=
      (fermionRowApply (internalFamilyMatrix I F) (fun k => fermionRawDerivative I mu (k,a.2))+
        (-Complex.I) • fermionRowApply (A mu)
          (fermionRowApply (internalFamilyMatrix I F)
            (fun k => fermionFieldGenerator I (k,a.2) none))) a.1 := by
  rcases a with ⟨a,s⟩
  simp only [fermionCovariantDerivative,Pi.add_apply,fermionRawDerivative,
    fermionConnectionDirection,map_add,map_sum,map_smul,actual_family_first_field,
    fermionRowApply,Pi.smul_apply,Finset.smul_sum,smul_smul,mul_assoc]

theorem actual_family_first_conjugate_pair (F : GenerationPacket.OriginalFamilyBasis I)
    (a : FermionSpinIndex I) :
    familyFirstLawEquiv I F (fermionConjugateGenerator I a none)=
      fermionRowApply ((internalFamilyMatrix I F).map star)
        (fun k => fermionConjugateGenerator I (k,a.2) none) a.1 := by
  rcases a with ⟨a,s⟩
  exact actual_family_first_conjugate I F a s none

theorem actual_family_first_half_image (F : GenerationPacket.OriginalFamilyBasis I)
    (A : FermionConnectionOperand I) (sigma : FermionSpinConvention) :
    familyFirstLawEquiv I F (fermionKineticHalf I sigma A)=
      fermionValuedKinetic sigma
        (fun a => fermionRowApply ((internalFamilyMatrix I F).map star)
          (fun k => fermionConjugateGenerator I (k,a.2) none) a.1)
        (fun mu a => (fermionRowApply (internalFamilyMatrix I F)
            (fun k => fermionRawDerivative I mu (k,a.2))+
          (-Complex.I) • fermionRowApply (A mu)
            (fermionRowApply (internalFamilyMatrix I F)
              (fun k => fermionFieldGenerator I (k,a.2) none))) a.1) := by
  calc
    _=fermionValuedKinetic sigma
        (fun a => familyFirstLawEquiv I F (fermionConjugateGenerator I a none))
        (fun mu a => familyFirstLawEquiv I F (fermionCovariantDerivative I A mu a)) := by
      unfold fermionKineticHalf
      rw [← fermion_valued_kinetic_actual_square,fermion_valued_kinetic_map]
    _=_ := congrArg₂ (fermionValuedKinetic sigma)
      (funext (actual_family_first_conjugate_pair I F))
      (funext (fun mu => funext (actual_family_first_covariant_image I F A mu)))

theorem actual_family_first_kinetic_transformed_square
    (F : GenerationPacket.OriginalFamilyBasis I) (A : FermionConnectionOperand I)
    (sigma : FermionSpinConvention) :
    familyFirstLawEquiv I F (fermionKineticHalf I sigma
      (fun mu => fermionTransformedPotential (internalFamilyMatrix I F)
        (internalFamilyMatrix I F).conjTranspose 0 (A mu)))=
      fermionKineticHalf I sigma A := by
  rw [actual_family_first_half_image]
  apply constant_unitary_kinetic_square I _ ?_ A sigma
  convert actual_family_internal_star_inverse I F using 1
  ext a b
  by_cases hab : a=b <;> simp [Matrix.one_apply,hab]

theorem actual_family_formed_kinetic_half (F : GenerationPacket.OriginalFamilyBasis I)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p)
    (sigma : FermionSpinConvention) :
    familyFirstLawEquiv I F (fermionKineticHalf I sigma (fermionFormedConnection I p A))=
      fermionKineticHalf I sigma (fermionFormedConnection I p A) := by
  have h := actual_family_first_kinetic_transformed_square I F (fermionFormedConnection I p A) sigma
  simpa only [actual_family_formed_transformed_potential] using h

theorem actual_family_formed_real_kinetic (F : GenerationPacket.OriginalFamilyBasis I)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p)
    (sigma : FermionSpinConvention) :
    familyFirstLawEquiv I F (fermionRealKinetic I sigma (fermionFormedConnection I p A))=
      fermionRealKinetic I sigma (fermionFormedConnection I p A) := by
  unfold fermionRealKinetic fermionRealCompletion
  rw [map_smul,map_add,← actual_family_first_law_hc,actual_family_formed_kinetic_half]

theorem actual_family_MIN_completed_transport (F : GenerationPacket.OriginalFamilyBasis I)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p)
    (sigma : FermionSpinConvention) (Y : ChargedSM.YukawaParameters I) :
    familyFirstLawEquiv I F (minimalCompletedLaw I sigma p A Y)=
      minimalCompletedLaw I sigma p A (chiralFamilyTransform I F Y) := by
  unfold minimalCompletedLaw
  rw [map_add,actual_family_formed_real_kinetic,actual_family_first_law_original_square]
  exact congrArg (fun z => fermionRealKinetic I sigma
    (fermionFormedConnection I p (phaseZeroConnection p A))+fermionJetLawInclude I z)
      (actual_family_completed_square I F Y)

end AASCKleinGordon.StructuralSM.CustodialFamilyReception
