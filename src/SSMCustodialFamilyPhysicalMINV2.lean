import SSMCustodialFamilyMINReceiving

/-! Literal physical Dirac-coefficient receiving of the SAME MIN law.
The accepted Dirac-to-all-left coefficient map is retained explicitly; actual
family arrows act on fields and rebased coefficients jointly. No physical
source equivalence or empirical alignment is assumed. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialFamilyReception.PhysicalMINV2
open GradedGauge CustodialMatter CustodialScalar PhysicalOperative
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

def physicalMinimalLaw (sigma : FermionSpinConvention)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p)
    (Y : ChargedSM.YukawaParameters I) : FermionJetLaw I :=
  fermionRealKinetic I sigma (fermionFormedConnection I p (phaseZeroConnection p A))+
    fermionJetLawInclude I (physicalChargedLaw I Y)

omit [DecidableEq I] in
theorem actual_physical_MIN_is_same_chiral_law
    (sigma : FermionSpinConvention) (p : AASCSemanticExhaustion.CoordinatePoint)
    (A : FormedConnectionAt p) (Y : ChargedSM.YukawaParameters I) :
    physicalMinimalLaw I sigma p A Y=minimalCompletedLaw I sigma p A (diracToChiralYukawa I Y) := rfl

theorem actual_physical_MIN_basis_transport (F : GenerationPacket.OriginalFamilyBasis I)
    (sigma : FermionSpinConvention) (p : AASCSemanticExhaustion.CoordinatePoint)
    (A : FormedConnectionAt p) (Y : ChargedSM.YukawaParameters I) :
    familyFirstLawEquiv I F (physicalMinimalLaw I sigma p A (physicalDiracFamilyRebase I F Y))=
      physicalMinimalLaw I sigma p A Y := by
  unfold physicalMinimalLaw
  rw [map_add,actual_family_formed_real_kinetic,actual_family_first_law_original_square]
  exact congrArg (fun z => fermionRealKinetic I sigma
    (fermionFormedConnection I p (phaseZeroConnection p A))+fermionJetLawInclude I z)
      (physical_charged_field_family_square I F Y)

omit [Fintype I] [DecidableEq I] in
theorem actual_physical_MIN_alignment_iff (Y : ChargedSM.YukawaParameters I) :
    ((diracToChiralYukawa I Y).up=(diracToChiralYukawa I Y).down ∧
      (diracToChiralYukawa I Y).chargedLepton=0) ↔ Y.up=Y.down ∧ Y.chargedLepton=0 := by
  constructor
  · rintro ⟨hu,he⟩
    constructor
    · funext i j
      have e := congrArg star (congrFun (congrFun hu i) j)
      simpa only [diracToChiralYukawa,star_star] using e
    · funext i j
      have e := congrArg star (congrFun (congrFun he i) j)
      simpa only [diracToChiralYukawa,Pi.zero_apply,star_zero,star_star] using e
  · rintro ⟨hu,he⟩
    constructor
    · change (fun i j => star (Y.up i j))=(fun i j => star (Y.down i j))
      rw [hu]
    · change (fun i j => star (Y.chargedLepton i j))=0
      rw [he]
      funext i j
      simp only [Pi.zero_apply,star_zero]

omit [DecidableEq I] in
theorem actual_physical_MIN_literal_invariance_iff
    (sigma : FermionSpinConvention) (p : AASCSemanticExhaustion.CoordinatePoint)
    (A : FormedConnectionAt p) (Y : ChargedSM.YukawaParameters I) :
    (∀ R : SU2,rightFirstLaw I R (physicalMinimalLaw I sigma p A Y)=
      physicalMinimalLaw I sigma p A Y) ↔ Y.up=Y.down ∧ Y.chargedLepton=0 := by
  rw [actual_physical_MIN_is_same_chiral_law,actual_MIN_completed_kinetic_law_invariance_iff,
    actual_physical_MIN_alignment_iff]

theorem actual_physical_MIN_rebased_action_invariance_iff
    (F : GenerationPacket.OriginalFamilyBasis I) (sigma : FermionSpinConvention)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p)
    (Y : ChargedSM.YukawaParameters I) :
    (∀ R : SU2,familyFirstCustodialHom I F R
      (physicalMinimalLaw I sigma p A (physicalDiracFamilyRebase I F Y))=
        physicalMinimalLaw I sigma p A (physicalDiracFamilyRebase I F Y)) ↔
      Y.up=Y.down ∧ Y.chargedLepton=0 := by
  rw [← actual_physical_MIN_literal_invariance_iff I sigma p A Y]
  constructor
  · intro h R
    have e := congrArg (familyFirstLawEquiv I F) (h R)
    rw [actual_family_first_custodial_square,actual_physical_MIN_basis_transport] at e
    exact e
  · intro h R
    apply (familyFirstLawEquiv I F).injective
    rw [actual_family_first_custodial_square,actual_physical_MIN_basis_transport]
    exact h R

end AASCKleinGordon.StructuralSM.CustodialFamilyReception.PhysicalMINV2
