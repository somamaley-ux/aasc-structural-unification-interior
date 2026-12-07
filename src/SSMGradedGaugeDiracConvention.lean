import SSMGradedGaugeOriginalProjection

/-! Explicit Dirac-arrow to all-left charged coefficient convention, with
actual inverse coefficient extraction. Existing direct-holomorphic-Y readers
are preserved; no source admission is inferred by this receiving map. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u)

def diracToChiralYukawa (Y : ChargedSM.YukawaParameters I) : ChargedSM.YukawaParameters I where
  up i j := star (Y.up i j)
  down i j := star (Y.down i j)
  chargedLepton i j := star (Y.chargedLepton i j)

theorem dirac_yukawa_parameters_ext (Y Z : ChargedSM.YukawaParameters I)
    (hu : Y.up=Z.up) (hd : Y.down=Z.down) (he : Y.chargedLepton=Z.chargedLepton) : Y=Z := by
  cases Y;cases Z;simp_all

theorem dirac_to_chiral_involutive : Function.Involutive (diracToChiralYukawa I) := by
  intro Y
  apply dirac_yukawa_parameters_ext
  all_goals funext i j;exact star_star _

theorem dirac_to_chiral_injective : Function.Injective (diracToChiralYukawa I) :=
  (dirac_to_chiral_involutive I).injective

variable [Fintype I]

def physicalChargedLaw (Y : ChargedSM.YukawaParameters I) : ChargedSM.LawAlgebra I :=
  realChargedOperation I (diracToChiralYukawa I Y)

theorem physical_charged_law_gauge_invariant (Y : ChargedSM.YukawaParameters I)
    (g : ActualGauge.SMGroup) :
    actualRetainedLawAction I g (physicalChargedLaw I Y)=physicalChargedLaw I Y :=
  actual_real_charged_invariant I _ g

theorem physical_charged_law_self_conjugate (Y : ChargedSM.YukawaParameters I) :
    actualRetainedHc I (physicalChargedLaw I Y)=physicalChargedLaw I Y :=
  actual_real_charged_self_conjugate I _

theorem physical_charged_law_original_retraction (Y : ChargedSM.YukawaParameters I) :
    originalOddProjection I (physicalChargedLaw I Y)=ChargedSM.chargedOperation I (diracToChiralYukawa I Y) :=
  real_charged_original_retraction I _

def physicalDiracCoefficients (x : ChargedSM.LawAlgebra I) : ChargedSM.YukawaParameters I where
  up i j := star (MvPolynomial.coeff (Finsupp.single (.inl 1) 1)
    (ChargedSM.upProbe I i j (originalOddProjection I x)))
  down i j := star (MvPolynomial.coeff (Finsupp.single (.inr 0) 1)
    (ChargedSM.downProbe I i j (originalOddProjection I x)))
  chargedLepton i j := star (MvPolynomial.coeff (Finsupp.single (.inr 0) 1)
    (ChargedSM.leptonProbe I i j (originalOddProjection I x)))

theorem physical_dirac_coefficients_recover (Y : ChargedSM.YukawaParameters I) :
    physicalDiracCoefficients I (physicalChargedLaw I Y)=Y := by
  apply dirac_yukawa_parameters_ext
  · funext i j
    change star (MvPolynomial.coeff (Finsupp.single (.inl 1) 1)
      (ChargedSM.upProbe I i j (originalOddProjection I (physicalChargedLaw I Y))))=Y.up i j
    rw [physical_charged_law_original_retraction,ChargedSM.up_tensor_read]
    simp [diracToChiralYukawa,ChargedSM.higgs,MvPolynomial.coeff_C_mul]
  · funext i j
    change star (MvPolynomial.coeff (Finsupp.single (.inr 0) 1)
      (ChargedSM.downProbe I i j (originalOddProjection I (physicalChargedLaw I Y))))=Y.down i j
    rw [physical_charged_law_original_retraction,ChargedSM.down_tensor_read]
    simp [diracToChiralYukawa,ChargedSM.conjugateHiggs,MvPolynomial.coeff_C_mul]
  · funext i j
    change star (MvPolynomial.coeff (Finsupp.single (.inr 0) 1)
      (ChargedSM.leptonProbe I i j (originalOddProjection I (physicalChargedLaw I Y))))=Y.chargedLepton i j
    rw [physical_charged_law_original_retraction,ChargedSM.lepton_tensor_read]
    simp [diracToChiralYukawa,ChargedSM.conjugateHiggs,MvPolynomial.coeff_C_mul]

theorem physical_charged_law_injective : Function.Injective (physicalChargedLaw I) :=
  (Function.LeftInverse.injective (physical_dirac_coefficients_recover I))

end AASCKleinGordon.StructuralSM.GradedGauge
