import SSMGradedGaugeNeutralBackground

/-! Constructed matrix detectors separate actual neutral field polynomials.
No exterior basis or scalar substitution for odd generators is assumed. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u v

section Detector
variable (R : Type u) [CommRing R] {K : Type v}

def neutralOddPairReadout (i j : K) : ExteriorAlgebra R (K →₀ R) →ₗ[R] R where
  toFun := ChargedPolynomial.readOddPair R i j
  map_add' := by intros;simp [ChargedPolynomial.readOddPair]
  map_smul' := by intros;simp [ChargedPolynomial.readOddPair,Matrix.smul_apply]

theorem neutral_odd_pair_readout_product (i j k l : K) :
    neutralOddPairReadout R i j (ChargedPolynomial.odd R k*ChargedPolynomial.odd R l)=
      Finsupp.single k (1:R) i*Finsupp.single l (1:R) j -
        Finsupp.single k (1:R) j*Finsupp.single l (1:R) i := by
  simp [neutralOddPairReadout,ChargedPolynomial.readOddPair,map_mul,
    ChargedPolynomial.detector,ChargedPolynomial.odd,ExteriorAlgebra.lift_ι_apply,
    ChargedPolynomial.linearCreation,ChargedPolynomial.creation,ChargedPolynomial.firstCreator,
    ChargedPolynomial.secondCreator,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals ring

end Detector

variable (I : Type u) [Fintype I]

def neutralMassProbe (i j : I) : ExteriorAlgebra ℂ (OddIndex I →₀ ℂ) →ₗ[ℂ] ℂ :=
  neutralOddPairReadout ℂ (originalLeptonIndex I i 0 0) (originalLeptonIndex I j 0 1)

omit [Fintype I] in
theorem original_lepton_index_injective (s : Fin 2) :
    Function.Injective (fun i : I => originalLeptonIndex I i 0 s) := by
  intro i j h
  exact congrArg Prod.fst (Sum.inr.inj (congrArg Prod.fst (Sum.inl.inj h)))

omit [Fintype I] in
theorem original_lepton_single_same_spin (i j : I) (s : Fin 2) :
    Finsupp.single (originalLeptonIndex I i 0 s) (1:ℂ) (originalLeptonIndex I j 0 s)=
      Finsupp.single i (1:ℂ) j :=
  Finsupp.single_apply_left (original_lepton_index_injective I s) i j 1

omit [Fintype I] in
theorem original_lepton_single_cross_spin (i j : I) (s t : Fin 2) (hst : s≠t) :
    Finsupp.single (originalLeptonIndex I i 0 s) (1:ℂ) (originalLeptonIndex I j 0 t)=0 := by
  apply Finsupp.single_eq_of_ne'
  intro h
  have ht := congrArg (fun o : OddIndex I => match o with
    | .inl (.inr (_,_,r),_) => r
    | _ => 0) h
  exact hst ht

omit [Fintype I] in
theorem neutral_mass_pair_probe (i j k l : I) :
    neutralMassProbe I i j (neutralMassPair I k l)=
      Finsupp.single k (1:ℂ) i*Finsupp.single l (1:ℂ) j +
        Finsupp.single k (1:ℂ) j*Finsupp.single l (1:ℂ) i := by
  classical
  change neutralOddPairReadout ℂ (originalLeptonIndex I i 0 0) (originalLeptonIndex I j 0 1)
    (ChargedPolynomial.odd ℂ (originalLeptonIndex I k 0 0)*
       ChargedPolynomial.odd ℂ (originalLeptonIndex I l 0 1) -
     ChargedPolynomial.odd ℂ (originalLeptonIndex I k 0 1)*
       ChargedPolynomial.odd ℂ (originalLeptonIndex I l 0 0))=_
  rw [map_sub,neutral_odd_pair_readout_product,neutral_odd_pair_readout_product]
  have h01 : ∀ k l : I,Finsupp.single (originalLeptonIndex I k 0 0) (1:ℂ)
      (originalLeptonIndex I l 0 1)=0 := fun k l =>
    original_lepton_single_cross_spin I k l 0 1 (by decide)
  have h10 : ∀ k l : I,Finsupp.single (originalLeptonIndex I k 0 1) (1:ℂ)
      (originalLeptonIndex I l 0 0)=0 := fun k l =>
    original_lepton_single_cross_spin I k l 1 0 (by decide)
  simp only [original_lepton_single_same_spin,h01,h10,mul_zero,
    sub_zero,zero_sub,sub_neg_eq_add]

theorem neutral_majorana_mass_probe (m : I → I → ℂ) (i j : I) :
    neutralMassProbe I i j (neutralMajoranaMassOperation I m)=(m i j+m j i)/2 := by
  classical
  simp [neutralMajoranaMassOperation,map_smul,map_sum,neutral_mass_pair_probe,
    smul_eq_mul,mul_add,Finset.sum_add_distrib,Finsupp.single_apply,mul_ite]
  all_goals ring

theorem neutral_majorana_symmetric_mass_probe (m : I → I → ℂ)
    (hm : ∀ i j,m i j=m j i) (i j : I) :
    neutralMassProbe I i j (neutralMajoranaMassOperation I m)=m i j := by
  rw [neutral_majorana_mass_probe,hm j i]
  ring

theorem neutral_majorana_mass_operation_ne_zero (m : I → I → ℂ)
    (hm : ∀ i j,m i j=m j i) (i j : I) (hij : m i j≠0) :
    neutralMajoranaMassOperation I m≠0 := by
  intro hz
  have h := neutral_majorana_symmetric_mass_probe I m hm i j
  rw [hz,map_zero] at h
  exact hij h.symm

theorem neutral_weinberg_operation_ne_zero (κ : I → I → ℂ)
    (hκ : ∀ i j,κ i j=κ j i) (v : ℝ) (hv : v≠0) (i j : I) (hij : κ i j≠0) :
    neutralWeinbergOperation I κ≠0 := by
  have hm : ∀ i j,κ i j*((v^2/2:ℝ):ℂ)=κ j i*((v^2/2:ℝ):ℂ) := by
    intro k l
    rw [hκ k l]
  have hv' : (((v^2/2:ℝ):ℂ))≠0 := by
    exact_mod_cast (div_ne_zero (pow_ne_zero 2 hv) (by norm_num : (2:ℝ)≠0))
  have hn := neutral_majorana_mass_operation_ne_zero I
    (fun k l => κ k l*((v^2/2:ℝ):ℂ)) hm i j (mul_ne_zero hij hv')
  intro hz
  apply hn
  rw [← neutral_weinberg_background_mass,hz,map_zero]

end AASCKleinGordon.StructuralSM.GradedGauge
