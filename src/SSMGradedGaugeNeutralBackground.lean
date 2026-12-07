import SSMGradedGaugeNeutralLaw

/-! Actual specialization of the existing even coordinates at the common
Higgs background. The coefficient identity is derived on field polynomials;
it is not supplied as a matrix-to-field attachment certificate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u
variable (I : Type u) [Fintype I]

def higgsBackgroundAmplitude (v : ℝ) : ℂ := (v / Real.sqrt 2 : ℝ)

def higgsBackgroundProfile (v : ℝ) : ChargedSM.EvenIndex → ℂ
  | .inl a => if a=1 then higgsBackgroundAmplitude v else 0
  | .inr a => if a=1 then higgsBackgroundAmplitude v else 0

def higgsBackgroundEvaluation (v : ℝ) : ChargedSM.EvenPolynomial →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (higgsBackgroundProfile v)

def tensorHiggsBackgroundEvaluation (v : ℝ) : ChargedTensorAlgebra I →ₐ[ℂ]
    ExteriorAlgebra ℂ (OddIndex I →₀ ℂ) :=
  (Algebra.TensorProduct.lid ℂ _).toAlgHom.comp
    (Algebra.TensorProduct.map (higgsBackgroundEvaluation v) (AlgHom.id ℂ _))

omit [Fintype I] in
@[simp] theorem tensor_higgs_background_tmul (v : ℝ)
    (p : ChargedSM.EvenPolynomial) (e : ExteriorAlgebra ℂ (OddIndex I →₀ ℂ)) :
    tensorHiggsBackgroundEvaluation I v (p ⊗ₜ[ℂ] e)=higgsBackgroundEvaluation v p • e := rfl

def originalHiggsBackgroundEvaluation (v : ℝ) : ChargedSM.LawAlgebra I →ₐ[ℂ]
    ExteriorAlgebra ℂ (OddIndex I →₀ ℂ) :=
  (tensorHiggsBackgroundEvaluation I v).comp (chargedTensorEquiv I).toAlgHom

theorem lh_original_background_square (v : ℝ) (i : I) (s : Fin 2) :
    originalHiggsBackgroundEvaluation I v (lhOriginalElement I i s)=
      higgsBackgroundAmplitude v • ChargedPolynomial.odd ℂ (originalLeptonIndex I i 0 s) := by
  change tensorHiggsBackgroundEvaluation I v
    (chargedTensorEquiv I (lhOriginalElement I i s))=_
  rw [lh_original_tensor_square,lh_tensor_literal]
  simp [map_smul,higgsBackgroundEvaluation,higgsBackgroundProfile,
    Fin.sum_univ_succ,ChargedSM.epsilon]

theorem higgs_background_amplitude_square (v : ℝ) :
    higgsBackgroundAmplitude v*higgsBackgroundAmplitude v=(v^2/2 : ℝ) := by
  unfold higgsBackgroundAmplitude
  have hr : (v/Real.sqrt 2)*(v/Real.sqrt 2)=v^2/2 := by
    rw [div_mul_div_comm,← pow_two v,← pow_two (Real.sqrt 2),
      Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  exact_mod_cast hr

def neutralMassPair (i j : I) : ExteriorAlgebra ℂ (OddIndex I →₀ ℂ) :=
  ChargedPolynomial.odd ℂ (originalLeptonIndex I i 0 0)*
      ChargedPolynomial.odd ℂ (originalLeptonIndex I j 0 1) -
    ChargedPolynomial.odd ℂ (originalLeptonIndex I i 0 1)*
      ChargedPolynomial.odd ℂ (originalLeptonIndex I j 0 0)

def neutralMajoranaMassOperation (m : I → I → ℂ) : ExteriorAlgebra ℂ (OddIndex I →₀ ℂ) :=
  (1/2 : ℂ) • ∑ i : I,∑ j : I,m i j • neutralMassPair I i j

theorem neutral_pair_background_square (v : ℝ) (i j : I) :
    originalHiggsBackgroundEvaluation I v (neutralOriginalPair I i j)=
      ((v^2/2 : ℝ) : ℂ) • neutralMassPair I i j := by
  rw [neutralOriginalPair,map_sub,map_mul,map_mul,
    lh_original_background_square,lh_original_background_square,
    lh_original_background_square,lh_original_background_square]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [higgs_background_amplitude_square]
  exact (smul_sub _ _ _).symm

theorem neutral_weinberg_background_mass (v : ℝ) (κ : I → I → ℂ) :
    originalHiggsBackgroundEvaluation I v (neutralWeinbergOperation I κ)=
      neutralMajoranaMassOperation I (fun i j => κ i j*((v^2/2 : ℝ) : ℂ)) := by
  simp only [neutralWeinbergOperation,neutralMajoranaMassOperation,map_smul,map_sum,
    neutral_pair_background_square,smul_smul]

end AASCKleinGordon.StructuralSM.GradedGauge
