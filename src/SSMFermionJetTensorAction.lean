import SSMFermionJetFreeAction

/-! Whole actual gauge action on the independent first-jet algebra, with
the conservative original-law square. Constant internal frame action is
distinguished from a spacetime-dependent connection transformation. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u v

variable (R : Type v) [CommRing R] [Algebra ℂ R] (K : Type u)

def fermionJetTensorInclude :
    TensorLaw R K →ₐ[ℂ] TensorLaw R (FermionJetIndex K) :=
  Algebra.TensorProduct.map (AlgHom.id ℂ R) (fermionJetExteriorInclude ℂ K)

theorem fermion_jet_tensor_include_coefficient (r : R) :
    fermionJetTensorInclude R K ((r : R) ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (K →₀ ℂ)))=
      r ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (FermionJetIndex K →₀ ℂ)) := by
  simp [fermionJetTensorInclude]

theorem fermion_jet_tensor_include_odd (k : K) :
    exteriorTensorEquiv R (FermionJetIndex K)
        (fermionJetExteriorInclude R K (ChargedPolynomial.odd R k))=
      fermionJetTensorInclude R K
        (exteriorTensorEquiv R K (ChargedPolynomial.odd R k)) := by
  rw [fermion_jet_include_generator,exterior_tensor_odd,exterior_tensor_odd]
  simp [fermionJetTensorInclude]

theorem fermion_jet_tensor_original_square (x : ExteriorAlgebra R (K →₀ R)) :
    exteriorTensorEquiv R (FermionJetIndex K) (fermionJetExteriorInclude R K x)=
      fermionJetTensorInclude R K (exteriorTensorEquiv R K x) := by
  have hc : ∀ r : R,exteriorTensorEquiv R (FermionJetIndex K)
      (fermionJetExteriorInclude R K (algebraMap R _ r))=
      fermionJetTensorInclude R K (exteriorTensorEquiv R K (algebraMap R _ r)) := by
    intro r
    rw [AlgHom.commutes,exterior_tensor_coefficient,exterior_tensor_coefficient,
      fermion_jet_tensor_include_coefficient]
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact hc r
  | ι m =>
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | single k r =>
      have h : ExteriorAlgebra.ι R (Finsupp.single k r)=
          algebraMap R (ExteriorAlgebra R (K →₀ R)) r*ChargedPolynomial.odd R k := by
        rw [← Algebra.smul_def,ChargedPolynomial.odd,← map_smul]
        congr 1
        simp
      rw [h,map_mul,map_mul,map_mul,map_mul,hc,fermion_jet_tensor_include_odd]
  | mul x y hx hy => simp only [map_mul,hx,hy]
  | add x y hx hy => simp only [map_add,hx,hy]

variable (I : Type u) [Fintype I]

abbrev FermionJetTensorLaw := TensorLaw ChargedSM.EvenPolynomial (FermionJetIndex (OddIndex I))

def fermionJetTensorEquiv : FermionJetLaw I ≃ₐ[ℂ] FermionJetTensorLaw I :=
  (exteriorTensorEquiv ChargedSM.EvenPolynomial (FermionJetIndex (OddIndex I))).restrictScalars ℂ

def actualFermionJetTensorAction :
    ActualGauge.SMGroup →* (FermionJetTensorLaw I ≃ₐ[ℂ] FermionJetTensorLaw I) :=
  wholeAlgebraAction
    (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation)
    (fermionJetFreeRepresentation ℂ (OddIndex I)
      (freeCoordinateDualRepresentation (OddIndex I) (physicalOddRepresentation I)))

def actualFermionJetLawAction :
    ActualGauge.SMGroup →* (FermionJetLaw I ≃ₐ[ℂ] FermionJetLaw I) :=
  transportAlgebraAction (actualFermionJetTensorAction I) (fermionJetTensorEquiv I)

theorem actual_fermion_jet_tensor_action_square
    (g : ActualGauge.SMGroup) (x : FermionJetLaw I) :
    fermionJetTensorEquiv I (actualFermionJetLawAction I g x)=
      actualFermionJetTensorAction I g (fermionJetTensorEquiv I x) :=
  transport_algebra_action_square _ _ g x

omit [Fintype I] in
theorem fermion_jet_exterior_action_square
    (e : (OddIndex I →₀ ℂ) ≃ₗ[ℂ] (OddIndex I →₀ ℂ))
    (x : ExteriorAlgebra ℂ (OddIndex I →₀ ℂ)) :
    exteriorAut (fermionJetFreeEquiv ℂ (OddIndex I) e)
        (fermionJetExteriorInclude ℂ (OddIndex I) x)=
      fermionJetExteriorInclude ℂ (OddIndex I) (exteriorAut e x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap c => simp only [AlgHom.commutes,AlgEquiv.commutes]
  | ι m =>
    simp only [fermionJetExteriorInclude,ExteriorAlgebra.map_apply_ι,exterior_aut_generator,
      fermion_jet_free_equiv_apply,fermion_jet_free_map_insert]
    rfl
  | mul x y hx hy => simp only [map_mul,hx,hy]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem fermion_jet_actual_tensor_include_square
    (g : ActualGauge.SMGroup) (x : ChargedTensorAlgebra I) :
    actualFermionJetTensorAction I g
        (fermionJetTensorInclude ChargedSM.EvenPolynomial (OddIndex I) x)=
      fermionJetTensorInclude ChargedSM.EvenPolynomial (OddIndex I) (actualGradedAction I g x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p y =>
    change polynomialAut _ p ⊗ₜ[ℂ]
        exteriorAut (fermionJetFreeEquiv ℂ (OddIndex I) _) (fermionJetExteriorInclude ℂ (OddIndex I) y)=
      polynomialAut _ p ⊗ₜ[ℂ] fermionJetExteriorInclude ℂ (OddIndex I) (exteriorAut _ y)
    rw [fermion_jet_exterior_action_square]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem fermion_jet_actual_original_law_square
    (g : ActualGauge.SMGroup) (x : ChargedSM.LawAlgebra I) :
    actualFermionJetLawAction I g (fermionJetLawInclude I x)=
      fermionJetLawInclude I (actualRetainedLawAction I g x) := by
  apply (fermionJetTensorEquiv I).injective
  rw [actual_fermion_jet_tensor_action_square]
  change actualFermionJetTensorAction I g
      (exteriorTensorEquiv _ _ (fermionJetExteriorInclude _ _ x))=
    exteriorTensorEquiv _ _ (fermionJetExteriorInclude _ _ (actualRetainedLawAction I g x))
  rw [fermion_jet_tensor_original_square,fermion_jet_tensor_original_square,
    fermion_jet_actual_tensor_include_square]
  exact congrArg (fermionJetTensorInclude ChargedSM.EvenPolynomial (OddIndex I))
    (actual_retained_law_action_square I g x).symm

end AASCKleinGordon.StructuralSM.GradedGauge
