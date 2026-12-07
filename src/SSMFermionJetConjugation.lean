import SSMFermionJetTensorAction

/-! Actual product-reversing h.c. on independent field and derivative
generators. Its covariance follows from the retained physical J proofs;
it neither identifies conjugate generators nor assumes a desired square. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u

def fermionJetConjugateIndex {K : Type u} (sigma : K → K) :
    FermionJetIndex K → FermionJetIndex K := fun k => (sigma k.1,k.2)

theorem fermion_jet_conjugate_index_involutive {K : Type u} (sigma : K → K)
    (hs : Function.Involutive sigma) : Function.Involutive (fermionJetConjugateIndex sigma) := by
  rintro ⟨k,j⟩
  exact congrArg (fun k => (k,j)) (hs k)

theorem fermion_jet_conjugate_insert {K : Type u} (sigma : K → K)
    (j : FermionJetSlot) (x : K →₀ ℂ) :
    conjugateFreeSwap (fermionJetConjugateIndex sigma) (fermionJetInsert ℂ K j x)=
      fermionJetInsert ℂ K j (conjugateFreeSwap sigma x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,conjugate_free_swap_add,hx,hy]
  | single k c => simp [fermionJetConjugateIndex]

theorem fermion_jet_conjugate_free_map {K : Type u} (sigma : K → K)
    (f : (K →₀ ℂ) →ₗ[ℂ] (K →₀ ℂ))
    (hf : ∀ x,conjugateFreeSwap sigma (f x)=f (conjugateFreeSwap sigma x))
    (x : FermionJetIndex K →₀ ℂ) :
    conjugateFreeSwap (fermionJetConjugateIndex sigma) (fermionJetFreeMap ℂ K f x)=
      fermionJetFreeMap ℂ K f (conjugateFreeSwap (fermionJetConjugateIndex sigma) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,conjugate_free_swap_add,hx,hy]
  | single k c =>
    rcases k with ⟨k,j⟩
    simp only [fermion_jet_free_map_single,fermion_jet_conjugate_insert,hf,
      conjugate_free_swap_single,fermionJetConjugateIndex]

theorem fermion_jet_exterior_hc_include {K : Type u} (sigma : K → K)
    (x : ExteriorAlgebra ℂ (K →₀ ℂ)) :
    exteriorHc (fermionJetConjugateIndex sigma) (fermionJetExteriorInclude ℂ K x)=
      fermionJetExteriorInclude ℂ K (exteriorHc sigma x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap c => simp only [AlgHom.commutes,exterior_hc_algebraMap]
  | ι m =>
    simp only [fermionJetExteriorInclude,ExteriorAlgebra.map_apply_ι,exterior_hc_ι,
      fermion_jet_conjugate_insert]
  | mul x y hx hy => simp only [map_mul,exterior_hc_mul,hx,hy]
  | add x y hx hy => simp only [map_add,exterior_hc_add,hx,hy]

variable (I : Type u)

def actualFermionJetTensorHc :
    FermionJetTensorLaw I →ₛₗ[starRingEnd ℂ] FermionJetTensorLaw I :=
  tensorHc evenConjugateIndex (fermionJetConjugateIndex (oddConjugateIndex I))

theorem actual_fermion_jet_tensor_hc_involutive :
    Function.Involutive (actualFermionJetTensorHc I) :=
  tensor_hc_involutive _ _ evenConjugateIndex_involutive
    (fermion_jet_conjugate_index_involutive _ (oddConjugateIndex_involutive I))

theorem actual_fermion_jet_tensor_hc_gauge_commutes [Fintype I]
    (g : ActualGauge.SMGroup) (x : FermionJetTensorLaw I) :
    actualFermionJetTensorHc I (actualFermionJetTensorAction I g x)=
      actualFermionJetTensorAction I g (actualFermionJetTensorHc I x) := by
  classical
  apply tensor_hc_aut_commutes
  · intro y
    exact conjugate_free_dual_commutes physicalEvenRepresentation evenConjugateIndex
      evenConjugateIndex_involutive actual_even_conjugate_profile_commutes g y
  · intro y
    apply fermion_jet_conjugate_free_map
    intro z
    exact conjugate_free_dual_commutes (physicalOddRepresentation I) (oddConjugateIndex I)
      (oddConjugateIndex_involutive I) (actual_odd_conjugate_profile_commutes I) g z

def actualFermionJetHc (x : FermionJetLaw I) : FermionJetLaw I :=
  (fermionJetTensorEquiv I).symm (actualFermionJetTensorHc I (fermionJetTensorEquiv I x))

@[simp] theorem actual_fermion_jet_hc_add (x y : FermionJetLaw I) :
    actualFermionJetHc I (x+y)=actualFermionJetHc I x+actualFermionJetHc I y := by
  simp only [actualFermionJetHc,map_add]

@[simp] theorem actual_fermion_jet_hc_smul (c : ℂ) (x : FermionJetLaw I) :
    actualFermionJetHc I (c • x)=star c • actualFermionJetHc I x := by
  simp only [actualFermionJetHc,map_smulₛₗ]
  rfl

def actualFermionJetHcSemilinear :
    FermionJetLaw I →ₛₗ[starRingEnd ℂ] FermionJetLaw I where
  toFun := actualFermionJetHc I
  map_add' := actual_fermion_jet_hc_add I
  map_smul' := actual_fermion_jet_hc_smul I

@[simp] theorem actual_fermion_jet_hc_zero : actualFermionJetHc I 0=0 :=
  (actualFermionJetHcSemilinear I).map_zero

theorem actual_fermion_jet_hc_sum {K : Type*} (s : Finset K) (f : K → FermionJetLaw I) :
    actualFermionJetHc I (∑ k ∈ s,f k)=∑ k ∈ s,actualFermionJetHc I (f k) :=
  map_sum (actualFermionJetHcSemilinear I) f s

theorem actual_fermion_jet_hc_involutive : Function.Involutive (actualFermionJetHc I) := by
  intro x
  simp only [actualFermionJetHc,AlgEquiv.apply_symm_apply]
  rw [actual_fermion_jet_tensor_hc_involutive I (fermionJetTensorEquiv I x)]
  exact (fermionJetTensorEquiv I).symm_apply_apply x

theorem actual_fermion_jet_hc_mul (x y : FermionJetLaw I) :
    actualFermionJetHc I (x*y)=actualFermionJetHc I y*actualFermionJetHc I x := by
  simp only [actualFermionJetHc,map_mul]
  rw [show actualFermionJetTensorHc I ((fermionJetTensorEquiv I x)*(fermionJetTensorEquiv I y))=
      actualFermionJetTensorHc I (fermionJetTensorEquiv I y)*actualFermionJetTensorHc I (fermionJetTensorEquiv I x)
    from tensor_hc_mul _ _ _ _]
  rw [map_mul]

theorem actual_fermion_jet_hc_coefficient (p : ChargedSM.EvenPolynomial) :
    actualFermionJetHc I (algebraMap ChargedSM.EvenPolynomial (FermionJetLaw I) p)=
      algebraMap ChargedSM.EvenPolynomial (FermionJetLaw I) (polynomialHc evenConjugateIndex p) := by
  apply (fermionJetTensorEquiv I).injective
  simp only [actualFermionJetHc,AlgEquiv.apply_symm_apply]
  change actualFermionJetTensorHc I (exteriorTensorEquiv _ _ (algebraMap _ _ p))=
    exteriorTensorEquiv _ _ (algebraMap _ _ (polynomialHc evenConjugateIndex p))
  rw [exterior_tensor_coefficient,exterior_tensor_coefficient]
  have h1 : exteriorHc (fermionJetConjugateIndex (oddConjugateIndex I))
      (1 : ExteriorAlgebra ℂ (FermionJetIndex (OddIndex I) →₀ ℂ))=1 := by
    simpa using exterior_hc_algebraMap (fermionJetConjugateIndex (oddConjugateIndex I)) 1
  exact congrArg (fun y => polynomialHc evenConjugateIndex p ⊗ₜ[ℂ] y) h1

theorem actual_fermion_jet_hc_odd (k : OddIndex I) (j : FermionJetSlot) :
    actualFermionJetHc I (ChargedPolynomial.odd ChargedSM.EvenPolynomial (k,j))=
      ChargedPolynomial.odd ChargedSM.EvenPolynomial (oddConjugateIndex I k,j) := by
  apply (fermionJetTensorEquiv I).injective
  simp only [actualFermionJetHc,AlgEquiv.apply_symm_apply]
  change actualFermionJetTensorHc I (exteriorTensorEquiv _ _ (ChargedPolynomial.odd _ (k,j)))=
    exteriorTensorEquiv _ _ (ChargedPolynomial.odd _ (oddConjugateIndex I k,j))
  rw [exterior_tensor_odd,exterior_tensor_odd]
  change polynomialHc evenConjugateIndex 1 ⊗ₜ[ℂ]
    exteriorHc (fermionJetConjugateIndex (oddConjugateIndex I)) (ChargedPolynomial.odd ℂ (k,j))=_
  rw [map_one,exterior_hc_odd]
  rfl

theorem actual_fermion_jet_hc_coefficient_smul (p : ChargedSM.EvenPolynomial)
    (x : FermionJetLaw I) :
    actualFermionJetHc I (p • x)=polynomialHc evenConjugateIndex p • actualFermionJetHc I x := by
  rw [Algebra.smul_def,actual_fermion_jet_hc_mul,actual_fermion_jet_hc_coefficient,Algebra.smul_def]
  exact (Algebra.commutes (polynomialHc evenConjugateIndex p) (actualFermionJetHc I x)).symm

theorem actual_fermion_jet_hc_gauge_commutes [Fintype I]
    (g : ActualGauge.SMGroup) (x : FermionJetLaw I) :
    actualFermionJetHc I (actualFermionJetLawAction I g x)=
      actualFermionJetLawAction I g (actualFermionJetHc I x) := by
  apply (fermionJetTensorEquiv I).injective
  simp only [actualFermionJetHc,AlgEquiv.apply_symm_apply,actual_fermion_jet_tensor_action_square]
  exact actual_fermion_jet_tensor_hc_gauge_commutes I g _

theorem fermion_jet_tensor_hc_original_square (x : ChargedTensorAlgebra I) :
    actualFermionJetTensorHc I (fermionJetTensorInclude ChargedSM.EvenPolynomial (OddIndex I) x)=
      fermionJetTensorInclude ChargedSM.EvenPolynomial (OddIndex I) (actualTensorHc I x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p y =>
    change polynomialHc _ p ⊗ₜ[ℂ]
        exteriorHc _ (fermionJetExteriorInclude ℂ (OddIndex I) y)=
      polynomialHc _ p ⊗ₜ[ℂ] fermionJetExteriorInclude ℂ (OddIndex I) (exteriorHc _ y)
    rw [fermion_jet_exterior_hc_include]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem fermion_jet_hc_original_square (x : ChargedSM.LawAlgebra I) :
    actualFermionJetHc I (fermionJetLawInclude I x)=
      fermionJetLawInclude I (actualRetainedHc I x) := by
  apply (fermionJetTensorEquiv I).injective
  simp only [actualFermionJetHc,AlgEquiv.apply_symm_apply]
  change actualFermionJetTensorHc I (exteriorTensorEquiv _ _ (fermionJetExteriorInclude _ _ x))=
    exteriorTensorEquiv _ _ (fermionJetExteriorInclude _ _ (actualRetainedHc I x))
  rw [fermion_jet_tensor_original_square,fermion_jet_tensor_original_square,
    fermion_jet_tensor_hc_original_square]
  exact congrArg (fermionJetTensorInclude ChargedSM.EvenPolynomial (OddIndex I))
    (actual_retained_hc_square I x).symm

end AASCKleinGordon.StructuralSM.GradedGauge
