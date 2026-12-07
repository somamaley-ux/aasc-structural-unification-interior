import SSMFermionJetRowLinear
import SSMFermionJetFirstAlgebra
import SSMFermionJetKinetic

/-! Actual product-reversing h.c. on the triangular whole jet algebra.
The derivative correction carries independent conjugate coordinates and
its h.c. square is derived on the free module and full exterior algebra. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u

theorem fermion_jet_first_conjugate_map {K : Type u} (sigma : K → K)
    (f : (K →₀ ℂ) →ₗ[ℂ] (K →₀ ℂ))
    (c : Fin 4 → (K →₀ ℂ) →ₗ[ℂ] (K →₀ ℂ))
    (hf : ∀ x,conjugateFreeSwap sigma (f x)=f (conjugateFreeSwap sigma x))
    (hc : ∀ mu x,conjugateFreeSwap sigma (c mu x)=c mu (conjugateFreeSwap sigma x))
    (x : FermionJetIndex K →₀ ℂ) :
    conjugateFreeSwap (fermionJetConjugateIndex sigma) (fermionJetFirstMap ℂ K f c x)=
      fermionJetFirstMap ℂ K f c (conjugateFreeSwap (fermionJetConjugateIndex sigma) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,conjugate_free_swap_add,hx,hy]
  | single k r =>
    rcases k with ⟨k,j⟩
    have ins : Finsupp.single (k,j) r=fermionJetInsert ℂ K j (Finsupp.single k r) :=
      (fermion_jet_insert_single ℂ K j k r).symm
    rw [ins,fermion_jet_conjugate_insert]
    cases j with
    | none => simp only [fermion_jet_first_map_value,fermion_jet_conjugate_insert,hf]
    | some mu => simp only [fermion_jet_first_map_derivative,conjugate_free_swap_add,
        fermion_jet_conjugate_insert,hf,hc]

variable (I : Type u) [Fintype I]

def actualFermionRowFirstLawEquiv (g : ActualGauge.SMGroup)
    (C : FermionConnectionOperand I) : FermionJetLaw I ≃ₐ[ℂ] FermionJetLaw I :=
  actualFermionFirstLawEquiv I g (fun mu => fermionOddRowLinear I (C mu))

theorem actual_fermion_row_first_tensor_hc (g : ActualGauge.SMGroup)
    (C : FermionConnectionOperand I) (x : FermionJetTensorLaw I) :
    actualFermionJetTensorHc I
        (actualFermionFirstTensorEquiv I g (fun mu => fermionOddRowLinear I (C mu)) x)=
      actualFermionFirstTensorEquiv I g (fun mu => fermionOddRowLinear I (C mu))
        (actualFermionJetTensorHc I x) := by
  classical
  apply tensor_hc_aut_commutes
  · intro y
    exact conjugate_free_dual_commutes physicalEvenRepresentation evenConjugateIndex
      evenConjugateIndex_involutive actual_even_conjugate_profile_commutes g y
  · intro y
    apply fermion_jet_first_conjugate_map
    · intro z
      exact conjugate_free_dual_commutes (physicalOddRepresentation I) (oddConjugateIndex I)
        (oddConjugateIndex_involutive I) (actual_odd_conjugate_profile_commutes I) g z
    · intro mu z
      exact fermion_odd_row_conjugate_commutes I (C mu) z

-- Reducibility hints only: no new opaque declaration or kernel bypass.
attribute [local irreducible] fermionJetTensorEquiv actualFermionFirstTensorEquiv

theorem actual_fermion_row_first_tensor_square (g : ActualGauge.SMGroup)
    (C : FermionConnectionOperand I) (x : FermionJetLaw I) :
    fermionJetTensorEquiv I (actualFermionRowFirstLawEquiv I g C x)=
      actualFermionFirstTensorEquiv I g (fun mu => fermionOddRowLinear I (C mu))
        (fermionJetTensorEquiv I x) := by
  simp only [actualFermionRowFirstLawEquiv,actualFermionFirstLawEquiv,
    AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply]

theorem actual_fermion_row_first_law_hc (g : ActualGauge.SMGroup)
    (C : FermionConnectionOperand I) (x : FermionJetLaw I) :
    actualFermionJetHc I (actualFermionRowFirstLawEquiv I g C x)=
      actualFermionRowFirstLawEquiv I g C (actualFermionJetHc I x) := by
  apply (fermionJetTensorEquiv I).injective
  simp only [actualFermionJetHc,AlgEquiv.apply_symm_apply,actual_fermion_row_first_tensor_square]
  exact actual_fermion_row_first_tensor_hc I g C _

end AASCKleinGordon.StructuralSM.GradedGauge
