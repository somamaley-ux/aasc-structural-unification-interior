import SSMFermionJetActualGenerators
import SSMFermionJetRealKinetic

/-! Canonical linear substitution with independent conjugate slots.
The actual representation comparison is proved on the original free
module. Its derivative version is an ordinary matrix operand, with the
conjugate square proved rather than received as a field. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open ActualGauge
universe u
variable (I : Type u) [Fintype I]

def fermionOddRowLinear (M : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) :
    (OddIndex I →₀ ℂ) →ₗ[ℂ] (OddIndex I →₀ ℂ) :=
  Finsupp.linearCombination ℂ (fun k =>
    let a := (fermionCoordinateEquiv I).symm k
    ∑ b,(if a.2.2 then star (M a.1 b) else M a.1 b) •
      Finsupp.single (fermionCoordinateEquiv I (b,a.2.1,a.2.2)) (1:ℂ))

@[simp] theorem fermion_odd_row_field (M : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ)
    (a : FermionInternalIndex I) (s : Fin 2) :
    fermionOddRowLinear I M (Finsupp.single (fermionFieldIndex I (a,s)) 1)=
      ∑ b,M a b • Finsupp.single (fermionFieldIndex I (b,s)) (1:ℂ) := by
  simp [fermionOddRowLinear,fermionFieldIndex]

@[simp] theorem fermion_odd_row_conjugate (M : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ)
    (a : FermionInternalIndex I) (s : Fin 2) :
    fermionOddRowLinear I M (Finsupp.single (fermionConjugateFieldIndex I (a,s)) 1)=
      ∑ b,star (M a b) • Finsupp.single (fermionConjugateFieldIndex I (b,s)) (1:ℂ) := by
  simp [fermionOddRowLinear,fermionConjugateFieldIndex]

theorem actual_fermion_odd_row_linear (g : SMGroup) :
    fermionOddRowLinear I (fermionActualGaugeMatrix I g⁻¹)=
      (freeCoordinateDualRepresentation (OddIndex I) (physicalOddRepresentation I) g).toLinearMap := by
  apply Finsupp.lhom_ext
  intro k r
  have hs : Finsupp.single k r=r • Finsupp.single k (1:ℂ) := by simp
  rw [hs,map_smul,map_smul]
  apply congrArg (fun x => r • x)
  obtain ⟨⟨a,s,b⟩,rfl⟩ := (fermionCoordinateEquiv I).surjective k
  cases b with
  | false =>
    exact (fermion_odd_row_field I _ a s).trans
      (actual_fermion_dual_field_basis I g a s).symm
  | true =>
    exact (fermion_odd_row_conjugate I _ a s).trans
      (actual_fermion_dual_conjugate_basis I g a s).symm

theorem fermion_conjugate_free_sum {K : Type*} (sigma : K → K) {J : Type*}
    (S : Finset J) (f : J → K →₀ ℂ) :
    conjugateFreeSwap sigma (∑ j ∈ S,f j)=∑ j ∈ S,conjugateFreeSwap sigma (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih => simp only [Finset.sum_insert hj,conjugate_free_swap_add,ih]

theorem fermion_odd_row_conjugate_commutes
    (M : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) (x : OddIndex I →₀ ℂ) :
    conjugateFreeSwap (oddConjugateIndex I) (fermionOddRowLinear I M x)=
      fermionOddRowLinear I M (conjugateFreeSwap (oddConjugateIndex I) x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,conjugate_free_swap_add,hx,hy]
  | single k r =>
    have hs : Finsupp.single k r=r • Finsupp.single k (1:ℂ) := by simp
    rw [hs,map_smul,conjugate_free_swap_smul,conjugate_free_swap_smul,map_smul]
    apply congrArg (fun x => star r • x)
    obtain ⟨⟨a,s,b⟩,rfl⟩ := (fermionCoordinateEquiv I).surjective k
    cases b with
    | false =>
      change conjugateFreeSwap _ (fermionOddRowLinear I M (Finsupp.single (fermionFieldIndex I (a,s)) 1))=
        fermionOddRowLinear I M (conjugateFreeSwap (oddConjugateIndex I)
          (Finsupp.single (fermionFieldIndex I (a,s)) 1))
      rw [fermion_odd_row_field,fermion_conjugate_free_sum]
      simp only [conjugate_free_swap_smul,conjugate_free_swap_single,star_one,
        fermion_field_conjugation,fermion_odd_row_conjugate]
    | true =>
      change conjugateFreeSwap _ (fermionOddRowLinear I M (Finsupp.single (fermionConjugateFieldIndex I (a,s)) 1))=
        fermionOddRowLinear I M (conjugateFreeSwap (oddConjugateIndex I)
          (Finsupp.single (fermionConjugateFieldIndex I (a,s)) 1))
      rw [fermion_odd_row_conjugate,fermion_conjugate_free_sum]
      simp only [conjugate_free_swap_smul,conjugate_free_swap_single,star_one,star_star,
        fermion_conjugate_field_conjugation,fermion_odd_row_field]

end AASCKleinGordon.StructuralSM.GradedGauge
