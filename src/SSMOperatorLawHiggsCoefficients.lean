import SSMOperatorLawInclusion

/-! The literal charged coefficients are linear combinations of the SAME
independent H/Hbar coordinates.  This is derived from their finite formula,
including all zero branches, not supplied as a degree certificate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorLaw
open GradedGauge
universe u

def linearHiggsSpan : Submodule ℂ ChargedSM.EvenPolynomial :=
  Submodule.span ℂ (Set.range (MvPolynomial.X : ChargedSM.EvenIndex → _))

theorem higgs_coordinate_mem (k : ChargedSM.EvenIndex) :
    MvPolynomial.X k ∈ linearHiggsSpan :=
  Submodule.subset_span ⟨k, rfl⟩

theorem higgs_C_mul_mem (c : ℂ) (p : ChargedSM.EvenPolynomial)
    (hp : p ∈ linearHiggsSpan) : MvPolynomial.C c * p ∈ linearHiggsSpan := by
  simpa only [MvPolynomial.smul_eq_C_mul] using linearHiggsSpan.smul_mem c hp

theorem alternating_higgs_mem (a : Fin 2) :
    ChargedSM.alternatingHiggs a ∈ linearHiggsSpan := by
  unfold ChargedSM.alternatingHiggs
  apply Submodule.sum_mem
  intro b _
  exact higgs_C_mul_mem _ _ (higgs_coordinate_mem (.inl b))

theorem actual_charged_coefficient_linear (I : Type u) [Fintype I]
    (Y : ChargedSM.YukawaParameters I) (l : ChargedSM.LeftOdd I)
    (r : ChargedSM.RightOdd I) : ChargedSM.coefficient I Y l r ∈ linearHiggsSpan := by
  rcases l with ⟨⟨i,c,a,s⟩ | ⟨i,a,s⟩, b⟩ <;>
    rcases r with ⟨⟨j,d,t⟩ | ⟨j,d,t⟩ | ⟨j,t⟩, e⟩ <;>
    cases b <;> cases e <;> simp only [ChargedSM.coefficient]
  all_goals try split_ifs
  all_goals first
    | exact Submodule.zero_mem _
    | exact higgs_C_mul_mem _ _ (alternating_higgs_mem _)
    | exact higgs_C_mul_mem _ _ (higgs_coordinate_mem (.inr _))

theorem polynomial_hc_preserves_linear_higgs (p : ChargedSM.EvenPolynomial)
    (hp : p ∈ linearHiggsSpan) :
    polynomialHc evenConjugateIndex p ∈ linearHiggsSpan := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k,rfl⟩
    rw [polynomial_hc_X]
    exact higgs_coordinate_mem _
  | zero => simpa only [map_zero] using (Submodule.zero_mem linearHiggsSpan)
  | add x y _ _ hx hy => simpa only [map_add] using linearHiggsSpan.add_mem hx hy
  | smul c x _ hx =>
    rw [polynomial_hc_smul]
    exact linearHiggsSpan.smul_mem _ hx

end AASCKleinGordon.StructuralSM.OperatorLaw
