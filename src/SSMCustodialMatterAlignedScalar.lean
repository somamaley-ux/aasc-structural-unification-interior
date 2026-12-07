import SSMCustodialMatterOddProfile
import SSMGradedGaugeScalarTensor

/-! Actual scalar coefficient identity for the original aligned MIN branch.
The arbitrary tensor Y is not predicted; no rank or nonempty-family premise
is imposed. The whole exterior lift is a separate receiving theorem. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open Matrix CustodialScalar GradedGauge
universe u
variable (I : Type u) [Fintype I]

def alignedMinimalYukawa (Y : I → I → ℂ) : ChargedSM.YukawaParameters I :=
  ⟨Y,Y,0⟩

theorem actual_pair_coefficient_invariant (R : SU2) (H : HiggsProfile) (u d : ℂ)
    (a : Fin 2) :
    actualQuarkPairCoefficient (profileRight R H)
      (conjugateRightMatrix R 0 0*u+conjugateRightMatrix R 0 1*d)
      (conjugateRightMatrix R 1 0*u+conjugateRightMatrix R 1 1*d) a=
        actualQuarkPairCoefficient H u d a := by
  have h := congrFun (actual_aligned_quark_column_cancellation R H ![u,d]) a
  rw [← actual_existing_quark_coefficient_columns H u d] at h
  have hv : (conjugateRightMatrix R).mulVec ![u,d]=
      ![conjugateRightMatrix R 0 0*u+conjugateRightMatrix R 0 1*d,
        conjugateRightMatrix R 1 0*u+conjugateRightMatrix R 1 1*d] := by
    ext k
    fin_cases k <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  rw [hv,← actual_existing_quark_coefficient_columns] at h
  exact h

def alignedQuarkScalar (Y : I → I → ℂ) (H : HiggsProfile)
    (x y : OddIndex I → ℂ) : ℂ :=
  ∑ i : I,∑ j : I,∑ s : Fin 2,∑ t : Fin 2,
    ChargedSM.epsilon s t * Y i j *
      (∑ c : Fin 3,∑ a : Fin 2,x (.inl (.inl (i,c,a,s),false))*
        actualQuarkPairCoefficient H (y (.inr (.inl (j,c,t),false)))
          (y (.inr (.inr (.inl (j,c,t)),false))) a)

theorem actual_aligned_coefficient_factorization (Y : I → I → ℂ)
    (H : HiggsProfile) (x y : OddIndex I → ℂ) :
    chargedComponentFormula I (alignedMinimalYukawa I Y) H x y=
      alignedQuarkScalar I Y H x y := by
  unfold chargedComponentFormula alignedQuarkScalar alignedMinimalYukawa
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  simp only [Pi.zero_apply,zero_mul,actualQuarkPairCoefficient,
    Fin.sum_univ_succ,Fin.sum_univ_zero]
  ring

theorem actual_aligned_scalar_invariant (Y : I → I → ℂ) (R : SU2)
    (H : HiggsProfile) (x y : OddIndex I → ℂ) :
    alignedQuarkScalar I Y (profileRight R H) (oddRight I R x) (oddRight I R y)=
      alignedQuarkScalar I Y H x y := by
  unfold alignedQuarkScalar
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro a _
  simp only [oddRight,oddPairMatrix,Bool.false_eq_true,↓reduceIte]
  rw [actual_pair_coefficient_invariant]

theorem actual_original_aligned_scalar_invariant (Y : I → I → ℂ) (R : SU2)
    (H : HiggsProfile) (x y : OddIndex I → ℂ) :
    chargedComponentFormula I (alignedMinimalYukawa I Y)
      (profileRight R H) (oddRight I R x) (oddRight I R y)=
        chargedComponentFormula I (alignedMinimalYukawa I Y) H x y := by
  rw [actual_aligned_coefficient_factorization,actual_aligned_coefficient_factorization]
  exact actual_aligned_scalar_invariant I Y R H x y

end AASCKleinGordon.StructuralSM.CustodialMatter
