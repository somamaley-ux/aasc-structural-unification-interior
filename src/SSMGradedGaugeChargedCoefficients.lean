import SSMGradedGaugeAlgebraAction

/-! The retained charged coefficients are actual degree-one even polynomials.
This constructs their free-coordinate representatives, without assuming a
coefficient tensor comparison. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open ChargedSM
universe u
variable (I : Type u)

def chargedCoefficientVector (Y : YukawaParameters I) :
    LeftOdd I → RightOdd I → (EvenIndex →₀ ℂ)
  | (.inl (i,c,a,s),false),(.inl (j,d,t),false) =>
      if c=d then (Y.up i j*epsilon s t) •
        (∑ b : Fin 2,epsilon a b • Finsupp.single (.inl b) 1) else 0
  | (.inl (i,c,a,s),false),(.inr (.inl (j,d,t)),false) =>
      if c=d then (Y.down i j*epsilon s t) • Finsupp.single (.inr a) 1 else 0
  | (.inr (i,a,s),false),(.inr (.inr (j,t)),false) =>
      (Y.chargedLepton i j*epsilon s t) • Finsupp.single (.inr a) 1
  | _,_ => 0

theorem charged_coefficient_vector_square (Y : YukawaParameters I) (l : LeftOdd I) (r : RightOdd I) :
    polynomialLinear (chargedCoefficientVector I Y l r)=coefficient I Y l r := by
  classical
  rcases l with ⟨l,b⟩
  rcases r with ⟨r,c⟩
  cases b <;> cases c
  · rcases l with (⟨i,col,a,s⟩|⟨i,a,s⟩)
    · rcases r with (⟨j,d,t⟩|(⟨j,d,t⟩|⟨j,t⟩))
      · by_cases h : col=d <;>
          simp [chargedCoefficientVector,coefficient,h,polynomialLinear,
            alternatingHiggs,higgs,Algebra.smul_def,mul_add,mul_assoc]
      · by_cases h : col=d <;>
          simp [chargedCoefficientVector,coefficient,h,polynomialLinear,
            conjugateHiggs,Algebra.smul_def]
      · simp [chargedCoefficientVector,coefficient,polynomialLinear]
    · rcases r with (⟨j,d,t⟩|(⟨j,d,t⟩|⟨j,t⟩))
      · simp [chargedCoefficientVector,coefficient,polynomialLinear]
      · simp [chargedCoefficientVector,coefficient,polynomialLinear]
      · simp [chargedCoefficientVector,coefficient,polynomialLinear,
          conjugateHiggs,Algebra.smul_def]
  · cases l <;> rcases r with (r|r) <;>
      simp [chargedCoefficientVector,coefficient,polynomialLinear]
  · cases l <;> rcases r with (r|r) <;>
      simp [chargedCoefficientVector,coefficient,polynomialLinear]
  · cases l <;> rcases r with (r|r) <;>
      simp [chargedCoefficientVector,coefficient,polynomialLinear]

end AASCKleinGordon.StructuralSM.GradedGauge
