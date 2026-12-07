import SSMSourceQualifiedQuarkSpurionPolynomial
import SSMSourceQualifiedQuarkStabilizer

/-! Pointwise polynomial fitting does not establish a whole MFV law.
For EVERY finite alphabet with a selected actual coordinate, one law has a
constant-polynomial fit at every Yukawa point, yet fails an actual unitary
covariance equation. The coefficient of that pointwise fit depends on the
point. The whole-law constructor instead retains ONE flavour-blind expression.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.SpurionPolynomial
open Matrix MatrixGram FiniteWords Flavor Stabilizer
variable {I : Type*} [Fintype I] [DecidableEq I]

def coordinateOnlyLaw (i : I) (Y : YukawaPair I) : Mat I := Y.up i i • 1

theorem actual_every_point_has_a_polynomial_fit (i : I) (Y : YukawaPair I) :
    ∃ p : QuarkWordPolynomial,quarkPolynomialLaw p Y = coordinateOnlyLaw i Y := by
  refine ⟨Finsupp.single [] (Y.up i i),?_⟩
  simp [quarkPolynomialLaw,coordinateOnlyLaw,word]

def actualFamilyMinusOne : unitary ℂ := ⟨-1,by constructor <;> norm_num⟩

def actualLeftOnlySign : FlavorGroup I := (scalarPhase actualFamilyMinusOne,1,1)

theorem actual_left_only_sign_changes_up (Y : YukawaPair I) :
    ((actualLeftOnlySign (I:=I)) • Y).up = -Y.up := by
  change diagonal (fun _ : I => (-1 : ℂ)) * Y.up * star (1 : Mat I) = -Y.up
  simp only [star_one,mul_one]
  ext i j
  simp [Matrix.diagonal_mul]

theorem actual_pointwise_fitting_does_not_imply_family_covariance (i : I) :
    ∃ g : FlavorGroup I, ∃ Y : YukawaPair I,
      coordinateOnlyLaw i (g • Y) ≠ conjugate g.1 (coordinateOnlyLaw i Y) := by
  let Y : YukawaPair I := ⟨1,0⟩
  refine ⟨actualLeftOnlySign (I:=I),Y,?_⟩
  have fixed : conjugate (actualLeftOnlySign (I:=I)).1 (coordinateOnlyLaw i Y) = coordinateOnlyLaw i Y :=
    scalar_phase_fixes_matrix actualFamilyMinusOne _
  rw [fixed]
  intro h
  have observed := congrArg (fun M : Mat I => M i i) h
  norm_num [coordinateOnlyLaw,actual_left_only_sign_changes_up,Y] at observed

end AASCKleinGordon.StructuralSM.SourceQualified.SpurionPolynomial
