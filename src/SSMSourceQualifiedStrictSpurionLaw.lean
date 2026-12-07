import SSMSourceQualifiedQuarkSpurionPolynomial

/-! Strict CP is constructed from REAL flavour-blind raw coefficients.
No CP-invariance conclusion/certificate is received. Complex coefficients
remain the separate general law data; no extra phase is discarded. Bounds
refer to formal word degree only, not unproved full SM EFT power counting.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.SpurionPolynomial
open MatrixGram Flavor CPReflection
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev StrictQuarkWordPolynomial := (List Bool) →₀ ℝ

def strictPolynomialToComplex (p : StrictQuarkWordPolynomial) : QuarkWordPolynomial :=
  p.mapRange (fun c : ℝ => (c : ℂ)) (by rfl)

theorem actual_strict_raw_coefficients_are_cp_real (p : StrictQuarkWordPolynomial) (w : List Bool) :
    star (strictPolynomialToComplex p w) = strictPolynomialToComplex p w := by
  simp [strictPolynomialToComplex]

theorem actual_strict_polynomial_support_retained (p : StrictQuarkWordPolynomial) :
    (strictPolynomialToComplex p).support = p.support := by
  ext w
  simp [Finsupp.mem_support_iff,strictPolynomialToComplex]

def strictRawPolynomialLaw (p : StrictQuarkWordPolynomial) (Y : YukawaPair I) : Mat I :=
  quarkPolynomialLaw (strictPolynomialToComplex p) Y

theorem actual_strict_raw_law_covariance (p : StrictQuarkWordPolynomial)
    (g : FlavorGroup I) (Y : YukawaPair I) :
    strictRawPolynomialLaw p (g • Y) = conjugate g.1 (strictRawPolynomialLaw p Y) :=
  actual_one_fixed_polynomial_law_covariance (strictPolynomialToComplex p) g Y

theorem actual_strict_raw_law_cp_square (p : StrictQuarkWordPolynomial) (Y : YukawaPair I) :
    TraceSeparation.entryConj (strictRawPolynomialLaw p Y) =
      strictRawPolynomialLaw p (conjugateQuarkCoefficients Y) :=
  actual_strict_coefficient_cp_square (strictPolynomialToComplex p)
    (actual_strict_raw_coefficients_are_cp_real p) Y

end AASCKleinGordon.StructuralSM.SourceQualified.SpurionPolynomial
