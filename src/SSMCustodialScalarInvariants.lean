import SSMCustodialScalarAction

/-! Actual invariant scalar norm, old potential and ordinary kinetic pairing.
No covariant/gauge-Higgs or physical-spectrum statement follows from this. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialScalar
open Matrix

theorem phi_det (H : Higgs) : (phi H).det = (LocalLaw.Higgs.normSquared H : ℂ) := by
  simp [phi, Matrix.det_fin_two, LocalLaw.Higgs.normSquared,
    Complex.normSq_eq_conj_mul_self]
  ring

theorem action_normSquared (L R : SU2) (H : Higgs) :
    LocalLaw.Higgs.normSquared (action L R H) = LocalLaw.Higgs.normSquared H := by
  apply Complex.ofReal_injective
  have h := congrArg Matrix.det (action_matrix L R H)
  have hL : L.val.det=1 := L.prop.2
  have hR : R.val.det=1 := R.prop.2
  simpa only [phi_det, Matrix.det_mul,
    Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hL, hR, star_one, one_mul, mul_one] using h

theorem action_old_potential (L R : SU2) (lam v : ℝ) (H : Higgs) :
    LocalLaw.Higgs.potential lam v (action L R H) = LocalLaw.Higgs.potential lam v H := by
  simp only [LocalLaw.Higgs.potential, action_normSquared]

def scalarPair (H K : Higgs) : ℝ := (H.1*star K.1+H.2*star K.2).re

theorem scalarPair_polarization (H K : Higgs) :
    2*scalarPair H K = LocalLaw.Higgs.normSquared (H+K) -
      LocalLaw.Higgs.normSquared H - LocalLaw.Higgs.normSquared K := by
  simp [scalarPair, LocalLaw.Higgs.normSquared, Complex.normSq_add]
  ring

theorem action_scalarPair (L R : SU2) (H K : Higgs) :
    scalarPair (action L R H) (action L R K) = scalarPair H K := by
  have h := scalarPair_polarization (action L R H) (action L R K)
  rw [← action_add, action_normSquared, action_normSquared, action_normSquared] at h
  linarith [scalarPair_polarization H K]

def ordinaryKinetic {ι : Type*} [Fintype ι] (G : ι → ι → ℝ) (dH : ι → Higgs) : ℝ :=
  ∑ i, ∑ j, G i j * scalarPair (dH i) (dH j)

theorem action_ordinaryKinetic {ι : Type*} [Fintype ι]
    (L R : SU2) (G : ι → ι → ℝ) (dH : ι → Higgs) :
    ordinaryKinetic G (fun i => action L R (dH i)) = ordinaryKinetic G dH := by
  simp only [ordinaryKinetic, action_scalarPair]

end AASCKleinGordon.StructuralSM.CustodialScalar
