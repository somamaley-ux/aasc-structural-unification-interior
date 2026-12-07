import SSMLocalLawParameters
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Actual bosonic potential and its radial polynomial on the zero-gauge,
zero-fermion, constant-background, canonical-kinetic chart. The amplitude tau
is not time. No quantum preparation, clock history or original source admission
is encoded by this local coefficient calculation. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.LocalLaw.Higgs

abbrev Doublet := ℂ × ℂ

def normSquared (H : Doublet) : ℝ := Complex.normSq H.1 + Complex.normSq H.2
def potential (lam v : ℝ) (H : Doublet) : ℝ := lam * (normSquared H-v^2/2)^2
def background (v : ℝ) : Doublet := (0, ((v / Real.sqrt 2 : ℝ) : ℂ))
def radial (v tau u : ℝ) : Doublet := background (v+tau*u)

theorem sqrt_two_nonzero : Real.sqrt 2 ≠ 0 := by positivity

theorem background_norm (v : ℝ) : normSquared (background v) = v^2/2 := by
  simp only [normSquared, background, Complex.normSq_zero, zero_add,
    Complex.normSq_ofReal]
  rw [← pow_two, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem potential_nonnegative (lam v : ℝ) (hl : 0 ≤ lam) (H : Doublet) :
    0 ≤ potential lam v H := mul_nonneg hl (sq_nonneg _)

theorem background_minimum (lam v : ℝ) : potential lam v (background v) = 0 := by
  simp [potential, background_norm]

theorem background_nonzero (v : ℝ) (hv : 0 < v) : background v ≠ 0 := by
  intro h
  have hh := congrArg Prod.snd h
  change ((v / Real.sqrt 2 : ℝ) : ℂ) = 0 at hh
  have hreal : v / Real.sqrt 2 = 0 := by exact_mod_cast hh
  have : v = 0 := (div_eq_zero_iff).mp hreal |>.resolve_right sqrt_two_nonzero
  linarith

theorem potential_zero_iff (lam v : ℝ) (hl : 0 < lam) (H : Doublet) :
    potential lam v H = 0 ↔ normSquared H = v^2/2 := by
  rw [potential, mul_eq_zero]
  simp [ne_of_gt hl, sub_eq_zero]

theorem radial_potential_exact (lam v tau u : ℝ) :
    potential lam v (radial v tau u) =
      tau^2*(lam*v^2*u^2) + tau^3*(lam*v*u^3) + tau^4*(lam*u^4/4) := by
  rw [potential, radial, background_norm]
  ring

theorem radial_stationary (lam v u : ℝ) :
    HasDerivAt (fun tau : ℝ => potential lam v (radial v tau u)) 0 0 := by
  have h2 := (hasDerivAt_pow 2 (0:ℝ)).mul_const (lam*v^2*u^2)
  have h3 := (hasDerivAt_pow 3 (0:ℝ)).mul_const (lam*v*u^3)
  have h4 := (hasDerivAt_pow 4 (0:ℝ)).mul_const (lam*u^4/4)
  simpa only [radial_potential_exact, Nat.cast_ofNat, pow_succ, pow_zero,
    zero_mul, mul_zero, zero_add, add_zero] using (h2.add h3).add h4

def radialDensity (lam v tau kinetic u : ℝ) : ℝ :=
  -(tau^2*kinetic)/2 - potential lam v (radial v tau u)

def quadraticDensity (lam v kinetic u : ℝ) : ℝ := -kinetic/2-lam*v^2*u^2
def kgQuadraticDensity (mu kinetic u : ℝ) : ℝ := -(kinetic+mu*u^2)/2

theorem radial_density_exact (lam v tau kinetic u : ℝ) :
    radialDensity lam v tau kinetic u =
      tau^2*quadraticDensity lam v kinetic u -
      tau^3*(lam*v*u^3) - tau^4*(lam*u^4/4) := by
  rw [radialDensity, radial_potential_exact, quadraticDensity]
  ring

theorem radial_kg_coefficient (lam v mu kinetic u : ℝ) (h : mu=2*lam*v^2) :
    quadraticDensity lam v kinetic u = kgQuadraticDensity mu kinetic u := by
  rw [h, quadraticDensity, kgQuadraticDensity]
  ring

theorem radial_kg_matching_iff (lam v mu : ℝ) :
    (∀ kinetic u, quadraticDensity lam v kinetic u = kgQuadraticDensity mu kinetic u) ↔
      mu=2*lam*v^2 := by
  constructor
  · intro h
    have hh := h 0 1
    dsimp [quadraticDensity, kgQuadraticDensity] at hh
    nlinarith
  · intro h kinetic u
    exact radial_kg_coefficient lam v mu kinetic u h

end AASCKleinGordon.StructuralSM.LocalLaw.Higgs
