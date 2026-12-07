import SSMBosonicHiggsKinetic

/-! Bilinear cancellation with independent Higgs and conjugate variables.
No physical-conjugacy restriction, density invariance premise or supplied
connection compatibility certificate is used. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CommonBosonicDensity
open BosonicJet Matrix AASCSemanticExhaustion PhysicalConnection

def barMatrix (M : WeakMatrix) : WeakMatrix := fun i j => star (M i j)

theorem actual_star_mulVec_entrywise (M : WeakMatrix) (H : HiggsValue) :
    star (M.mulVec H) = (barMatrix M).mulVec (star H) := by
  funext a
  change star (∑ b, M a b * H b) = ∑ b, star (M a b) * star (H b)
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [StarMul.star_mul]
  ring

theorem actual_bar_matrix_action (M : WeakMatrix) (Hbar : HiggsValue) :
    (barMatrix M).mulVec Hbar = star (M.mulVec (star Hbar)) := by
  rw [actual_star_mulVec_entrywise, star_star]

theorem actual_independent_pair_preserved (g : ActualGauge.SMGroup)
    (Hbar H : HiggsValue) :
    ((barMatrix (higgsMatrix g)).mulVec Hbar) ⬝ᵥ ((higgsMatrix g).mulVec H) = Hbar ⬝ᵥ H := by
  rw [actual_bar_matrix_action, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← actual_higgs_inverse_is_adjoint,
    actual_higgs_matrix_inverse_left, Matrix.one_mulVec]
  simp only [star_star]

def independentBarJet (B : HiggsConnectionJet) (Hbar : HiggsValue)
    (dHbar : HiggsFirstJet) : HiggsFirstJet :=
  fun mu => dHbar mu + (barMatrix (B mu)).mulVec Hbar

theorem actual_independent_bar_is_conjugate (B : HiggsConnectionJet)
    (Hbar : HiggsValue) (dHbar : HiggsFirstJet) :
    independentBarJet B Hbar dHbar =
      star (covariantHiggsJet B (star Hbar) (fun mu => star (dHbar mu))) := by
  funext mu
  change dHbar mu + (barMatrix (B mu)).mulVec Hbar =
    star (star (dHbar mu) + (B mu).mulVec (star Hbar))
  simp only [star_add, actual_star_mulVec_entrywise, star_star]

theorem actual_independent_bar_first_jet_square (g : ActualGauge.SMGroup)
    (V B : HiggsConnectionJet) (Hbar : HiggsValue) (dHbar : HiggsFirstJet) :
    independentBarJet
      (fun mu => higgsMatrix g * B mu * higgsMatrixInverse g - V mu * higgsMatrixInverse g)
      ((barMatrix (higgsMatrix g)).mulVec Hbar)
      (fun mu => (barMatrix (higgsMatrix g)).mulVec (dHbar mu) +
        (barMatrix (V mu)).mulVec Hbar) =
      fun mu => (barMatrix (higgsMatrix g)).mulVec (independentBarJet B Hbar dHbar mu) := by
  funext mu
  have h := congrArg (fun J : HiggsFirstJet => star (J mu))
    (actual_covariant_higgs_first_jet_square g V B (star Hbar) (fun k => star (dHbar k)))
  simpa only [covariantHiggsJet, star_add, actual_star_mulVec_entrywise, star_star,
    independentBarJet] using h

def independentKinetic (G : NativeRealMatrix) (B : HiggsConnectionJet)
    (Hbar H : HiggsValue) (dHbar dH : HiggsFirstJet) : ℂ :=
  ∑ i, ∑ j, (G⁻¹ i j : ℂ) *
    ((independentBarJet B Hbar dHbar i) ⬝ᵥ (covariantHiggsJet B H dH j))

theorem actual_independent_kinetic_invariant (G : NativeRealMatrix)
    (g : ActualGauge.SMGroup) (V B : HiggsConnectionJet)
    (Hbar H : HiggsValue) (dHbar dH : HiggsFirstJet) :
    independentKinetic G
      (fun mu => higgsMatrix g * B mu * higgsMatrixInverse g - V mu * higgsMatrixInverse g)
      ((barMatrix (higgsMatrix g)).mulVec Hbar) ((higgsMatrix g).mulVec H)
      (fun mu => (barMatrix (higgsMatrix g)).mulVec (dHbar mu) + (barMatrix (V mu)).mulVec Hbar)
      (fun mu => (higgsMatrix g).mulVec (dH mu) + (V mu).mulVec H) =
      independentKinetic G B Hbar H dHbar dH := by
  unfold independentKinetic
  rw [actual_independent_bar_first_jet_square, actual_covariant_higgs_first_jet_square]
  simp only [actual_independent_pair_preserved]

def independentPotential (lam v : ℝ) (Hbar H : HiggsValue) : ℂ :=
  (lam : ℂ) * ((Hbar ⬝ᵥ H) - ((v^2 / 2 : ℝ) : ℂ))^2

theorem actual_independent_potential_invariant (g : ActualGauge.SMGroup)
    (lam v : ℝ) (Hbar H : HiggsValue) :
    independentPotential lam v ((barMatrix (higgsMatrix g)).mulVec Hbar)
      ((higgsMatrix g).mulVec H) = independentPotential lam v Hbar H := by
  unfold independentPotential
  rw [actual_independent_pair_preserved]

def independentDensity (G : NativeRealMatrix) (lam v : ℝ) (B : HiggsConnectionJet)
    (Hbar H : HiggsValue) (dHbar dH : HiggsFirstJet) : ℂ :=
  (nativeRealClockVolume G : ℂ) *
    (-independentKinetic G B Hbar H dHbar dH - independentPotential lam v Hbar H)

theorem actual_independent_density_invariant (G : NativeRealMatrix) (lam v : ℝ)
    (g : ActualGauge.SMGroup) (V B : HiggsConnectionJet)
    (Hbar H : HiggsValue) (dHbar dH : HiggsFirstJet) :
    independentDensity G lam v
      (fun mu => higgsMatrix g * B mu * higgsMatrixInverse g - V mu * higgsMatrixInverse g)
      ((barMatrix (higgsMatrix g)).mulVec Hbar) ((higgsMatrix g).mulVec H)
      (fun mu => (barMatrix (higgsMatrix g)).mulVec (dHbar mu) + (barMatrix (V mu)).mulVec Hbar)
      (fun mu => (higgsMatrix g).mulVec (dH mu) + (V mu).mulVec H) =
      independentDensity G lam v B Hbar H dHbar dH := by
  unfold independentDensity
  rw [actual_independent_kinetic_invariant, actual_independent_potential_invariant]

end AASCKleinGordon.StructuralSM.CommonBosonicDensity
