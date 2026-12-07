import SSMBosonicHiggsConnection
import SSMRetainedHiggsGaugeCurrent

/-! Pointwise complete weak/U(1) Higgs covariant kinetic and its actual
connection-direction derivative. No source admission or PDE is received. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.BosonicJet
open Matrix AASCSemanticExhaustion
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.RetainedSource

abbrev HiggsValue := Fin 2 → ℂ
abbrev HiggsFirstJet := Fin 4 → HiggsValue
abbrev HiggsConnectionJet := Fin 4 → WeakMatrix

def higgsPair (H K : HiggsValue) : ℝ := (star H ⬝ᵥ K).re

theorem higgs_pair_old_doublet (H K : HiggsValue) :
    higgsPair H K = realHermitianPair (H 0,H 1) (K 0,K 1) := by
  simp [higgsPair, dotProduct, Fin.sum_univ_succ, realHermitianPair,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem higgs_pair_preserved (g : ActualGauge.SMGroup) (H K : HiggsValue) :
    higgsPair ((higgsMatrix g).mulVec H) ((higgsMatrix g).mulVec K) = higgsPair H K := by
  unfold higgsPair
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← actual_higgs_inverse_is_adjoint, actual_higgs_matrix_inverse_left, Matrix.one_mulVec]

def covariantHiggsJet (B : HiggsConnectionJet) (H : HiggsValue)
    (dH : HiggsFirstJet) : HiggsFirstJet := fun mu => dH mu + (B mu).mulVec H

theorem actual_covariant_higgs_first_jet_square (g : ActualGauge.SMGroup)
    (V B : HiggsConnectionJet) (H : HiggsValue) (dH : HiggsFirstJet) :
    covariantHiggsJet
      (fun mu => higgsMatrix g * B mu * higgsMatrixInverse g - V mu * higgsMatrixInverse g)
      ((higgsMatrix g).mulVec H)
      (fun mu => (higgsMatrix g).mulVec (dH mu) + (V mu).mulVec H) =
      fun mu => (higgsMatrix g).mulVec (covariantHiggsJet B H dH mu) := by
  funext mu
  change (higgsMatrix g).mulVec (dH mu) + (V mu).mulVec H +
      (higgsMatrix g * B mu * higgsMatrixInverse g - V mu * higgsMatrixInverse g).mulVec
        ((higgsMatrix g).mulVec H) =
    (higgsMatrix g).mulVec (dH mu + (B mu).mulVec H)
  rw [Matrix.sub_mulVec]
  simp only [Matrix.mulVec_mulVec, mul_assoc, actual_higgs_matrix_inverse_left,
    mul_one, Matrix.mulVec_add]
  abel

def fullHiggsKinetic (G : NativeRealMatrix) (B : HiggsConnectionJet)
    (H : HiggsValue) (dH : HiggsFirstJet) : ℝ :=
  ∑ i, ∑ j, G⁻¹ i j * higgsPair (covariantHiggsJet B H dH i) (covariantHiggsJet B H dH j)

theorem actual_full_higgs_kinetic_invariant (G : NativeRealMatrix)
    (g : ActualGauge.SMGroup) (V B : HiggsConnectionJet) (H : HiggsValue) (dH : HiggsFirstJet) :
    fullHiggsKinetic G
      (fun mu => higgsMatrix g * B mu * higgsMatrixInverse g - V mu * higgsMatrixInverse g)
      ((higgsMatrix g).mulVec H)
      (fun mu => (higgsMatrix g).mulVec (dH mu) + (V mu).mulVec H) =
      fullHiggsKinetic G B H dH := by
  unfold fullHiggsKinetic
  rw [actual_covariant_higgs_first_jet_square]
  simp only [higgs_pair_preserved]

theorem actual_higgs_pair_affine (H K U V : HiggsValue) (t : ℝ) :
    higgsPair (H+t•U) (K+t•V) = higgsPair H K +
      t*(higgsPair U K + higgsPair H V) + t^2*higgsPair U V := by
  simp only [higgs_pair_old_doublet]
  exact actual_hermitian_affine_pair (H 0,H 1) (K 0,K 1) (U 0,U 1) (V 0,V 1) t

theorem actual_full_higgs_connection_line (B C : HiggsConnectionJet)
    (H : HiggsValue) (dH : HiggsFirstJet) (t : ℝ) (mu : Fin 4) :
    covariantHiggsJet (fun i => B i+t•C i) H dH mu =
      covariantHiggsJet B H dH mu + t • (C mu).mulVec H := by
  simp only [covariantHiggsJet, Matrix.add_mulVec, Matrix.smul_mulVec]
  abel

def fullHiggsLinearKinetic (G : NativeRealMatrix) (B C : HiggsConnectionJet)
    (H : HiggsValue) (dH : HiggsFirstJet) : ℝ :=
  ∑ i, ∑ j, G⁻¹ i j *
    (higgsPair ((C i).mulVec H) (covariantHiggsJet B H dH j) +
      higgsPair (covariantHiggsJet B H dH i) ((C j).mulVec H))

def fullHiggsQuadraticKinetic (G : NativeRealMatrix) (C : HiggsConnectionJet)
    (H : HiggsValue) : ℝ :=
  ∑ i, ∑ j, G⁻¹ i j * higgsPair ((C i).mulVec H) ((C j).mulVec H)

theorem actual_full_higgs_kinetic_polynomial (G : NativeRealMatrix)
    (B C : HiggsConnectionJet) (H : HiggsValue) (dH : HiggsFirstJet) (t : ℝ) :
    fullHiggsKinetic G (fun i => B i+t•C i) H dH =
      fullHiggsKinetic G B H dH + t*fullHiggsLinearKinetic G B C H dH +
        t^2*fullHiggsQuadraticKinetic G C H := by
  unfold fullHiggsKinetic fullHiggsLinearKinetic fullHiggsQuadraticKinetic
  simp_rw [actual_full_higgs_connection_line, actual_higgs_pair_affine]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def fullHiggsDensity (G : NativeRealMatrix) (lam v : ℝ) (B : HiggsConnectionJet)
    (H : HiggsValue) (dH : HiggsFirstJet) : ℝ :=
  nativeRealClockVolume G * (-fullHiggsKinetic G B H dH - LocalLaw.Higgs.potential lam v (H 0,H 1))

theorem higgs_pair_self_is_old_norm (H : HiggsValue) :
    higgsPair H H = LocalLaw.Higgs.normSquared (H 0,H 1) := by
  rw [higgs_pair_old_doublet]
  simp only [realHermitianPair, LocalLaw.Higgs.normSquared, Complex.normSq_apply]
  ring

theorem actual_same_higgs_potential_invariant (g : ActualGauge.SMGroup)
    (lam v : ℝ) (H : HiggsValue) :
    LocalLaw.Higgs.potential lam v (((higgsMatrix g).mulVec H) 0,((higgsMatrix g).mulVec H) 1) =
      LocalLaw.Higgs.potential lam v (H 0,H 1) := by
  unfold LocalLaw.Higgs.potential
  rw [← higgs_pair_self_is_old_norm, ← higgs_pair_self_is_old_norm, higgs_pair_preserved]

theorem actual_full_higgs_density_invariant (G : NativeRealMatrix) (lam v : ℝ)
    (g : ActualGauge.SMGroup) (V B : HiggsConnectionJet) (H : HiggsValue) (dH : HiggsFirstJet) :
    fullHiggsDensity G lam v
      (fun mu => higgsMatrix g * B mu * higgsMatrixInverse g - V mu * higgsMatrixInverse g)
      ((higgsMatrix g).mulVec H)
      (fun mu => (higgsMatrix g).mulVec (dH mu) + (V mu).mulVec H) =
      fullHiggsDensity G lam v B H dH := by
  unfold fullHiggsDensity
  rw [actual_full_higgs_kinetic_invariant, actual_same_higgs_potential_invariant]

def fullHiggsCurrent (G : NativeRealMatrix) (B C : HiggsConnectionJet)
    (H : HiggsValue) (dH : HiggsFirstJet) : ℝ :=
  -nativeRealClockVolume G * fullHiggsLinearKinetic G B C H dH

theorem actual_full_higgs_current_invariant (G : NativeRealMatrix)
    (g : ActualGauge.SMGroup) (V B C : HiggsConnectionJet) (H : HiggsValue) (dH : HiggsFirstJet) :
    fullHiggsCurrent G
      (fun mu => higgsMatrix g * B mu * higgsMatrixInverse g - V mu * higgsMatrixInverse g)
      (fun mu => higgsMatrix g * C mu * higgsMatrixInverse g)
      ((higgsMatrix g).mulVec H)
      (fun mu => (higgsMatrix g).mulVec (dH mu) + (V mu).mulVec H) =
      fullHiggsCurrent G B C H dH := by
  have hc (mu : Fin 4) :
      (higgsMatrix g * C mu * higgsMatrixInverse g).mulVec ((higgsMatrix g).mulVec H) =
        (higgsMatrix g).mulVec ((C mu).mulVec H) := by
    simp only [Matrix.mulVec_mulVec, mul_assoc, actual_higgs_matrix_inverse_left, mul_one]
  unfold fullHiggsCurrent fullHiggsLinearKinetic
  rw [actual_covariant_higgs_first_jet_square]
  simp only [hc, higgs_pair_preserved]

theorem actual_full_higgs_density_polynomial (G : NativeRealMatrix) (lam v : ℝ)
    (B C : HiggsConnectionJet) (H : HiggsValue) (dH : HiggsFirstJet) (t : ℝ) :
    fullHiggsDensity G lam v (fun i => B i+t•C i) H dH =
      fullHiggsDensity G lam v B H dH + t*fullHiggsCurrent G B C H dH -
        t^2*(nativeRealClockVolume G*fullHiggsQuadraticKinetic G C H) := by
  unfold fullHiggsDensity fullHiggsCurrent
  rw [actual_full_higgs_kinetic_polynomial]
  ring

theorem actual_full_higgs_current_is_derivative (G : NativeRealMatrix) (lam v : ℝ)
    (B C : HiggsConnectionJet) (H : HiggsValue) (dH : HiggsFirstJet) :
    HasDerivAt (fun t : ℝ => fullHiggsDensity G lam v (fun i => B i+t•C i) H dH)
      (fullHiggsCurrent G B C H dH) 0 := by
  simp_rw [actual_full_higgs_density_polynomial]
  convert ((hasDerivAt_const (0:ℝ) (fullHiggsDensity G lam v B H dH)).add
    ((hasDerivAt_id (0:ℝ)).mul_const (fullHiggsCurrent G B C H dH))).sub
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const
        (nativeRealClockVolume G*fullHiggsQuadraticKinetic G C H)) using 1
  norm_num

def originalAbelianHiggsConnection (A : AbelianConnectionJet) : HiggsConnectionJet :=
  fun mu => rawHiggsConnection 0 (-Complex.I * (A mu : ℂ))

theorem actual_same_old_abelian_covariant_jet (A : AbelianConnectionJet)
    (H : HiggsValue) (dH : HiggsFirstJet) (mu : Fin 4) :
    (covariantHiggsJet (originalAbelianHiggsConnection A) H dH mu 0,
      covariantHiggsJet (originalAbelianHiggsConnection A) H dH mu 1) =
      higgsCovariantJet A (H 0,H 1) (fun i => (dH i 0,dH i 1)) mu := by
  have hb : originalAbelianHiggsConnection A mu =
      (-(Complex.I * (3 * A mu : ℝ))) • (1 : WeakMatrix) := by
    unfold originalAbelianHiggsConnection rawHiggsConnection
    rw [zero_add]
    apply congrArg (fun z : ℂ => z • (1 : WeakMatrix))
    push_cast
    ring
  simp only [covariantHiggsJet, hb, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply]
  rfl

theorem actual_full_kinetic_restricts_same_old_abelian (G : NativeRealMatrix)
    (A : AbelianConnectionJet) (H : HiggsValue) (dH : HiggsFirstJet) :
    fullHiggsKinetic G (originalAbelianHiggsConnection A) H dH =
      higgsCovariantKinetic G A (H 0,H 1) (fun i => (dH i 0,dH i 1)) := by
  unfold fullHiggsKinetic higgsCovariantKinetic
  simp_rw [higgs_pair_old_doublet, actual_same_old_abelian_covariant_jet]

theorem actual_full_density_restricts_same_old_abelian (G : NativeRealMatrix) (lam v : ℝ)
    (A : AbelianConnectionJet) (H : HiggsValue) (dH : HiggsFirstJet) :
    fullHiggsDensity G lam v (originalAbelianHiggsConnection A) H dH =
      higgsGaugeMetricDensity G lam v A (H 0,H 1) (fun i => (dH i 0,dH i 1)) := by
  unfold fullHiggsDensity higgsGaugeMetricDensity
  rw [actual_full_kinetic_restricts_same_old_abelian]

end AASCKleinGordon.StructuralSM.BosonicJet
