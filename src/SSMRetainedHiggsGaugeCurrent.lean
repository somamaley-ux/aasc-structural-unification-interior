import SSMRetainedRadialMetricDensity
import SSMRetainedEHConsumer
import SSMSpecialUnitaryRestriction
import Mathlib.Analysis.Complex.RealDeriv

/-! A concrete bosonic gauge-current operation on the existing Higgs doublet.
The connection coefficient is real and the Higgs integer U(1) charge is three.
The current is derived by an ordinary variation of the covariant kinetic
density at the actual metric operand. This finite-jet construction does not
supply original source admission, a nonabelian Yang--Mills evolution, fermion
kinetics, a Ward identity or quantum occupancy. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AASCKleinGordon.StructuralSM.RetainedSource
open AASCSemanticExhaustion LocalLaw.Higgs
open scoped BigOperators

abbrev HiggsJet := Fin 4 → Doublet
abbrev AbelianConnectionJet := Fin 4 → ℝ

theorem actual_higgs_pure_hypercharge_character (z : unitary ℂ)
    (H : InvariantTrilinears.Doublet) :
    ActualGauge.smHiggs (1,1,z) H = (z : ℂ)^3 • H := by
  change (z : ℂ)^3 • (1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec H = _
  simp

theorem actual_higgs_hypercharge_phase_tangent :
    HasDerivAt (fun t : ℝ => (Complex.exp ((t:ℂ)*Complex.I))^3) (3*Complex.I) 0 := by
  convert ((((hasDerivAt_id (0:ℝ)).ofReal_comp).mul_const Complex.I).cexp).pow 3 using 1
  norm_num

def higgsGaugeDirection (B : AbelianConnectionJet) (H : Doublet) : HiggsJet :=
  fun i => (-(Complex.I * (3 * B i : ℝ)) * H.1,
    -(Complex.I * (3 * B i : ℝ)) * H.2)

def higgsCovariantJet (A : AbelianConnectionJet) (H : Doublet) (dH : HiggsJet) : HiggsJet :=
  fun i => dH i + higgsGaugeDirection A H i

theorem actual_covariant_connection_variation (A B : AbelianConnectionJet)
    (H : Doublet) (dH : HiggsJet) (t : ℝ) (i : Fin 4) :
    higgsCovariantJet (fun j => A j + t * B j) H dH i =
      higgsCovariantJet A H dH i + t • higgsGaugeDirection B H i := by
  apply Prod.ext <;> simp [higgsCovariantJet,higgsGaugeDirection,Complex.real_smul] <;> ring

theorem actual_hermitian_affine_pair (z w u v : Doublet) (t : ℝ) :
    realHermitianPair (z + t • u) (w + t • v) =
      realHermitianPair z w + t * (realHermitianPair u w + realHermitianPair z v) +
        t^2 * realHermitianPair u v := by
  simp [realHermitianPair,Complex.add_re,Complex.add_im]
  ring

def higgsCovariantKinetic (G : NativeRealMatrix) (A : AbelianConnectionJet)
    (H : Doublet) (dH : HiggsJet) : ℝ :=
  ∑ i,∑ j,G⁻¹ i j * realHermitianPair (higgsCovariantJet A H dH i) (higgsCovariantJet A H dH j)

def higgsGaugeLinearKinetic (G : NativeRealMatrix) (A B : AbelianConnectionJet)
    (H : Doublet) (dH : HiggsJet) : ℝ :=
  ∑ i,∑ j,G⁻¹ i j *
    (realHermitianPair (higgsGaugeDirection B H i) (higgsCovariantJet A H dH j) +
     realHermitianPair (higgsCovariantJet A H dH i) (higgsGaugeDirection B H j))

def higgsGaugeQuadraticKinetic (G : NativeRealMatrix) (B : AbelianConnectionJet)
    (H : Doublet) : ℝ :=
  ∑ i,∑ j,G⁻¹ i j * realHermitianPair (higgsGaugeDirection B H i) (higgsGaugeDirection B H j)

theorem actual_covariant_kinetic_polynomial (G : NativeRealMatrix)
    (A B : AbelianConnectionJet) (H : Doublet) (dH : HiggsJet) (t : ℝ) :
    higgsCovariantKinetic G (fun i => A i + t * B i) H dH =
      higgsCovariantKinetic G A H dH + t * higgsGaugeLinearKinetic G A B H dH +
        t^2 * higgsGaugeQuadraticKinetic G B H := by
  unfold higgsCovariantKinetic higgsGaugeLinearKinetic higgsGaugeQuadraticKinetic
  simp_rw [actual_covariant_connection_variation,actual_hermitian_affine_pair]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def higgsGaugeMetricDensity (G : NativeRealMatrix) (lam v : ℝ)
    (A : AbelianConnectionJet) (H : Doublet) (dH : HiggsJet) : ℝ :=
  nativeRealClockVolume G * (-higgsCovariantKinetic G A H dH - potential lam v H)

def higgsGaugeCurrent (G : NativeRealMatrix) (A B : AbelianConnectionJet)
    (H : Doublet) (dH : HiggsJet) : ℝ :=
  -nativeRealClockVolume G * higgsGaugeLinearKinetic G A B H dH

theorem actual_gauge_density_polynomial (G : NativeRealMatrix) (lam v : ℝ)
    (A B : AbelianConnectionJet) (H : Doublet) (dH : HiggsJet) (t : ℝ) :
    higgsGaugeMetricDensity G lam v (fun i => A i + t * B i) H dH =
      higgsGaugeMetricDensity G lam v A H dH + t * higgsGaugeCurrent G A B H dH -
        t^2 * (nativeRealClockVolume G * higgsGaugeQuadraticKinetic G B H) := by
  unfold higgsGaugeMetricDensity higgsGaugeCurrent
  rw [actual_covariant_kinetic_polynomial]
  ring

theorem actual_gauge_current_is_density_variation (G : NativeRealMatrix) (lam v : ℝ)
    (A B : AbelianConnectionJet) (H : Doublet) (dH : HiggsJet) :
    HasDerivAt (fun t => higgsGaugeMetricDensity G lam v (fun i => A i + t * B i) H dH)
      (higgsGaugeCurrent G A B H dH) 0 := by
  simp_rw [actual_gauge_density_polynomial]
  convert ((hasDerivAt_const (0:ℝ) (higgsGaugeMetricDensity G lam v A H dH)).add
    ((hasDerivAt_id (0:ℝ)).mul_const (higgsGaugeCurrent G A B H dH))).sub
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const
        (nativeRealClockVolume G * higgsGaugeQuadraticKinetic G B H)) using 1
  norm_num

def higgsCurrentProbeDirection : AbelianConnectionJet := fun i => if i = 0 then 1 else 0
def higgsCurrentProbeField : Doublet := (0,1)
def higgsCurrentProbeJet : HiggsJet := fun i => if i = 0 then (0,Complex.I) else (0,0)

theorem actual_current_probe_value (G : NativeRealMatrix) :
    higgsGaugeCurrent G 0 higgsCurrentProbeDirection higgsCurrentProbeField higgsCurrentProbeJet =
      6 * nativeRealClockVolume G * G⁻¹ 0 0 := by
  norm_num [higgsGaugeCurrent,higgsGaugeLinearKinetic,higgsCovariantJet,higgsGaugeDirection,
    higgsCurrentProbeDirection,higgsCurrentProbeField,higgsCurrentProbeJet,realHermitianPair,
    Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]
  ring

theorem actual_current_probe_nonzero (G : NativeRealMatrix)
    (volume : nativeRealClockVolume G ≠ 0) (entry : G⁻¹ 0 0 ≠ 0) :
    higgsGaugeCurrent G 0 higgsCurrentProbeDirection higgsCurrentProbeField higgsCurrentProbeJet ≠ 0 := by
  rw [actual_current_probe_value]
  exact mul_ne_zero (mul_ne_zero (by norm_num) volume) entry

end AASCKleinGordon.StructuralSM.RetainedSource
