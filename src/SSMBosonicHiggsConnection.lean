import SSMPhysicalFormedConnectionImage

/-! Actual Higgs representation, its derivative, and the weighted fundamental
connection image. The charge is the original integer three. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.BosonicJet
open Matrix ActualGauge AASCSemanticExhaustion
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage

def higgsMatrix (g : SMGroup) : WeakMatrix := ((g.2.2 : ℂ) ^ (3 : ℤ)) • g.2.1.val
def higgsMatrixInverse (g : SMGroup) : WeakMatrix :=
  star ((g.2.2 : ℂ) ^ (3 : ℤ)) • g.2.1.valᴴ
def higgsMatrixVelocity (g : SMGroup) (dW : WeakMatrix) (dz : ℂ) : WeakMatrix :=
  characterVelocity 3 (g.2.2 : ℂ) dz • g.2.1.val + ((g.2.2 : ℂ) ^ (3 : ℤ)) • dW

theorem actual_higgs_matrix_representation (g : SMGroup) (H : Fin 2 → ℂ) :
    (higgsMatrix g).mulVec H = ActualGauge.smHiggs g H := by
  change (((g.2.2 : ℂ) ^ (3 : ℤ)) • g.2.1.val).mulVec H = _
  change _ = (g.2.2 : ℂ)^3 • (specialLinearAction 2 g.2.1 H)
  rw [actual_weak_matrix_action]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    zpow_ofNat]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem actual_higgs_matrix_inverse_left (g : SMGroup) :
    higgsMatrixInverse g * higgsMatrix g = 1 := by
  have hw : g.2.1.valᴴ * g.2.1.val = 1 :=
    Unitary.coe_star_mul_self (specialToUnitary 2 g.2.1)
  simp only [higgsMatrixInverse, higgsMatrix, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hw]
  rw [character_right_unitary, one_smul]

theorem actual_higgs_matrix_inverse_right (g : SMGroup) :
    higgsMatrix g * higgsMatrixInverse g = 1 := by
  have hw : g.2.1.val * g.2.1.valᴴ = 1 :=
    Unitary.coe_mul_star_self (specialToUnitary 2 g.2.1)
  simp only [higgsMatrixInverse, higgsMatrix, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hw]
  rw [character_left_unitary, one_smul]

theorem actual_higgs_inverse_is_adjoint (g : SMGroup) :
    higgsMatrixInverse g = (higgsMatrix g)ᴴ := by
  simp [higgsMatrixInverse, higgsMatrix]

theorem actual_higgs_matrix_curve_derivative (g : ℝ → SMGroup) (t : ℝ)
    (dW : WeakMatrix) (dz : ℂ)
    (hW : ∀ i k, HasDerivAt (fun u => (g u).2.1.val i k) (dW i k) t)
    (hz : HasDerivAt (fun u => ((g u).2.2 : ℂ)) dz t) (i k : Fin 2) :
    HasDerivAt (fun u => higgsMatrix (g u) i k)
      (higgsMatrixVelocity (g t) dW dz i k) t := by
  exact (actual_unitary_curve_character_derivative (fun u => (g u).2.2) dz t hz 3).mul (hW i k)

def formedHiggsVelocity (p : CoordinatePoint) (g : GlobalPhysicalGaugeFunction)
    (j : Fin 4) : WeakMatrix :=
  higgsMatrixVelocity (g.value p)
    (fderiv ℝ (weakFunction g.value) p (originalCoordinateDirection j))
    (fderiv ℝ (abelianFunction g.value) p (originalCoordinateDirection j))

theorem actual_smooth_higgs_entry_derivative (p : CoordinatePoint)
    (g : GlobalPhysicalGaugeFunction) (j : Fin 4) (i k : Fin 2) :
    HasDerivAt (fun t => higgsMatrix
      (g.value (actualGaugeCoordinateLine p (originalCoordinateDirection j) t)) i k)
      (formedHiggsVelocity p g j i k) 0 := by
  have h := actual_higgs_matrix_curve_derivative
    (fun t => g.value (actualGaugeCoordinateLine p (originalCoordinateDirection j) t)) 0
    (fderiv ℝ (weakFunction g.value) p (originalCoordinateDirection j))
    (fderiv ℝ (abelianFunction g.value) p (originalCoordinateDirection j))
    (actual_smooth_weak_entry_line p (originalCoordinateDirection j) (g.at p))
    (actual_smooth_phase_entry_line p (originalCoordinateDirection j) (g.at p)) i k
  simpa only [actualGaugeCoordinateLine, zero_smul, add_zero] using h

def rawHiggsConnection (Bw : WeakMatrix) (b : ℂ) : WeakMatrix :=
  Bw + ((3 : ℂ) * b) • (1 : WeakMatrix)

theorem actual_raw_higgs_connection_image (g : SMGroup) (Bw dW : WeakMatrix) (b dz : ℂ) :
    rawHiggsConnection (rawWeakUpdate g Bw dW) (rawPhaseUpdate g b dz) =
      higgsMatrix g * rawHiggsConnection Bw b * higgsMatrixInverse g -
        higgsMatrixVelocity g dW dz * higgsMatrixInverse g := by
  exact weighted_fundamental_connection_image g.2.2 3 (specialToUnitary 2 g.2.1) Bw dW b dz

def formedRawHiggsConnection (p : CoordinatePoint) (A : FormedConnectionAt p)
    (j : Fin 4) : WeakMatrix := rawHiggsConnection (A.weak j p) (A.abelian j p)

theorem actual_formed_raw_higgs_connection_image (p : CoordinatePoint)
    (A : FormedConnectionAt p) (g : GlobalPhysicalGaugeFunction) (j : Fin 4) :
    formedRawHiggsConnection p (transformedFormedConnection p A g) j =
      higgsMatrix (g.value p) * formedRawHiggsConnection p A j * higgsMatrixInverse (g.value p) -
        formedHiggsVelocity p g j * higgsMatrixInverse (g.value p) := by
  unfold formedRawHiggsConnection formedHiggsVelocity
  rw [actual_formed_weak_value_update, actual_formed_phase_value_update]
  exact actual_raw_higgs_connection_image _ _ _ _ _

def physicalHiggsConnection (p : CoordinatePoint) (A : FormedConnectionAt p)
    (j : Fin 4) : WeakMatrix := Complex.I • formedRawHiggsConnection p A j

theorem actual_higgs_D_equals_d_minus_iA (p : CoordinatePoint) (A : FormedConnectionAt p)
    (j : Fin 4) (H dH : Fin 2 → ℂ) :
    dH + (formedRawHiggsConnection p A j).mulVec H =
      dH + ((-Complex.I) • physicalHiggsConnection p A j).mulVec H := by
  simp [physicalHiggsConnection, smul_smul]

end AASCKleinGordon.StructuralSM.BosonicJet
