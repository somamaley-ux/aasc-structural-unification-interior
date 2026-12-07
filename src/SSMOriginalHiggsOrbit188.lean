import SSMOriginalChargedProgram185
import SSMOriginalVacuum162Validation
import SSMHiggsBackgroundStabilizer

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASC.SMOriginalHiggsOrbit188
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.SourceOrderMetric AASCKleinGordon.StructuralSM.SourceOrderOriginal
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction
open SSMOriginalReceivingNeutralHistories SSMOriginalReceivingNeutralMetricTask
open AASC.SMOriginalJointLedger159 AASC.SMOriginalLiveOrder160 AASC.SMOriginalFullField161
open AASC.SMOriginalVacuum162
open Matrix
open scoped ComplexConjugate
open AASCKleinGordon.StructuralSM.ActualGauge
open AASCKleinGordon.StructuralSM.InvariantTrilinears

private theorem weak_column_norm (A : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    Complex.normSq (A.val 0 1) + Complex.normSq (A.val 1 1) = 1 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1)
    (Unitary.star_mul_self_of_mem A.prop.1)
  have hc : star (A.val 0 1) * A.val 0 1 + star (A.val 1 1) * A.val 1 1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] using h
  change conj (A.val 0 1) * A.val 0 1 +
    conj (A.val 1 1) * A.val 1 1 = 1 at hc
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self] at hc
  exact_mod_cast hc

private def weakOfColumn (x y : ℂ) (h : Complex.normSq x + Complex.normSq y = 1) :
    Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![star y, x; -star x, y]
  have hc : star x * x + star y * y = 1 := by
    change conj x * x + conj y * y = 1
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast h
  refine ⟨M, Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · have hn : conj x * x + conj y * y = 1 := hc
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | simpa only [mul_comm, add_comm] using hn | ring
  · change M.det = 1
    rw [Matrix.det_fin_two]
    change star y * y - x * (-star x) = 1
    linear_combination hc

theorem positive_higgs_shell_iff_original_orbit (v : ℝ) (hv : 0 < v)
    (X : LocalLaw.Higgs.Doublet) :
    LocalLaw.Higgs.normSquared X = v^2 / 2 ↔
      ∃ g : SMGroup, smHiggs g (realizedHiggsBackground v) = higgsCoordinates X := by
  let r : ℝ := v / Real.sqrt 2
  let c : ℂ := r
  have hr : r ^ 2 = v^2 / 2 := by
    dsimp [r]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hc : Complex.normSq c = v^2 / 2 := by
    change Complex.normSq (r : ℂ) = v^2 / 2
    simpa only [Complex.normSq_ofReal, pow_two] using hr
  have hrpos : 0 < v^2 / 2 := by positivity
  have hn : c ≠ 0 := by
    intro h
    rw [h, Complex.normSq_zero] at hc
    linarith
  constructor
  · intro hs
    have hunit : Complex.normSq (X.1 / c) + Complex.normSq (X.2 / c) = 1 := by
      rw [Complex.normSq_div, Complex.normSq_div, ← add_div]
      change LocalLaw.Higgs.normSquared X / Complex.normSq c = 1
      rw [hs, hc, div_self (ne_of_gt hrpos)]
    let A := weakOfColumn (X.1 / c) (X.2 / c) hunit
    let g : SMGroup := (1, A, 1)
    refine ⟨g, ?_⟩
    rw [realized_background_is_scaled_lower, map_smul]
    change c • (((1 : ℂ)^3) • A.val.mulVec lower) = _
    ext i
    fin_cases i <;>
      simp [A, weakOfColumn, lower, higgsCoordinates, div_eq_mul_inv, hn, mul_left_comm]
  · rintro ⟨g, hg⟩
    rw [realized_background_is_scaled_lower, map_smul] at hg
    let z : ℂ := g.2.2
    change c • ((z^3) • g.2.1.val.mulVec lower) = higgsCoordinates X at hg
    have hz : Complex.normSq z = 1 := by
      have h := Unitary.coe_star_mul_self g.2.2
      change conj z * z = 1 at h
      rw [← Complex.normSq_eq_conj_mul_self] at h
      exact_mod_cast h
    have h0 : c * (z^3 * g.2.1.val 0 1) = X.1 := by
      simpa [lower, higgsCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hg (0 : Fin 2)
    have h1 : c * (z^3 * g.2.1.val 1 1) = X.2 := by
      simpa [lower, higgsCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hg (1 : Fin 2)
    unfold LocalLaw.Higgs.normSquared
    rw [← h0, ← h1]
    simp only [Complex.normSq_mul, map_pow, hz, one_pow, one_mul, hc, ← mul_add,
      weak_column_norm, mul_one]
variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]
  (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
  (J : Opens CoordinatePoint) (H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint))

local notation "initialNeutral" => liveNeutral a s I z F μ J
local notation "reachedNeutral" => AASC.SMOriginalNetworkInterface147.currentNeutral a s ⊤ 1 I
  (fullFinal a s I z F μ J H)

theorem attained_zero_potential_iff_original_orbit (law : LocalLaw.LocalLawParameters)
    (X : LocalLaw.Higgs.Doublet) :
    let f : NeutralHistory a s ⊤ 1 I := ⟨reachedNeutral, []⟩
    actualAnswers a s ⊤ 1 I law f (registeredPotentialQuestion I X) = some (0 : ℝ) ↔
      ∃ g : SMGroup, smHiggs g (realizedHiggsBackground law.higgsV) = higgsCoordinates X := by
  exact ((full_endpoint_radial_contrast a s I z F μ J H law).2.2.2 X).trans
    (positive_higgs_shell_iff_original_orbit law.higgsV law.higgsV_pos X)

theorem attained_background_zero_and_stabilizer (law : LocalLaw.LocalLawParameters) :
    let f : NeutralHistory a s ⊤ 1 I := ⟨reachedNeutral, []⟩
    actualAnswers a s ⊤ 1 I law f
      (registeredPotentialQuestion I (LocalLaw.Higgs.background law.higgsV)) = some (0 : ℝ) ∧
    realizedHiggsBackground law.higgsV ≠ 0 ∧
    ∀ g : SMGroup,
      smHiggs g (realizedHiggsBackground law.higgsV) = realizedHiggsBackground law.higgsV ↔
      g.2.1.val = Matrix.diagonal ![((g.2.2 : ℂ)^3), ((g.2.2 : ℂ)^3)⁻¹] := by
  exact ⟨(full_endpoint_radial_contrast a s I z F μ J H law).1,
    (actual_positive_branch_background_receipt law).2⟩

end AASC.SMOriginalHiggsOrbit188


#check AASC.SMOriginalHiggsOrbit188.positive_higgs_shell_iff_original_orbit
#print axioms AASC.SMOriginalHiggsOrbit188.positive_higgs_shell_iff_original_orbit
#check AASC.SMOriginalHiggsOrbit188.attained_zero_potential_iff_original_orbit
#print axioms AASC.SMOriginalHiggsOrbit188.attained_zero_potential_iff_original_orbit
#check AASC.SMOriginalHiggsOrbit188.attained_background_zero_and_stabilizer
#print axioms AASC.SMOriginalHiggsOrbit188.attained_background_zero_and_stabilizer
