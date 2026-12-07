import SSMLocalLawParameters

/-! Actual integer charge/centre/anomaly arithmetic of CSP-S (4), in the
left-handed conjugate-singlet convention. This is the finite local calculation,
not construction of group representations or original source admission. The
family carrier below is arbitrary and does not enter formation of its roots. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.LocalLaw

inductive ChiralSpecies where
  | quarkDoublet | upConjugate | downConjugate | leptonDoublet | chargedConjugate
  deriving DecidableEq, Fintype

open ChiralSpecies

def hypercharge : ChiralSpecies → ℤ
  | .quarkDoublet => 1 | .upConjugate => -4 | .downConjugate => 2
  | .leptonDoublet => -3 | .chargedConjugate => 6

def colorTriality : ChiralSpecies → ℤ
  | .quarkDoublet => 1 | .upConjugate => -1 | .downConjugate => -1
  | .leptonDoublet => 0 | .chargedConjugate => 0

def colorDimension : ChiralSpecies → ℤ
  | .quarkDoublet | .upConjugate | .downConjugate => 3
  | .leptonDoublet | .chargedConjugate => 1

def weakDimension : ChiralSpecies → ℤ
  | .quarkDoublet | .leptonDoublet => 2
  | .upConjugate | .downConjugate | .chargedConjugate => 1

def weakParity : ChiralSpecies → ℤ
  | .quarkDoublet | .leptonDoublet => 1
  | .upConjugate | .downConjugate | .chargedConjugate => 0

def centerWeight (f : ChiralSpecies) : ℤ :=
  2 * colorTriality f + 3 * weakParity f + hypercharge f

theorem each_center_weight_divisible_six (f : ChiralSpecies) : 6 ∣ centerWeight f := by
  cases f <;> norm_num [centerWeight, colorTriality, weakParity, hypercharge]

theorem each_center_weight_descends (n : CentralDivisor) (f : ChiralSpecies) :
    n.value ∣ centerWeight f :=
  dvd_trans n.value_dvd_six (each_center_weight_divisible_six f)

theorem higgs_center_weight_descends (n : CentralDivisor) : n.value ∣ 2*0+3*1+3 := by
  simpa using n.value_dvd_six

def cubicColorContribution (f : ChiralSpecies) : ℤ :=
  weakDimension f * colorTriality f

def colorSquaredChargeContribution (f : ChiralSpecies) : ℤ :=
  if colorTriality f = 0 then 0 else weakDimension f * hypercharge f

def weakSquaredChargeContribution (f : ChiralSpecies) : ℤ :=
  if weakParity f = 0 then 0 else colorDimension f * hypercharge f

def chargeCubeContribution (f : ChiralSpecies) : ℤ :=
  colorDimension f * weakDimension f * hypercharge f ^ 3

def gravitationalChargeContribution (f : ChiralSpecies) : ℤ :=
  colorDimension f * weakDimension f * hypercharge f

def weakDoubletContribution (f : ChiralSpecies) : ℤ :=
  colorDimension f * weakParity f

theorem per_copy_anomaly_and_parity :
    (∑ f : ChiralSpecies, cubicColorContribution f) = 0 ∧
    (∑ f : ChiralSpecies, colorSquaredChargeContribution f) = 0 ∧
    (∑ f : ChiralSpecies, weakSquaredChargeContribution f) = 0 ∧
    (∑ f : ChiralSpecies, chargeCubeContribution f) = 0 ∧
    (∑ f : ChiralSpecies, gravitationalChargeContribution f) = 0 ∧
    (∑ f : ChiralSpecies, weakDoubletContribution f) = 4 := by
  decide

theorem family_sum_of_zero {I : Type*} [Fintype I] (a : ChiralSpecies → ℤ)
    (h : (∑ f : ChiralSpecies, a f) = 0) :
    (∑ _i : I, ∑ f : ChiralSpecies, a f) = 0 := by simp [h]

theorem total_weak_doublets_even {I : Type*} [Fintype I] :
    Even (∑ _i : I, ∑ f : ChiralSpecies, weakDoubletContribution f) := by
  rw [show (∑ f : ChiralSpecies, weakDoubletContribution f) = 4 from
    per_copy_anomaly_and_parity.2.2.2.2.2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ⟨2 * (Fintype.card I : ℤ), by ring⟩

theorem charged_trilinear_charge_sums :
    hypercharge quarkDoublet + 3 + hypercharge upConjugate = 0 ∧
    hypercharge quarkDoublet - 3 + hypercharge downConjugate = 0 ∧
    hypercharge leptonDoublet - 3 + hypercharge chargedConjugate = 0 := by
  decide

/-- Primitive-generation Proposition4.1: the anomaly equations force equal
inventory multiplicities, without selecting the common value or a pairing. -/
theorem shared_multiplicity_from_anomaly_equations (nQ nu nd nL ne : ℤ)
    (colorCubic : 2*nQ-nu-nd=0)
    (colorCharge : nQ-2*nu+nd=0)
    (weakCharge : nQ-nL=0)
    (gravityCharge : nQ-2*nu+nd-nL+ne=0) :
    nQ=nu ∧ nQ=nd ∧ nQ=nL ∧ nQ=ne := by omega

end AASCKleinGordon.StructuralSM.LocalLaw
