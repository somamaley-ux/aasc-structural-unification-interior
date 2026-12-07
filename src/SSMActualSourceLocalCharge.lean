import SSMActualSourceWeakCP
import SSMActualLawCentralDivisor
import SSMChargeAnomaly

/-! The local charge/anomaly ledger uses the integer weights of the actual
five chiral carrier actions and the same declared central divisor. These are
local finite sums and even-doublet parity, not original standing-charge probes,
a global quantum anomaly theorem, or an unreceived line-operator target. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualLawReception
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open GenerationPacket RetainedSource LocalLaw ActualGauge InvariantTrilinears
open scoped BigOperators
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

theorem actual_chiral_actions_receive_same_charge_weights :
    smQuark=(weighted unweightedQuark (hyperchargeCharacter (hypercharge .quarkDoublet))).comp ambientInclusion ∧
    smUp=(weighted (contragredient.comp colorRepresentation)
      (hyperchargeCharacter (hypercharge .upConjugate))).comp ambientInclusion ∧
    smDown=(weighted (contragredient.comp colorRepresentation)
      (hyperchargeCharacter (hypercharge .downConjugate))).comp ambientInclusion ∧
    smLepton=(weighted weakRepresentation
      (hyperchargeCharacter (hypercharge .leptonDoublet))).comp ambientInclusion ∧
    smCharged=(weighted (trivialRepresentation (G:=Gauge) (V:=ℂ))
      (hyperchargeCharacter (hypercharge .chargedConjugate))).comp ambientInclusion :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

structure LocalChargeReadout where
  colorCubic : ℤ
  colorSquaredCharge : ℤ
  weakSquaredCharge : ℤ
  chargeCube : ℤ
  gravitationalCharge : ℤ
  weakDoublets : ℤ

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def sameSourceLocalChargeReadout (_x : NeutralSource a s Ω n I) : LocalChargeReadout where
  colorCubic := ∑ _i : I,∑ f : ChiralSpecies,cubicColorContribution f
  colorSquaredCharge := ∑ _i : I,∑ f : ChiralSpecies,colorSquaredChargeContribution f
  weakSquaredCharge := ∑ _i : I,∑ f : ChiralSpecies,weakSquaredChargeContribution f
  chargeCube := ∑ _i : I,∑ f : ChiralSpecies,chargeCubeContribution f
  gravitationalCharge := ∑ _i : I,∑ f : ChiralSpecies,gravitationalChargeContribution f
  weakDoublets := ∑ _i : I,∑ f : ChiralSpecies,weakDoubletContribution f

theorem actual_same_source_local_charge_readout (x : NeutralSource a s Ω n I) :
    sameSourceLocalChargeReadout a s Ω n I x =
      ⟨0,0,0,0,0,4*(Fintype.card I : ℤ)⟩ := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := per_copy_anomaly_and_parity
  simp [sameSourceLocalChargeReadout,h1,h2,h3,h4,h5,h6,mul_comm]

theorem actual_same_source_weak_doublets_even (x : NeutralSource a s Ω n I) :
    Even (sameSourceLocalChargeReadout a s Ω n I x).weakDoublets :=
  total_weak_doublets_even

theorem actual_same_declared_divisor_charge_descent (law : LocalLawParameters)
    (f : ChiralSpecies) :
    law.centralDivisor.value ∣ centerWeight f ∧
      law.centralDivisor.value ∣ (2*0+3*1+3 : ℤ) :=
  ⟨each_center_weight_descends law.centralDivisor f,
    higgs_center_weight_descends law.centralDivisor⟩

theorem actual_same_declared_divisor_carrier_and_charge_ledger (law : LocalLawParameters)
    (g : SMGroup) (f : ChiralSpecies) :
    lawQuarkAction law (QuotientGroup.mk g)=smQuark g ∧
    lawUpAction law (QuotientGroup.mk g)=smUp g ∧
    lawDownAction law (QuotientGroup.mk g)=smDown g ∧
    lawLeptonAction law (QuotientGroup.mk g)=smLepton g ∧
    lawChargedAction law (QuotientGroup.mk g)=smCharged g ∧
    lawHiggsAction law (QuotientGroup.mk g)=smHiggs g ∧
    law.centralDivisor.value ∣ centerWeight f := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := declared_global_form_receives_all_actual_carriers law g
  exact ⟨h1,h2,h3,h4,h5,h6,each_center_weight_descends law.centralDivisor f⟩

end AASCKleinGordon.StructuralSM.ActualLawReception
