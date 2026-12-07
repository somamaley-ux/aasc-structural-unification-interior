import SSMActualSourceWeakCP
import SSMActualLawCentralDivisor
import SSMRetainedHiggsCurrentReceiver
import SSMRetainedHiggsGaugeCoordinates

/-! The Higgs density/current and its actual quotient reader use the same
NeutralSource metric/Higgs operand. The explicit -6 witness is at the genuinely
prepared zero EH operand only. Potential and current witnesses are not a
replacement for the full original canonical mediation/order source tuple. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualLawReception
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open GenerationPacket AnonymousNeutral RetainedSource RawComparisonReception
open SourceQualified.Stabilizer
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def sameSourceHiggsDensity (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (p : CoordinatePoint) (A : AbelianConnectionJet)
    (H : LocalLaw.Higgs.Doublet) (dH : HiggsJet) : ℝ :=
  higgsGaugeMetricDensity (currentMetric a s Ω n I (neutralToRaw a s Ω n I x) p)
    law.higgsLambda law.higgsV A H dH

def sameSourceHiggsCurrent (x : NeutralSource a s Ω n I) (p : CoordinatePoint)
    (A B : AbelianConnectionJet) (H : LocalLaw.Higgs.Doublet) (dH : HiggsJet) : ℝ :=
  sourceHiggsCurrent a s Ω n I (neutralToRaw a s Ω n I x) p A B H dH

def sameReceiverHiggsCurrent (law : LocalLaw.LocalLawParameters)
    (r : NeutralReceiver a s Ω n I law) (p : CoordinatePoint)
    (A B : AbelianConnectionJet) (H : LocalLaw.Higgs.Doublet) (dH : HiggsJet) : ℝ :=
  receiverHiggsCurrent a s Ω n I law (receiverRaw a s Ω n I law r) p A B H dH

theorem actual_same_source_current_is_density_derivative (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (p : CoordinatePoint)
    (A B : AbelianConnectionJet) (H : LocalLaw.Higgs.Doublet) (dH : HiggsJet) :
    HasDerivAt (fun t => sameSourceHiggsDensity a s Ω n I law x p (fun j => A j+t*B j) H dH)
      (sameSourceHiggsCurrent a s Ω n I x p A B H dH) 0 :=
  actual_gauge_current_is_density_variation _ _ _ _ _ _ _

theorem actual_same_source_current_receiver_square (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (p : CoordinatePoint)
    (A B : AbelianConnectionJet) (H : LocalLaw.Higgs.Doublet) (dH : HiggsJet) :
    sameReceiverHiggsCurrent a s Ω n I law (neutralPresent a s Ω n I law x) p A B H dH =
      sameSourceHiggsCurrent a s Ω n I x p A B H dH := by
  unfold sameReceiverHiggsCurrent sameSourceHiggsCurrent
  rw [actual_neutral_raw_receiver_square,actual_current_receiver_square]

theorem actual_same_source_current_eh_operand (law : LocalLaw.LocalLawParameters)
    (κ Λ : ℝ) (coupling : κ≠0) (i : Fin (n+1))
    (x : NeutralSource a s Ω n I) (p : CoordinatePoint)
    (A B : AbelianConnectionJet) (H : LocalLaw.Higgs.Doublet) (dH : HiggsJet) :
    higgsGaugeCurrent
      (restrictedEHMetric a s Ω (licensedEHResponse a s Ω
        (receiverEH a s Ω n I law κ Λ coupling i
          (receiverRaw a s Ω n I law (neutralPresent a s Ω n I law x)))) p) A B H dH =
      sameSourceHiggsCurrent a s Ω n I x p A B H dH := by
  rw [actual_neutral_raw_receiver_square]
  exact actual_current_uses_same_eh_operand a s Ω n I law κ Λ coupling i
    (neutralToRaw a s Ω n I x) p A B H dH

theorem actual_source_law_higgs_potential_nonnegative (law : LocalLaw.LocalLawParameters)
    (H : LocalLaw.Higgs.Doublet) : 0≤LocalLaw.Higgs.potential law.higgsLambda law.higgsV H :=
  LocalLaw.Higgs.potential_nonnegative _ _ (le_of_lt law.higgsLambda_pos) H

theorem actual_source_law_higgs_background_minimum (law : LocalLaw.LocalLawParameters) :
    LocalLaw.Higgs.potential law.higgsLambda law.higgsV
      (LocalLaw.Higgs.background law.higgsV)=0 :=
  LocalLaw.Higgs.background_minimum _ _

theorem actual_source_law_higgs_background_nonzero (law : LocalLaw.LocalLawParameters) :
    LocalLaw.Higgs.background law.higgsV≠0 :=
  LocalLaw.Higgs.background_nonzero _ law.higgsV_pos

theorem actual_selected_global_form_higgs_background_character (law : LocalLaw.LocalLawParameters)
    (z : unitary ℂ) :
    lawHiggsAction law (QuotientGroup.mk (1,1,z))
      (ActualGauge.higgsCoordinates (LocalLaw.Higgs.background law.higgsV)) =
      ActualGauge.higgsCoordinates ((z : ℂ)^3 • LocalLaw.Higgs.background law.higgsV) := by
  change ActualGauge.smHiggs (1,1,z)
    (ActualGauge.higgsCoordinates (LocalLaw.Higgs.background law.higgsV)) = _
  exact actual_current_higgs_character_coordinate_square z _

theorem actual_same_background_covariant_coordinates (law : LocalLaw.LocalLawParameters)
    (A : AbelianConnectionJet) (dH : HiggsJet) (i : Fin 4) :
    ActualGauge.higgsCoordinates (higgsCovariantJet A (LocalLaw.Higgs.background law.higgsV) dH i) =
      ActualGauge.higgsCoordinates (dH i) -
        (Complex.I * (3 * A i : ℝ)) •
          ActualGauge.higgsCoordinates (LocalLaw.Higgs.background law.higgsV) :=
  actual_current_higgs_covariant_coordinate_square A _ dH i

variable {J : Type}

theorem raw_same_source_higgs_current_value (raw : RawComparisonData J)
    (live : ¬(rawComparison raw).doubled.IsGradient) (μ : {μ : ℝ // 0 < μ})
    (p : CoordinatePoint) :
    sameSourceHiggsCurrent a s Ω n (FormedRoot raw live)
      (sourceFromRawComparison a s Ω n raw live μ) p
      0 higgsCurrentProbeDirection higgsCurrentProbeField higgsCurrentProbeJet = -6 := by
  have metricSame :
      currentMetric a s Ω n (FormedRoot raw live)
        (neutralToRaw a s Ω n (FormedRoot raw live) (sourceFromRawComparison a s Ω n raw live μ)) =
      currentMetric a s Ω n (FormedRoot raw live)
        (preparedRawSource a s Ω n (FormedRoot raw live)
          (chargedParameters (originalPhases (formedArchitecture raw live)))) := rfl
  change higgsGaugeCurrent
    (currentMetric a s Ω n (FormedRoot raw live)
      (neutralToRaw a s Ω n (FormedRoot raw live) (sourceFromRawComparison a s Ω n raw live μ)) p)
    0 higgsCurrentProbeDirection higgsCurrentProbeField higgsCurrentProbeJet = -6
  rw [metricSame]
  exact prepared_actual_current_nonzero_value a s Ω n (FormedRoot raw live)
    (chargedParameters (originalPhases (formedArchitecture raw live))) p

theorem raw_same_source_higgs_current_nonzero (raw : RawComparisonData J)
    (live : ¬(rawComparison raw).doubled.IsGradient) (μ : {μ : ℝ // 0 < μ})
    (p : CoordinatePoint) :
    sameSourceHiggsCurrent a s Ω n (FormedRoot raw live)
      (sourceFromRawComparison a s Ω n raw live μ) p
      0 higgsCurrentProbeDirection higgsCurrentProbeField higgsCurrentProbeJet ≠ 0 := by
  rw [raw_same_source_higgs_current_value]
  norm_num

end AASCKleinGordon.StructuralSM.ActualLawReception
