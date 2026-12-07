import SSMRetainedNeutralBasisAction
import SSMAnonymousNeutralRoot

/-! Conditional architecture-to-actual-source reception. The comparison
architecture is formed upstream of these matrices; its actual full carrier
then indexes the constructed charged/neutral source. The lepton root inventory
is identified with the Gram of that source's ACTUAL charged-lepton tensor.
This intermediate lemma does not supply original physical admission or use a
minimal-architecture certificate as an input to the final Stage5A theorem. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR GenerationPacket AnonymousNeutral SourceQualified.Stabilizer
open Matrix
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable {J : Type} {comparison : ComparisonCochain J PhaseAdditive}

def sourceFromAnonymousArchitecture (model : MinimalArchitecture comparison)
    (μ : {μ : ℝ // 0 < μ}) : NeutralSource a s Ω n (RootCarrier model) :=
  preparedNeutralSource a s Ω n (RootCarrier model) (originalPhases model)
    (originalFamilyBasisOfFive 1) μ

theorem anonymous_source_carrier_card_derived (model : MinimalArchitecture comparison) :
    Fintype.card (RootCarrier model) = 3 := rootCarrier_card model

theorem anonymous_source_carrier_nonempty (model : MinimalArchitecture comparison) :
    Nonempty (RootCarrier model) := by
  apply Fintype.card_pos_iff.mp
  rw [rootCarrier_card]
  norm_num

theorem anonymous_source_native_gate_constructed (model : MinimalArchitecture comparison)
    (μ : {μ : ℝ // 0 < μ}) :
    neutralSourceGate a s Ω n (RootCarrier model) (sourceFromAnonymousArchitecture a s Ω n model μ) :=
  prepared_neutral_source_gate a s Ω n (RootCarrier model) (originalPhases model)
    (originalFamilyBasisOfFive 1) μ

def anonymousActualChargedLeptonGram (model : MinimalArchitecture comparison)
    (μ : {μ : ℝ // 0 < μ}) : Matrix (RootCarrier model) (RootCarrier model) ℂ :=
  fun i j => ∑ k,
    (representedChargedParameters a s Ω n (RootCarrier model)
      (sourceFromAnonymousArchitecture a s Ω n model μ)).chargedLepton i k *
    star ((representedChargedParameters a s Ω n (RootCarrier model)
      (sourceFromAnonymousArchitecture a s Ω n model μ)).chargedLepton j k)

theorem anonymous_actual_charged_lepton_gram (model : MinimalArchitecture comparison)
    (μ : {μ : ℝ // 0 < μ}) :
    anonymousActualChargedLeptonGram a s Ω n model μ = leptonResponse := by
  have he : (representedChargedParameters a s Ω n (RootCarrier model)
      (sourceFromAnonymousArchitecture a s Ω n model μ)).chargedLepton =
      leptonYukawa (I:=RootCarrier model) := by
    simp [representedChargedParameters,sourceFromAnonymousArchitecture,preparedNeutralSource,
      reexpressFamilyArrow,originalFamilyBasisOfFive,OriginalFamilyBasis.familyBasis]
  unfold anonymousActualChargedLeptonGram
  rw [he]
  ext i j
  simpa only [Matrix.mul_apply,Matrix.star_apply] using
    congrFun (congrFun (leptonYukawa_receipt (I:=RootCarrier model)) i) j

theorem anonymous_actual_lepton_inventory_exact (law : LocalLaw.LocalLawParameters)
    (model : MinimalArchitecture comparison) (μ : {μ : ℝ // 0 < μ})
    (P : Matrix (RootCarrier model) (RootCarrier model) ℂ)
    (root : IntrinsicRoot (anonymousActualChargedLeptonGram a s Ω n model μ) P) :
    ∃! i,(nativeRootEquiv model
      (fixedFamilyParameters a s Ω n (RootCarrier model) law
        (sourceFromAnonymousArchitecture a s Ω n model μ)) i).endpoint.projector = P := by
  rw [anonymous_actual_charged_lepton_gram] at root
  exact native_inventory_exact model _ P root

theorem anonymous_same_actual_higgs_mass_receipt (law : LocalLaw.LocalLawParameters)
    (model : MinimalArchitecture comparison) (μ : {μ : ℝ // 0 < μ}) :
    (((law.higgsV : ℂ)^2)/2) • sourceWeinberg a s Ω n (RootCarrier model) law
      (sourceFromAnonymousArchitecture a s Ω n model μ) =
    sourceNeutralMass a s Ω n (RootCarrier model) (sourceFromAnonymousArchitecture a s Ω n model μ) :=
  actual_same_higgs_neutral_mass_receipt a s Ω n (RootCarrier model) law _

end AASCKleinGordon.StructuralSM.RetainedSource
