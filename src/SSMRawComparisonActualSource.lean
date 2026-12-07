import SSMRetainedAnonymousSource

/-! Source-forward formation from raw neutral comparison duties. No minimal
architecture, finite alphabet, cardinality, matrix inventory, or physical source
admission is an input. Non-gradient doubled holonomy is an explicit upstream
comparison duty. The actual source gate below is the bounded raw gate only.
All mass and Higgs parameters remain declared operands, not predictions. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RawComparisonReception

open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open GenerationPacket AnonymousNeutral RetainedSource Matrix

attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

/-- Independently stated neutral comparison operands and elementary laws. -/
structure RawComparisonData (J : Type) where
  value : J → J → PhaseAdditive
  diagonal : ∀ i, value i i = 0
  reversal : ∀ i j, value i j = -value j i

variable {J : Type}

def rawComparison (raw : RawComparisonData J) : ComparisonCochain J PhaseAdditive where
  value := raw.value
  diagonal := raw.diagonal
  reverse := raw.reversal

/-- This is a raw holonomy test, before constructing any matrix or root type. -/
def RawDoubledHolonomy (raw : RawComparisonData J) (i j k : J) : PhaseAdditive :=
  (raw.value i j + raw.value j k + raw.value k i) +
    (raw.value i j + raw.value j k + raw.value k i)

theorem raw_doubled_holonomy_receipt (raw : RawComparisonData J) (i j k : J) :
    (rawComparison raw).doubled.triangle i j k = RawDoubledHolonomy raw i j k := by
  rw [ComparisonCochain.doubled_triangle]
  rfl

theorem raw_holonomy_implies_live (raw : RawComparisonData J) (i j k : J)
    (live : RawDoubledHolonomy raw i j k ≠ 0) :
    ¬(rawComparison raw).doubled.IsGradient := by
  intro gradient
  apply live
  rw [← raw_doubled_holonomy_receipt]
  exact (rawComparison raw).doubled.gradient_triangles_zero gradient i j k

/-- Formation uses the already proved general minimal-support classification.
The raw liveness input is not a minimality or a three-root certificate. -/
def formedArchitecture (raw : RawComparisonData J)
    (live : ¬(rawComparison raw).doubled.IsGradient) :
    MinimalArchitecture (rawComparison raw) :=
  Classical.choice (architecture_exists_of_live (rawComparison raw) live)

abbrev FormedRoot (raw : RawComparisonData J)
    (live : ¬(rawComparison raw).doubled.IsGradient) :=
  RootCarrier (formedArchitecture raw live)

theorem formed_root_count_is_output (raw : RawComparisonData J)
    (live : ¬(rawComparison raw).doubled.IsGradient) :
    Fintype.card (FormedRoot raw live) = 3 :=
  rootCarrier_card (formedArchitecture raw live)

theorem formed_root_inclusion_injective (raw : RawComparisonData J)
    (live : ¬(rawComparison raw).doubled.IsGradient) :
    Function.Injective (fun i : FormedRoot raw live => i.val) :=
  Subtype.val_injective

theorem formed_raw_comparison_value_exact (raw : RawComparisonData J)
    (live : ¬(rawComparison raw).doubled.IsGradient) (i j : FormedRoot raw live) :
    (restrictedComparison (formedArchitecture raw live)).value i j = raw.value i.val j.val := rfl

theorem formed_raw_comparison_triangle_exact (raw : RawComparisonData J)
    (live : ¬(rawComparison raw).doubled.IsGradient) (i j k : FormedRoot raw live) :
    (restrictedComparison (formedArchitecture raw live)).triangle i j k =
      raw.value i.val j.val + raw.value j.val k.val + raw.value k.val i.val := rfl

theorem formed_restriction_remains_live (raw : RawComparisonData J)
    (live : ¬(rawComparison raw).doubled.IsGradient) :
    ¬(restrictedComparison (formedArchitecture raw live)).doubled.IsGradient :=
  restrictedComparison_live (formedArchitecture raw live)

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)

def sourceFromRawComparison (raw : RawComparisonData J)
    (live : ¬(rawComparison raw).doubled.IsGradient) (μ : {μ : ℝ // 0 < μ}) :
    NeutralSource a s Ω n (FormedRoot raw live) :=
  sourceFromAnonymousArchitecture a s Ω n (formedArchitecture raw live) μ

theorem raw_comparison_actual_source_gate (raw : RawComparisonData J)
    (live : ¬(rawComparison raw).doubled.IsGradient) (μ : {μ : ℝ // 0 < μ}) :
    neutralSourceGate a s Ω n (FormedRoot raw live)
      (sourceFromRawComparison a s Ω n raw live μ) :=
  anonymous_source_native_gate_constructed a s Ω n (formedArchitecture raw live) μ

theorem raw_comparison_actual_charged_lepton_gram (raw : RawComparisonData J)
    (live : ¬(rawComparison raw).doubled.IsGradient) (μ : {μ : ℝ // 0 < μ}) :
    anonymousActualChargedLeptonGram a s Ω n (formedArchitecture raw live) μ =
      leptonResponse :=
  anonymous_actual_charged_lepton_gram a s Ω n (formedArchitecture raw live) μ

theorem raw_comparison_actual_lepton_inventory_exact (law : LocalLaw.LocalLawParameters)
    (raw : RawComparisonData J) (live : ¬(rawComparison raw).doubled.IsGradient)
    (μ : {μ : ℝ // 0 < μ}) (P : Matrix (FormedRoot raw live) (FormedRoot raw live) ℂ)
    (root : IntrinsicRoot
      (anonymousActualChargedLeptonGram a s Ω n (formedArchitecture raw live) μ) P) :
    ∃! i, (nativeRootEquiv (formedArchitecture raw live)
      (fixedFamilyParameters a s Ω n (FormedRoot raw live) law
        (sourceFromRawComparison a s Ω n raw live μ)) i).endpoint.projector = P :=
  anonymous_actual_lepton_inventory_exact a s Ω n law (formedArchitecture raw live) μ P root

theorem raw_comparison_native_triangle_exact (law : LocalLaw.LocalLawParameters)
    (raw : RawComparisonData J) (live : ¬(rawComparison raw).doubled.IsGradient)
    (μ : {μ : ℝ // 0 < μ}) (i j k : FormedRoot raw live) :
    let model := formedArchitecture raw live
    let p := fixedFamilyParameters a s Ω n (FormedRoot raw live) law
      (sourceFromRawComparison a s Ω n raw live μ)
    (comparisonOnNativeRoots model p).triangle (nativeRootEquiv model p i)
      (nativeRootEquiv model p j) (nativeRootEquiv model p k) =
      raw.value i.val j.val + raw.value j.val k.val + raw.value k.val i.val :=
  original_triangle_retained_on_neutral_roots (formedArchitecture raw live) _ i j k

theorem raw_comparison_same_actual_higgs_mass (law : LocalLaw.LocalLawParameters)
    (raw : RawComparisonData J) (live : ¬(rawComparison raw).doubled.IsGradient)
    (μ : {μ : ℝ // 0 < μ}) :
    (((law.higgsV : ℂ)^2)/2) • sourceWeinberg a s Ω n (FormedRoot raw live) law
      (sourceFromRawComparison a s Ω n raw live μ) =
    sourceNeutralMass a s Ω n (FormedRoot raw live)
      (sourceFromRawComparison a s Ω n raw live μ) :=
  anonymous_same_actual_higgs_mass_receipt a s Ω n law (formedArchitecture raw live) μ

end AASCKleinGordon.StructuralSM.RawComparisonReception
