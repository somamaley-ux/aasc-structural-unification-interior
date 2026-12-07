import SSMActualSourceGlobalFieldAction
import SSMActualSourceRootedOperations
import SSMActualSourceHiggsCurrent
import SSMActualSourceLocalCharge
import SSMActualSourceFieldFaithfulness
import SSMOriginalReceivingNativeWeylRoots

/-! Actual forward source/law graph. The full operative raw source is retained
before compression. The root is formed from its original carrier's actual Weyl
comparison and internally proved liveness; neither live/count/minimality nor a
desired occupation or admission certificate is an input. The same literal Base
supplies the receiving law ports. mu and LocalLaw remain declared branch data.
Full original Omega/probe/PSM admission and canonical Rlaw closure are separate.
There is no prepared alternative Base and no generic -6 current assertion. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualLawReception
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open GenerationPacket RetainedSource GradedGauge AnonymousNeutral RawComparisonReception
open SourceQualified.Stabilizer
open SSMOriginalReceivingRawResponseGrammar SSMOriginalReceivingNativeWeylRoots
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)

def operativeLawExtension (x : RawSource a s Ω n (FockHilbert a) M)
    (μ : {μ : ℝ // 0 < μ}) := jointSource a s Ω n M x μ

/-- The declared law is retained as raw data in this graph, with every finite
law operation read at that same law. No desired license is a record field. -/
def operativeFixedLawExtension (law : LocalLaw.LocalLawParameters)
    (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ}) :=
  (law,operativeLawExtension a s Ω n M x μ)

theorem operative_fixed_law_and_full_source_readback (law : LocalLaw.LocalLawParameters)
    (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ}) :
    (operativeFixedLawExtension a s Ω n M law x μ).1=law ∧
      (operativeFixedLawExtension a s Ω n M law x μ).2.1=x ∧
      (operativeFixedLawExtension a s Ω n M law x μ).2.2.massScale=μ := ⟨rfl,rfl,rfl⟩

theorem operative_law_extension_retains_full_original
    (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ}) :
    (operativeLawExtension a s Ω n M x μ).1=x := rfl

theorem operative_law_extension_injective_before_compression (μ : {μ : ℝ // 0 < μ}) :
    Function.Injective (fun x : RawSource a s Ω n (FockHilbert a) M =>
      operativeLawExtension a s Ω n M x μ) := by
  intro x y h
  exact congrArg Prod.fst h

theorem operative_law_extension_retains_literal_base
    (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ}) :
    fromRetained a s Ω n (neutralToRaw a s Ω n (NativeRoot a)
      (operativeLawExtension a s Ω n M x μ).2)=x.base :=
  actual_source_base_readback a s Ω n M x μ

theorem operative_root_count_is_forward_output : Fintype.card (NativeRoot a)=3 :=
  actual_root_count_derived a

theorem operative_law_extension_bounded_gate_exact
    (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ}) :
    neutralSourceGate a s Ω n (NativeRoot a) (operativeLawExtension a s Ω n M x μ).2 ↔
      gate a s Ω n (FockHilbert a) M x :=
  actual_received_gate_iff_original_gate a s Ω n M x μ

theorem operative_actual_dirac_pair
    (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ}) :
    actualSourceDiracPair a s Ω n (NativeRoot a) (receive a s Ω n M x μ)=
      uniformDiracPair (originalPhases (formedArchitecture (originalComparison a)
        (actual_original_comparison_live a))) := by
  simp [actualSourceDiracPair,neutralToRaw,representedChargedParameters,receive,
    originalFamilyBasisOfFive,OriginalFamilyBasis.familyBasis,reexpressFamilyArrow,
    uniformDiracPair]

theorem operative_actual_same_source_weakCP_violation
    (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ}) :
    ¬YukawaWeakCP (actualSourceDiracPair a s Ω n (NativeRoot a) (receive a s Ω n M x μ)) := by
  rw [operative_actual_dirac_pair]
  exact constraint_formed_packet_actual_weakCP_violation
    (formedArchitecture (originalComparison a) (actual_original_comparison_live a))

theorem operative_physical_charged_field_weakCP_violation
    (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ}) :
    ¬YukawaWeakCP (decodedFieldDiracPair a s Ω n (NativeRoot a) (receive a s Ω n M x μ)) := by
  rw [actual_field_dirac_pair_square]
  exact operative_actual_same_source_weakCP_violation a s Ω n M x μ

/-- Only the field operation agrees; the operative Base is not replaced. -/
theorem operative_charged_field_same_operation_as_formed_packet
    (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ}) :
    sourceChargedFieldLaw a s Ω n (NativeRoot a) (receive a s Ω n M x μ)=
      sourceChargedFieldLaw a s Ω n (NativeRoot a)
        (sourceFromRawComparison a s Ω n (originalComparison a) (actual_original_comparison_live a) μ) := rfl

theorem operative_neutral_field_same_operation_as_formed_packet
    (law : LocalLaw.LocalLawParameters) (x : RawSource a s Ω n (FockHilbert a) M)
    (μ : {μ : ℝ // 0 < μ}) :
    sourceNeutralFieldLaw a s Ω n (NativeRoot a) law (receive a s Ω n M x μ)=
      sourceNeutralFieldLaw a s Ω n (NativeRoot a) law
        (sourceFromRawComparison a s Ω n (originalComparison a) (actual_original_comparison_live a) μ) := rfl

theorem operative_actual_charged_field_nonzero
    (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ}) :
    sourceChargedFieldLaw a s Ω n (NativeRoot a) (receive a s Ω n M x μ)≠0 := by
  rw [operative_charged_field_same_operation_as_formed_packet]
  exact raw_same_source_charged_field_nonzero a s Ω n (originalComparison a)
    (actual_original_comparison_live a) μ

theorem operative_actual_neutral_field_nonzero (law : LocalLaw.LocalLawParameters)
    (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ}) :
    sourceNeutralFieldLaw a s Ω n (NativeRoot a) law (receive a s Ω n M x μ)≠0 := by
  rw [operative_neutral_field_same_operation_as_formed_packet]
  exact raw_same_source_neutral_field_nonzero a s Ω n law (originalComparison a)
    (actual_original_comparison_live a) μ

theorem operative_same_source_rooted_operation (law : LocalLaw.LocalLawParameters)
    (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ})
    (kind : MatterKind) (i : NativeRoot a) :
    sourceFamilyUse a s Ω n (NativeRoot a) law (receive a s Ω n M x μ) (rootedOperation kind i)=
      .ok (.arrow (rootedOperationSource kind) (rootedOperationTarget kind)
        (sourceRootedMatrix a s Ω n (NativeRoot a) law (receive a s Ω n M x μ) kind i)) ∧
    sourceRootedMatrix a s Ω n (NativeRoot a) law (receive a s Ω n M x μ) kind i≠0 :=
  ⟨actual_same_source_rooted_operation a s Ω n _ law _ kind i,
    actual_same_source_rooted_operation_nonzero a s Ω n _ law _ kind i⟩

theorem operative_same_source_real_field_invariant (law : LocalLaw.LocalLawParameters)
    (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ})
    (g : ActualLawGaugeGroup law) :
    sourceGlobalFieldAction (NativeRoot a) law g
      (sourceRealChargedAndD5Law (NativeRoot a) a s Ω n law (receive a s Ω n M x μ))=
      sourceRealChargedAndD5Law (NativeRoot a) a s Ω n law (receive a s Ω n M x μ) :=
  actual_source_joint_real_law_selected_quotient_invariant (NativeRoot a) a s Ω n law _ g

theorem operative_same_source_neutral_field_background (law : LocalLaw.LocalLawParameters)
    (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ}) :
    originalHiggsBackgroundEvaluation (NativeRoot a) law.higgsV
      (sourceNeutralFieldLaw a s Ω n (NativeRoot a) law (receive a s Ω n M x μ))=
      neutralMajoranaMassOperation (NativeRoot a)
        (sourceNeutralMass a s Ω n (NativeRoot a) (receive a s Ω n M x μ)) :=
  actual_neutral_field_same_higgs_background_mass a s Ω n _ law _

theorem operative_actual_local_charge_readout
    (x : RawSource a s Ω n (FockHilbert a) M) (μ : {μ : ℝ // 0 < μ}) :
    sameSourceLocalChargeReadout a s Ω n (NativeRoot a) (receive a s Ω n M x μ)=
      ⟨0,0,0,0,0,12⟩ := by
  rw [actual_same_source_local_charge_readout,actual_root_count_derived]
  norm_num

theorem operative_original_phase_has_actual_readback
    (x : RawSource a s Ω n (FockHilbert a) M) (response_nonzero : x.response≠0)
    (μ : {μ : ℝ // 0 < μ}) (i j : NativeRoot a) :
    (receive a s Ω n M x μ).phases.value i j=
      SSMOriginalReceivingNativeWeylComparison.phaseReadback a i.val j.val x.response :=
  actual_formed_phase_has_fixed_original_readback a s Ω n M x response_nonzero μ i j

end AASCKleinGordon.StructuralSM.ActualLawReception
