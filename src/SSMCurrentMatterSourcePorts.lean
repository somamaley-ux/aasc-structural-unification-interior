import SSMCurrentMatterComponents

/-! Actual current source-cell ports. The component generators and coefficient
readers below are taken from the SAME retained field operation. The operator
status port is the whole typed use law, not a selected successful value.
These are current fixed-load polynomial/source restrictions; no original
standing coupling, full bridge-admission certificate or ancestral cell is
manufactured by assembling these ports. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASCKleinGordon.StructuralSM.CurrentMatter
open ActualLawReception ActualGauge GradedGauge
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open GenerationPacket RetainedSource
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (I : Type)

def leftField (kind : MatterKind) (i : I) (c : LeftColor kind) (s : Fin 2) (b : Bool) :
    ChargedSM.LawAlgebra I :=
  ChargedPolynomial.odd ChargedSM.EvenPolynomial ((oddIndexEquiv I).symm (.inl (⟨kind,i,c,s⟩,b)))

def rightField (kind : MatterKind) (i : I) (c : RightColor kind) (s : Fin 2) (b : Bool) :
    ChargedSM.LawAlgebra I :=
  ChargedPolynomial.odd ChargedSM.EvenPolynomial ((oddIndexEquiv I).symm (.inr (⟨kind,i,c,s⟩,b)))

theorem actual_lh_cell_bridge (i : I) (s : Fin 2) :
    lhOriginalElement I i s=
      ChargedSM.higgs 1 • leftField I .neutralWeak i () s false -
      ChargedSM.higgs 0 • leftField I .colorlessCharged i () s false := by
  rw [lh_original_literal]
  rfl

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable [Fintype I] [DecidableEq I]

def operatorStatusLaw (law : LocalLaw.LocalLawParameters) (x : NeutralSource a s Ω n I) :
    OriginalFamilyUse I → FamilyResult I := sourceFamilyUse a s Ω n I law x

def couplingEntry (law : LocalLaw.LocalLawParameters) (x : NeutralSource a s Ω n I)
    (kind : MatterKind) (i j : I) : ℂ :=
  match kind with
  | .neutralWeak =>
      neutralMassProbe I i j (originalHiggsBackgroundEvaluation I law.higgsV
        (sourceNeutralFieldLaw a s Ω n I law x)) / (((law.higgsV^2/2 : ℝ) : ℂ))
  | .colorlessCharged => (physicalDiracCoefficients I (sourceChargedFieldLaw a s Ω n I x)).chargedLepton i j
  | .coloredUp => (physicalDiracCoefficients I (sourceChargedFieldLaw a s Ω n I x)).up i j
  | .coloredDown => (physicalDiracCoefficients I (sourceChargedFieldLaw a s Ω n I x)).down i j

def sourceCouplingEntry (law : LocalLaw.LocalLawParameters) (x : NeutralSource a s Ω n I)
    (kind : MatterKind) (i j : I) : ℂ :=
  match kind with
  | .neutralWeak => sourceWeinberg a s Ω n I law x i j
  | .colorlessCharged => (neutralToRaw a s Ω n I x).coefficients.chargedLepton i j
  | .coloredUp => (neutralToRaw a s Ω n I x).coefficients.up i j
  | .coloredDown => (neutralToRaw a s Ω n I x).coefficients.down i j

theorem actual_field_cell_coefficient_receiving (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (kind : MatterKind) (i j : I) :
    couplingEntry I a s Ω n law x kind i j=sourceCouplingEntry I a s Ω n law x kind i j := by
  cases kind with
  | neutralWeak =>
    have scale_ne : (((law.higgsV^2/2 : ℝ) : ℂ))≠0 := by
      exact_mod_cast (div_ne_zero (pow_ne_zero 2 (ne_of_gt law.higgsV_pos))
        (by norm_num : (2 : ℝ)≠0))
    change neutralMassProbe I i j (originalHiggsBackgroundEvaluation I law.higgsV
      (sourceNeutralFieldLaw a s Ω n I law x)) / (((law.higgsV^2/2 : ℝ) : ℂ)) = _
    rw [actual_same_source_neutral_field_probe]
    exact mul_div_cancel_right₀ _ scale_ne
  | colorlessCharged =>
    exact congrArg (fun Y : ChargedSM.YukawaParameters I => Y.chargedLepton i j)
      (actual_charged_field_source_decoder a s Ω n I x)
  | coloredUp =>
    exact congrArg (fun Y : ChargedSM.YukawaParameters I => Y.up i j)
      (actual_charged_field_source_decoder a s Ω n I x)
  | coloredDown =>
    exact congrArg (fun Y : ChargedSM.YukawaParameters I => Y.down i j)
      (actual_charged_field_source_decoder a s Ω n I x)

theorem actual_current_rooted_status (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (kind : MatterKind) (i : I) :
    operatorStatusLaw I a s Ω n law x (rootedOperation kind i)=
      .ok (.arrow (rootedOperationSource kind) (rootedOperationTarget kind)
        (sourceRootedMatrix a s Ω n I law x kind i)) :=
  actual_same_source_rooted_operation a s Ω n I law x kind i

theorem actual_neutral_field_same_cell_generators (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) :
    sourceNeutralFieldLaw a s Ω n I law x=(1/2 : ℂ) •
      ∑ i : I, ∑ j : I, sourceWeinberg a s Ω n I law x i j •
        ∑ t : Fin 2, ∑ u : Fin 2, ChargedSM.epsilon t u •
          ((ChargedSM.higgs 1 • leftField I .neutralWeak i () t false -
            ChargedSM.higgs 0 • leftField I .colorlessCharged i () t false) *
           (ChargedSM.higgs 1 • leftField I .neutralWeak j () u false -
            ChargedSM.higgs 0 • leftField I .colorlessCharged j () u false)) := by
  unfold sourceNeutralFieldLaw
  rw [neutral_weinberg_literal_spin]
  simp_rw [actual_lh_cell_bridge]

theorem actual_status_law_retained_by_continuation (law : LocalLaw.LocalLawParameters)
    (x y : NeutralSource a s Ω n I) (continuation : NativeSourceContinuation a s Ω n I x y) :
    operatorStatusLaw I a s Ω n law x=operatorStatusLaw I a s Ω n law y := by
  funext use
  obtain ⟨word,successful⟩ := continuation
  exact (actual_neutral_word_retains_same_family_use a s Ω n I law word x y successful use).symm

end AASCKleinGordon.StructuralSM.CurrentMatter
