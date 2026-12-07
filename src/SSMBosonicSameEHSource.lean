import SSMBosonicFormedHiggs
import SSMBosonicFormedYangMills

/-! A conservative local-field extension of one literal existing neutral
source. The old source, its law parameters and its admitted EH operand are
retained. These local pointwise laws do not provide original admission. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.BosonicJet
open AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.RetainedSource

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

structure SameEHSource where
  original : NeutralSource a s Ω n I
  point : CoordinatePoint
  inDomain : point ∈ Ω
  connection : FormedConnectionAt point
  higgs : FormedHiggsAt point

def sameEHMetric (x : SameEHSource a s Ω n I) : NativeRealMatrix :=
  currentMetric a s Ω n I (neutralToRaw a s Ω n I x.original) x.point

def sameEHHiggsDensity (law : LocalLaw.LocalLawParameters) (x : SameEHSource a s Ω n I) : ℝ :=
  fullHiggsDensity (sameEHMetric a s Ω n I x) law.higgsLambda law.higgsV
    (formedRawHiggsConnection x.point x.connection) (x.higgs.value x.point)
    (formedHiggsFirstJet x.point x.higgs)

def sameEHYangMillsDensities (law : LocalLaw.LocalLawParameters)
    (x : SameEHSource a s Ω n I) : Fin 3 → ℝ :=
  formedYangMillsComponents law (sameEHMetric a s Ω n I x) x.point x.connection

def sameEHBosonicDensity (law : LocalLaw.LocalLawParameters)
    (x : SameEHSource a s Ω n I) : ℝ :=
  sameEHHiggsDensity a s Ω n I law x + ∑ k, sameEHYangMillsDensities a s Ω n I law x k

def changeBosonicSource (g : GlobalPhysicalGaugeFunction)
    (x : SameEHSource a s Ω n I) : SameEHSource a s Ω n I where
  original := x.original
  point := x.point
  inDomain := x.inDomain
  connection := transformedFormedConnection x.point x.connection g
  higgs := transformedFormedHiggs x.point x.higgs g

theorem actual_literal_original_source_preserved (g : GlobalPhysicalGaugeFunction)
    (x : SameEHSource a s Ω n I) :
    (changeBosonicSource a s Ω n I g x).original = x.original := rfl

theorem actual_same_eh_metric_operand (x : SameEHSource a s Ω n I) :
    sameEHMetric a s Ω n I x = originalEHActMetric x.original.old.data.metric.val x.point := rfl

theorem actual_bosonic_source_metric_unchanged (g : GlobalPhysicalGaugeFunction)
    (x : SameEHSource a s Ω n I) :
    sameEHMetric a s Ω n I (changeBosonicSource a s Ω n I g x) = sameEHMetric a s Ω n I x := rfl

theorem actual_same_eh_higgs_density_invariant (law : LocalLaw.LocalLawParameters)
    (g : GlobalPhysicalGaugeFunction) (x : SameEHSource a s Ω n I) :
    sameEHHiggsDensity a s Ω n I law (changeBosonicSource a s Ω n I g x) =
      sameEHHiggsDensity a s Ω n I law x := by
  change fullHiggsDensity _ _ _ _ _ (formedHiggsFirstJet _ (transformedFormedHiggs _ _ _)) = _
  rw [← actual_formed_higgs_jet_is_derivative]
  exact actual_formed_higgs_density_gauge_invariant _ _ _ _ _ _ _

theorem actual_same_eh_yang_mills_densities_invariant (law : LocalLaw.LocalLawParameters)
    (g : GlobalPhysicalGaugeFunction) (x : SameEHSource a s Ω n I) :
    sameEHYangMillsDensities a s Ω n I law (changeBosonicSource a s Ω n I g x) =
      sameEHYangMillsDensities a s Ω n I law x :=
  actual_formed_yang_mills_components_invariant law _ _ _ _

theorem actual_same_eh_complete_bosonic_density_invariant (law : LocalLaw.LocalLawParameters)
    (g : GlobalPhysicalGaugeFunction) (x : SameEHSource a s Ω n I) :
    sameEHBosonicDensity a s Ω n I law (changeBosonicSource a s Ω n I g x) =
      sameEHBosonicDensity a s Ω n I law x := by
  unfold sameEHBosonicDensity
  rw [actual_same_eh_higgs_density_invariant, actual_same_eh_yang_mills_densities_invariant]

def sameEHHiggsCurrent (_law : LocalLaw.LocalLawParameters) (x : SameEHSource a s Ω n I)
    (C : HiggsConnectionJet) : ℝ :=
  fullHiggsCurrent (sameEHMetric a s Ω n I x) (formedRawHiggsConnection x.point x.connection)
    C (x.higgs.value x.point) (formedHiggsFirstJet x.point x.higgs)

theorem actual_same_eh_higgs_current_is_variation (law : LocalLaw.LocalLawParameters)
    (x : SameEHSource a s Ω n I) (C : HiggsConnectionJet) :
    HasDerivAt (fun t : ℝ => fullHiggsDensity (sameEHMetric a s Ω n I x) law.higgsLambda law.higgsV
      (fun mu => formedRawHiggsConnection x.point x.connection mu+t•C mu)
      (x.higgs.value x.point) (formedHiggsFirstJet x.point x.higgs))
      (sameEHHiggsCurrent a s Ω n I law x C) 0 :=
  actual_full_higgs_current_is_derivative _ _ _ _ _ _ _

end AASCKleinGordon.StructuralSM.BosonicJet
