import SSMFermionJetMetricCongruence
import SSMFermionJetDensityCurrent
import SSMFermionJetGaugeCurrent
import SSMFermionJetNonabelianCurrent
import SSMRetainedSourceObservations

/-! Derived current reader of the ALREADY CONSTRUCTED original source
receiver. It uses that source's actual admitted EH operand and descends
through the existing complete context relation. No new source quotient,
postselected coverage, admission rule, or standing/burden reader is added.
The expression is defined on raw records; nonzero does not license a
failed source or change any existing execution/failure history. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open AASCSemanticExhaustion AASCMetricConstruction KGQuantum W9 TopologicalSpace
open RetainedSource RetainedSource.FlatWeyl RetainedSource.GaugeFactorCommutant
open AASC.KernelReference LocalLaw
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (I : Type) [Fintype I]

def sourceFermionCurrent (x : RawDiagramSource a s Ω n I) (p : CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) : FermionJetLaw I :=
  fermionEHCurrentDensity I x.old.data.metric.val x.old.data.metric.property p T

theorem source_fermion_current_metric_congr (x y : RawDiagramSource a s Ω n I)
    (same : currentMetric a s Ω n I x=currentMetric a s Ω n I y) (p : CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) :
    sourceFermionCurrent a s Ω n I x p T=sourceFermionCurrent a s Ω n I y p T := by
  unfold sourceFermionCurrent fermionEHCurrentDensity
  rw [fermion_eh_current_metric_congr I x.old.data.metric.val y.old.data.metric.val
    x.old.data.metric.property y.old.data.metric.property same p]
  change (nativeRealClockVolume (currentMetric a s Ω n I x p) : ℂ) • _=
    (nativeRealClockVolume (currentMetric a s Ω n I y p) : ℂ) • _
  rw [same]

def receiverFermionCurrent (law : LocalLaw.LocalLawParameters)
    (r : SourceReceiver a s Ω n I law) (p : CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) : FermionJetLaw I :=
  ContextualQuotient.descend (completeObserve a s Ω n I law)
    (fun x => sourceFermionCurrent a s Ω n I x p T) (by
      intro x y same
      exact source_fermion_current_metric_congr a s Ω n I x y (same (.original .metric)) p T) r

theorem actual_source_fermion_current_receiver_square (law : LocalLaw.LocalLawParameters)
    (x : RawDiagramSource a s Ω n I) (p : CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) :
    receiverFermionCurrent a s Ω n I law (present a s Ω n I law x) p T=
      sourceFermionCurrent a s Ω n I x p T := rfl

theorem source_fermion_current_actual_clifford (x : RawDiagramSource a s Ω n I)
    (p : CoordinatePoint) (mu nu : Fin 4) :
    admittedEHBarSigma x.old.data.metric.val x.old.data.metric.property p mu*
      admittedEHCompanionSigma x.old.data.metric.val x.old.data.metric.property p nu+
    admittedEHBarSigma x.old.data.metric.val x.old.data.metric.property p nu*
      admittedEHCompanionSigma x.old.data.metric.val x.old.data.metric.property p mu=
      ((2*(currentMetric a s Ω n I x p)⁻¹ mu nu : ℝ):ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  actual_admitted_eh_clifford x.old.data.metric.val x.old.data.metric.property p mu nu

theorem source_fermion_hypercharge_current_nonzero (x : RawDiagramSource a s Ω n I)
    (p : CoordinatePoint) (f : ChiralSpecies) (i : I) :
    sourceFermionCurrent a s Ω n I x p (fermionHyperchargeGenerator I)≠0 :=
  fermion_eh_current_density_nonzero I x.old.data.metric.val x.old.data.metric.property p
    _ (fermion_hypercharge_generator_hermitian I) _ _
    (fermion_hypercharge_generator_anchor_nonzero I f i)

theorem source_fermion_color_current_nonzero (x : RawDiagramSource a s Ω n I)
    (p : CoordinatePoint) (i : I) :
    sourceFermionCurrent a s Ω n I x p (fermionColorGenerator I)≠0 := by
  apply fermion_eh_current_density_nonzero I x.old.data.metric.val x.old.data.metric.property p
    _ (fermion_color_generator_hermitian I)
      (fermionSpeciesSlot I .quarkDoublet i (0,0)) (fermionSpeciesSlot I .quarkDoublet i (0,0))
  rw [fermion_color_generator_anchor]
  norm_num

theorem source_fermion_weak_current_nonzero (x : RawDiagramSource a s Ω n I)
    (p : CoordinatePoint) (i : I) :
    sourceFermionCurrent a s Ω n I x p (fermionWeakGenerator I)≠0 := by
  apply fermion_eh_current_density_nonzero I x.old.data.metric.val x.old.data.metric.property p
    _ (fermion_weak_generator_hermitian I)
      (fermionSpeciesSlot I .quarkDoublet i (0,0)) (fermionSpeciesSlot I .quarkDoublet i (0,0))
  rw [fermion_weak_generator_anchor]
  norm_num

end AASCKleinGordon.StructuralSM.GradedGauge
