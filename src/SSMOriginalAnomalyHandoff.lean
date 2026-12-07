import SSMA6Residual

/-! Original A5 Defs5.6-5.8 and SR5/SR6 residual-anomaly leg.
This is a conservative pointed endpoint-obstruction presentation, not an
identification of every unspecified original LedCmp/Anom nonzero class.
Original probes and endpoint classes are retained OUTSIDE the neutral collapse.
No numerical aggregation, trace formula, component neutrality, source repair,
full survivor, or unconditional physical realization is inferred. -/
namespace AASC.SMAnomaly
open AASC.SMA5 AASC.SMA6
set_option autoImplicit false
universe u

inductive RawComparison (X : Type u) where
  | zero
  | endpoints (left right : X)

def RawNeutral {X : Type u} : RawComparison X → Prop
  | .zero => True
  | .endpoints left right => left = right

def obstructionSetoid (X : Type u) : Setoid (RawComparison X) where
  r a b := a = b ∨ (RawNeutral a ∧ RawNeutral b)
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => by
      cases h with
      | inl he => exact Or.inl he.symm
      | inr hn => exact Or.inr ⟨hn.2,hn.1⟩,
    fun hab hbc => by
      cases hab with
      | inl he => cases he; exact hbc
      | inr hn =>
        cases hbc with
        | inl he => cases he; exact Or.inr hn
        | inr hm => exact Or.inr ⟨hn.1,hm.2⟩⟩

abbrev PointedObstruction (X : Type u) := Quotient (obstructionSetoid X)

def obstructionZero (X : Type u) : PointedObstruction X := Quotient.mk _ .zero

def obstruction {X : Type u} (left right : X) : PointedObstruction X :=
  Quotient.mk _ (.endpoints left right)

theorem raw_class_eq_zero_iff {X : Type u} (a : RawComparison X) :
    Quotient.mk (obstructionSetoid X) a = obstructionZero X ↔ RawNeutral a := by
  constructor
  · intro h
    have hr := @Quotient.exact _ (obstructionSetoid X) a .zero h
    cases hr with
    | inl he => cases he; exact True.intro
    | inr hn => exact hn.1
  · intro hn
    exact @Quotient.sound _ (obstructionSetoid X) a .zero (Or.inr ⟨hn,True.intro⟩)

theorem obstruction_eq_zero_iff {X : Type u} (left right : X) :
    obstruction left right = obstructionZero X ↔ left = right :=
  raw_class_eq_zero_iff (.endpoints left right)

theorem every_diagonal_has_the_same_zero {X : Type u} (a b : X) :
    obstruction a a = obstruction b b :=
  ((obstruction_eq_zero_iff a a).mpr rfl).trans
    ((obstruction_eq_zero_iff b b).mpr rfl).symm

theorem obstruction_eq_iff {X : Type u} (a b c d : X) :
    obstruction a b = obstruction c d ↔ (a = c ∧ b = d) ∨ (a = b ∧ c = d) := by
  constructor
  · intro h
    have hr := @Quotient.exact _ (obstructionSetoid X) (.endpoints a b) (.endpoints c d) h
    cases hr with
    | inl he => cases he; exact Or.inl ⟨rfl,rfl⟩
    | inr hn => exact Or.inr hn
  · intro h
    cases h with
    | inl he =>
      cases he with
      | intro ha hb => cases ha; cases hb; rfl
    | inr hn => exact @Quotient.sound _ (obstructionSetoid X) _ _ (Or.inr hn)

theorem nonzero_comparison_retains_endpoints {X : Type u} (a b c d : X)
    (nonzero : obstruction a b ≠ obstructionZero X)
    (same : obstruction a b = obstruction c d) : a = c ∧ b = d := by
  cases (obstruction_eq_iff a b c d).mp same with
  | inl h => exact h
  | inr h => exact False.elim (nonzero ((obstruction_eq_zero_iff a b).mpr h.1))

variable {I : Type} {D : I}

abbrev SourceStandingCarrier (y : OriginalYD I D) :=
  StandingClass (sourceNormalizedRead (y.boundaryFamily.answerEq y.target)
    (y.boundaryFamily.read y.target))

def originalEndpoints (y : OriginalYD I D)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target)
    (a : OriginalProbe y) : SourceStandingCarrier y × SourceStandingCarrier y :=
  endpointComparison (sourceNormalizedRead (y.boundaryFamily.answerEq y.target)
    (y.boundaryFamily.read y.target)) assemble (interpretedOriginalProbe a)

/-- The original test/probe and actual endpoints survive outside the pointed
value. No endpoint/background reader is claimed from its single zero class. -/
abbrev SourceAnLed (y : OriginalYD I D)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target) :=
  Σ a : OriginalProbe y,
    {ends : SourceStandingCarrier y × SourceStandingCarrier y // ends = originalEndpoints y assemble a}

def sourceAnLed (y : OriginalYD I D)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target)
    (a : OriginalProbe y) : SourceAnLed y assemble :=
  ⟨a,⟨originalEndpoints y assemble a,rfl⟩⟩

def sourceObstruction {y : OriginalYD I D}
    {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
    (l : SourceAnLed y assemble) : PointedObstruction (SourceStandingCarrier y) :=
  obstruction l.2.val.1 l.2.val.2

theorem source_AnLed_retains_original_probe (y : OriginalYD I D)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target)
    (a : OriginalProbe y) : (sourceAnLed y assemble a).1 = a := rfl

theorem source_AnLed_retains_original_endpoints (y : OriginalYD I D)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target)
    (l : SourceAnLed y assemble) : l.2.val = originalEndpoints y assemble l.1 := l.2.property

theorem source_obstruction_zero_iff_original_standing (y : OriginalYD I D)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target)
    (a : OriginalProbe y) :
    sourceObstruction (sourceAnLed y assemble a) = obstructionZero (SourceStandingCarrier y) ↔
      originalStanding (y.boundaryFamily.answerEq y.target) (y.boundaryFamily.read y.target)
        (assemble a.test a.left) (assemble a.test a.right) :=
  (obstruction_eq_zero_iff _ _).trans
    (source_normalized_neutral_iff_original (y.boundaryFamily.answerEq y.target)
      (y.boundaryFamily.read y.target) assemble (interpretedOriginalProbe a))

theorem original_A5_derives_source_AnLed_zero (y : OriginalYD I D)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target)
    (physicalAdmission : OriginalAssemblyStanding y assemble) (a : OriginalProbe y) :
    sourceObstruction (sourceAnLed y assemble a) = obstructionZero (SourceStandingCarrier y) :=
  (source_obstruction_zero_iff_original_standing y assemble a).mpr
    ((source_normalized_neutral_iff_original (y.boundaryFamily.answerEq y.target)
      (y.boundaryFamily.read y.target) assemble (interpretedOriginalProbe a)).mp
      (bound_original_A5_neutrality y assemble physicalAdmission a))

theorem nonzero_source_obstruction_refutes_original_assembly_standing
    (y : OriginalYD I D)
    (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target)
    (a : OriginalProbe y)
    (failed : sourceObstruction (sourceAnLed y assemble a) ≠ obstructionZero (SourceStandingCarrier y)) :
    ¬ OriginalAssemblyStanding y assemble := by
  intro physicalAdmission
  exact failed (original_A5_derives_source_AnLed_zero y assemble physicalAdmission a)

variable {y : OriginalYD I D} {b : BaselineTypes y} {s : VacuumSchema y b} {v : VacuumContext s}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}

def retainedEndpoints (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) (a : RefinedAnomalyProbe p w ref) :
    RefinedNormalForm p w ref × RefinedNormalForm p w ref :=
  (normalizeRefined p w ref ⟨presentResidual p (leftOccurrence a.source),a.leftRetained⟩,
   normalizeRefined p w ref ⟨presentResidual p (rightOccurrence a.source),a.rightRetained⟩)

abbrev RetainedAnLed (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) :=
  Σ a : RefinedAnomalyProbe p w ref,
    {ends : RefinedNormalForm p w ref × RefinedNormalForm p w ref //
      ends = retainedEndpoints p w ref a}

def retainedAnLed (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) (a : RefinedAnomalyProbe p w ref) : RetainedAnLed p w ref :=
  ⟨a,⟨retainedEndpoints p w ref a,rfl⟩⟩

def retainedObstruction {p : ReductionData y b s v assemble} {w : ResidualSchema p}
    {ref : OriginalRefinementData p w} (l : RetainedAnLed p w ref) :
    PointedObstruction (RefinedNormalForm p w ref) := obstruction l.2.val.1 l.2.val.2

theorem retained_AnLed_keeps_actual_probe_and_witnesses
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) (a : RefinedAnomalyProbe p w ref) :
    (retainedAnLed p w ref a).1 = a := rfl

theorem retained_AnLed_keeps_actual_refined_endpoints
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) (l : RetainedAnLed p w ref) :
    l.2.val = retainedEndpoints p w ref l.1 := l.2.property

theorem retained_obstruction_zero_iff_original_residual_standing
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) (a : RefinedAnomalyProbe p w ref) :
    retainedObstruction (retainedAnLed p w ref a) = obstructionZero (RefinedNormalForm p w ref) ↔
      ResidualStanding p w (reducedDatum p (leftOccurrence a.source))
        (reducedDatum p (rightOccurrence a.source)) :=
  (obstruction_eq_zero_iff _ _).trans (refined_normal_form_exact p w ref _ _)

/-- Relative source-zero preservation is proved FIRST, on the actual retained
probe/witness. No backwards zero reflection or global quotient-to-residual map. -/
theorem source_zero_preserved_by_actual_PSM6_reduction
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (admitted : AdmissibleReduction p w) (ref : OriginalRefinementData p w)
    (a : RefinedAnomalyProbe p w ref)
    (sourceZero : sourceObstruction (sourceAnLed y assemble a.source.source) =
      obstructionZero (SourceStandingCarrier y)) :
    retainedObstruction (retainedAnLed p w ref a) = obstructionZero (RefinedNormalForm p w ref) :=
  (retained_obstruction_zero_iff_original_residual_standing p w ref a).mpr
    (admitted.quotientStable a.source
      ((source_obstruction_zero_iff_original_standing y assemble a.source.source).mp sourceZero))

theorem actual_refinement_coordinate_neutral_from_retained_zero
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) (a : RefinedAnomalyProbe p w ref)
    (residualZero : retainedObstruction (retainedAnLed p w ref a) =
      obstructionZero (RefinedNormalForm p w ref)) :
    ref.anomalyEq.r (ref.anomalyCoordinate a.source a.coordinateDomain) ref.zero :=
  ref.anomalyRefinement a.source a.coordinateDomain a.leftRetained a.rightRetained
    ((retained_obstruction_zero_iff_original_residual_standing p w ref a).mp residualZero)

/-- Both readouts are COMPUTED from this one actual source/refined probe.
Their original probe, endpoint and Type-valued witnesses remain accessible. -/
def handoffReadout (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) (a : RefinedAnomalyProbe p w ref) :
    SourceAnLed y assemble × RetainedAnLed p w ref :=
  (sourceAnLed y assemble a.source.source,retainedAnLed p w ref a)

theorem handoff_readout_has_the_same_original_source_probe
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (ref : OriginalRefinementData p w) (a : RefinedAnomalyProbe p w ref) :
    (handoffReadout p w ref a).1.1 = (handoffReadout p w ref a).2.1.source.source := rfl

theorem original_SR5_PSM6_anomaly_handoff
    (p : ReductionData y b s v assemble) (w : ResidualSchema p)
    (admitted : AdmissibleReduction p w) (ref : OriginalRefinementData p w)
    (physicalAdmission : OriginalAssemblyStanding y assemble) (a : RefinedAnomalyProbe p w ref) :
    sourceObstruction (handoffReadout p w ref a).1 = obstructionZero (SourceStandingCarrier y) ∧
      retainedObstruction (handoffReadout p w ref a).2 = obstructionZero (RefinedNormalForm p w ref) ∧
      ref.anomalyEq.r (ref.anomalyCoordinate a.source a.coordinateDomain) ref.zero := by
  have hs := original_A5_derives_source_AnLed_zero y assemble physicalAdmission a.source.source
  have hr := source_zero_preserved_by_actual_PSM6_reduction p w admitted ref a hs
  exact ⟨hs,hr,actual_refinement_coordinate_neutral_from_retained_zero p w ref a hr⟩

end AASC.SMAnomaly
