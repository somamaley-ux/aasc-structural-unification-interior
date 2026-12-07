import SSMOriginalPreparedChoice

/-! Original admitted residual-anomaly consumer at the same prepared point.
No new anomaly interface or desired zero/profile equation is supplied. The
actual refined probe is constructed from the original prepared source-choice
operation and its original typed coordinate domain. Full Z/V payloads remain
unchanged; this is not a reconstruction of their opaque other fields. -/
namespace AASC.SMPreparedAnomaly
open AASC.SMA5 AASC.SMA6 AASC.SMAnomaly AASC.SMChargeAttachment
  AASC.SMAuthoritativeRatio AASC.SMPreparedSource AASC.SMResidualRatio AASC.SMPreparedChoice
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {d : OriginalPreparation y} {P : OriginalProgramme d} {Z : Type}
  {R : OriginalRedChSignature d P} {o : OtherResidualCarriers d Z}
  {V : OriginalFullV d Z (sourceCarriers R o)}
  {a : OriginalModuleInputs (source d)} {c : OriginalCoreInputs (modules V a)}
  {n : OriginalNativeProgramme V a c}
  {g : OriginalQualifications (modules V a)} {rest : OriginalChargeRest (modules V a).chargeSite}

def pointPreparation (q : OriginalSourceQualification g rest (programme n)) : OriginalPreparation y :=
  (receivePoint q).parent.val.V.preparation

/-- The ORIGINAL coordinate domain is retained, independent of the guard result.
No domain-existence, source-choice-existence or maximal-probe theorem is claimed. -/
def NativeQuery (q : OriginalSourceQualification g rest (programme n)) :=
  Σ w : PreparedChoice (pointPreparation q),
    (pointPreparation q).refinement.AnomalyDomain (sourceChoice w).probe

/-- Both retained endpoints are CONSTRUCTED, not fields of the query. In
particular right retention follows from the original refinement law. -/
def refinedProbe (q : OriginalSourceQualification g rest (programme n)) (t : NativeQuery q) :
    RefinedAnomalyProbe (pointPreparation q).reduction (pointPreparation q).schema
      (pointPreparation q).refinement where
  source := (sourceChoice t.1).probe
  leftRetained := (pointPreparation q).retained
  rightRetained := rightRetained t.1
  coordinateDomain := t.2

def sourceLedger (q : OriginalSourceQualification g rest (programme n)) (t : NativeQuery q) :=
  sourceAnLed y (pointPreparation q).assemble (refinedProbe q t).source.source

def residualLedger (q : OriginalSourceQualification g rest (programme n)) (t : NativeQuery q) :=
  retainedAnLed (pointPreparation q).reduction (pointPreparation q).schema
    (pointPreparation q).refinement (refinedProbe q t)

/-- Actively consumes the actual native refinement operation already retained
in this point's preparation. No neutral-coordinate result is an input. -/
def coordinate (q : OriginalSourceQualification g rest (programme n)) (t : NativeQuery q) :=
  (pointPreparation q).refinement.anomalyCoordinate (refinedProbe q t).source
    (refinedProbe q t).coordinateDomain

def NativeGuard (q : OriginalSourceQualification g rest (programme n)) (t : NativeQuery q) : Prop :=
  (pointPreparation q).refinement.anomalyEq.r (coordinate q t) (pointPreparation q).refinement.zero

theorem constructed_probe_has_actual_prepared_left
    (q : OriginalSourceQualification g rest (programme n)) (t : NativeQuery q) :
    leftOccurrence (refinedProbe q t).source = occurrence (pointPreparation q) :=
  constructed_left_occurrence_is_actual_preparation t.1

theorem constructed_probe_retains_original_coordinate_domain
    (q : OriginalSourceQualification g rest (programme n)) (t : NativeQuery q) :
    (refinedProbe q t).coordinateDomain = t.2 := rfl

theorem retained_endpoints_are_actual_and_computed_choice
    (q : OriginalSourceQualification g rest (programme n)) (t : NativeQuery q) :
    (residualLedger q t).2.val.1 = nfProjection (receivePoint q).parent.val.V ∧
    (residualLedger q t).2.val.2 = rightNormalForm t.1 := ⟨rfl,rfl⟩

theorem actual_source_obstruction_is_zero
    (q : OriginalSourceQualification g rest (programme n))
    (physicalAdmission : OriginalAssemblyStanding y (pointPreparation q).assemble) (t : NativeQuery q) :
    sourceObstruction (sourceLedger q t) = obstructionZero (SourceStandingCarrier y) :=
  original_A5_derives_source_AnLed_zero y (pointPreparation q).assemble physicalAdmission
    (refinedProbe q t).source.source

theorem actual_retained_zero_from_original_source_zero
    (q : OriginalSourceQualification g rest (programme n)) (t : NativeQuery q)
    (sourceZero : sourceObstruction (sourceLedger q t) = obstructionZero (SourceStandingCarrier y)) :
    retainedObstruction (residualLedger q t) =
      obstructionZero (RefinedNormalForm (pointPreparation q).reduction
        (pointPreparation q).schema (pointPreparation q).refinement) :=
  source_zero_preserved_by_actual_PSM6_reduction (pointPreparation q).reduction
    (pointPreparation q).schema (pointPreparation q).admitted (pointPreparation q).refinement
    (refinedProbe q t) sourceZero

theorem actual_coordinate_guard_from_retained_zero
    (q : OriginalSourceQualification g rest (programme n)) (t : NativeQuery q)
    (residualZero : retainedObstruction (residualLedger q t) =
      obstructionZero (RefinedNormalForm (pointPreparation q).reduction
        (pointPreparation q).schema (pointPreparation q).refinement)) : NativeGuard q t :=
  actual_refinement_coordinate_neutral_from_retained_zero (pointPreparation q).reduction
    (pointPreparation q).schema (pointPreparation q).refinement (refinedProbe q t) residualZero

/-- The actual source-to-coordinate guard chain. Neither source zero, retained
zero nor the desired coordinate neutrality is a premise of THIS theorem. -/
theorem actual_coordinate_guard_from_original_source
    (q : OriginalSourceQualification g rest (programme n))
    (physicalAdmission : OriginalAssemblyStanding y (pointPreparation q).assemble) (t : NativeQuery q) :
    NativeGuard q t :=
  actual_coordinate_guard_from_retained_zero q t
    (actual_retained_zero_from_original_source_zero q t
      (actual_source_obstruction_is_zero q physicalAdmission t))

theorem nonneutral_coordinate_refutes_original_source_admission
    (q : OriginalSourceQualification g rest (programme n)) (t : NativeQuery q)
    (failed : ¬ NativeGuard q t) : ¬ OriginalAssemblyStanding y (pointPreparation q).assemble := by
  intro physicalAdmission
  exact failed (actual_coordinate_guard_from_original_source q physicalAdmission t)

/-- No backwards residual-zero-to-source-zero implication, and no claim of
vacuum repair: nonzero source obstruction directly refutes original admission. -/
theorem nonzero_source_obstruction_refutes_current_source_admission
    (q : OriginalSourceQualification g rest (programme n)) (t : NativeQuery q)
    (failed : sourceObstruction (sourceLedger q t) ≠ obstructionZero (SourceStandingCarrier y)) :
    ¬ OriginalAssemblyStanding y (pointPreparation q).assemble := by
  intro physicalAdmission
  exact failed (actual_source_obstruction_is_zero q physicalAdmission t)

/-- Shared original source/choice at the existing ratio-profile and actual
residual-anomaly consumers. No free matching or covariance certificate. -/
theorem same_source_ratio_profile_and_actual_anomaly_guard
    (q : OriginalSourceQualification g rest (programme n))
    (physicalAdmission : OriginalAssemblyStanding y (pointPreparation q).assemble)
    (u : RatioUse (receivePoint q)) (t : NativeQuery q) :
    choiceProfile q u t.1 =
      (fun p : ResidualProbe q u => (nativeActual q u p,nativeVaried q u p)) ∧ NativeGuard q t :=
  ⟨original_choice_preserves_entire_ratio_profile physicalAdmission q u t.1,
    actual_coordinate_guard_from_original_source q physicalAdmission t⟩

def jointReadout (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) (t : NativeQuery q) :=
  (u,(receivePoint q).parent.val.V,(receivePoint q).parent.val.Z,t,
    sourceLedger q t,residualLedger q t,coordinate q t,choiceProfile q u t.1)

theorem joint_readout_retains_whole_V_Z_token_and_original_domain
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q))
    (t : NativeQuery q) : (jointReadout q u t).1 = u ∧
      (jointReadout q u t).2.1 = V ∧ (jointReadout q u t).2.2.1 = V.sourceZ ∧
      (refinedProbe q t).coordinateDomain = t.2 := ⟨rfl,rfl,rfl,rfl⟩
end AASC.SMPreparedAnomaly
