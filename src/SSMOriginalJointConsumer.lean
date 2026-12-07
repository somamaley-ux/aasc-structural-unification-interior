import SSMOriginalPreparedAnomaly

/-! Concrete original source-protocol consumer. The mandatory charge input tap
retains the original unquotiented answer beside558's normalized reply. Four
computed downstream branches consume the accepted ratio, source obstruction,
bare residual standing and licensed-coordinate operations. There is no free
interpreter, new standing quotient or all14 SR4 admission claim. -/
namespace AASC.SMJointConsumer
open AASC.SMA5 AASC.SMA6 AASC.SMAnomaly AASC.SMChargeAttachment
  AASC.SMAuthoritativeRatio AASC.SMPreparedSource AASC.SMResidualRatio
  AASC.SMPreparedChoice AASC.SMPreparedAnomaly AASC.SMSourceChargeInput
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {d : OriginalPreparation y} {P : OriginalProgramme d} {Z : Type}
  {R : OriginalRedChSignature d P} {o : OtherResidualCarriers d Z}
  {V : OriginalFullV d Z (sourceCarriers R o)}
  {a : OriginalModuleInputs (source d)} {c : OriginalCoreInputs (modules V a)}
  {n : OriginalNativeProgramme V a c}
  {g : OriginalQualifications (modules V a)} {rest : OriginalChargeRest (modules V a).chargeSite}

abbrev NativeNF (q : OriginalSourceQualification g rest (programme n)) :=
  RefinedNormalForm (pointPreparation q).reduction (pointPreparation q).schema
    (pointPreparation q).refinement

def standingEndpoints (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) : NativeNF q × NativeNF q :=
  (nfProjection (receivePoint q).parent.val.V,rightNormalForm w)

def standingObstruction (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) : PointedObstruction (NativeNF q) :=
  obstruction (standingEndpoints q w).1 (standingEndpoints q w).2

/-- Source standing comparison is evaluated BEFORE any algebraic coordinate
license. No AnomalyDomain witness occurs in this construction or theorem. -/
theorem bare_source_zero_preserves_standing_obstruction
    (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q))
    (sourceZero : sourceObstruction (sourceAnLed y (pointPreparation q).assemble (sourceProbe w)) =
      obstructionZero (SourceStandingCarrier y)) :
    standingObstruction q w = obstructionZero (NativeNF q) :=
  (obstruction_eq_zero_iff _ _).mpr
    ((refined_normal_form_exact (pointPreparation q).reduction (pointPreparation q).schema
      (pointPreparation q).refinement (candidate (pointPreparation q)) (rightCandidate w)).mpr
      ((pointPreparation q).admitted.quotientStable (sourceChoice w).probe
        ((source_obstruction_zero_iff_original_standing y (pointPreparation q).assemble
          (sourceProbe w)).mp sourceZero)))

theorem bare_standing_guard_from_original_source
    (q : OriginalSourceQualification g rest (programme n))
    (physicalAdmission : OriginalAssemblyStanding y (pointPreparation q).assemble)
    (w : PreparedChoice (pointPreparation q)) :
    standingObstruction q w = obstructionZero (NativeNF q) :=
  bare_source_zero_preserves_standing_obstruction q w
    (original_A5_derives_source_AnLed_zero y (pointPreparation q).assemble physicalAdmission
      (sourceProbe w))

theorem licensed_ledger_has_same_bare_standing_obstruction
    (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q))
    (h : (pointPreparation q).refinement.AnomalyDomain (sourceChoice w).probe) :
    retainedObstruction (residualLedger q ⟨w,h⟩) = standingObstruction q w := rfl

/-- Original source obstruction probes are a branch in their own right; a
partial numerical/algebraic coordinate domain cannot remove that branch. -/
inductive DownstreamQuestion (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) : Type where
  | residual : (u : RatioUse (receivePoint q)) → ResidualProbe q u → DownstreamQuestion q w
  | sourceAnomaly : OriginalProbe y → DownstreamQuestion q w
  | standing : DownstreamQuestion q w
  | coordinate : (pointPreparation q).refinement.AnomalyDomain (sourceChoice w).probe →
      DownstreamQuestion q w

def DownstreamAnswer (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) : DownstreamQuestion q w → Type
  | .residual u t =>
      Quotient (R.answerEq (candidate d).val (sourceVariationOf q u) t) ×
      Quotient (R.answerEq (candidate d).val (sourceVariationOf q u) t)
  | .sourceAnomaly _ => SourceAnLed y (pointPreparation q).assemble
  | .standing => (NativeNF q × NativeNF q) × PointedObstruction (NativeNF q)
  | .coordinate _ => SourceAnLed y (pointPreparation q).assemble ×
      RetainedAnLed (pointPreparation q).reduction (pointPreparation q).schema
        (pointPreparation q).refinement × (pointPreparation q).refinement.AnomalyCoordinate

/-- Every branch computes an existing source operation; no downstreamReply is
received as an input. Original Type-valued probe/authority receipts survive. -/
def downstreamReply (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) :
    (j : DownstreamQuestion q w) → DownstreamAnswer q w j
  | .residual u t => choiceProfile q u w t
  | .sourceAnomaly p => sourceAnLed y (pointPreparation q).assemble p
  | .standing => (standingEndpoints q w,standingObstruction q w)
  | .coordinate h => (sourceLedger q ⟨w,h⟩,residualLedger q ⟨w,h⟩,coordinate q ⟨w,h⟩)

abbrev Question (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) :=
  ProtocolQuestion (receivePoint q) (DownstreamQuestion q w)

def Answer (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) : Question q w → Type :=
  ProtocolAnswer (DownstreamAnswer q w)

def protocolReply (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) : (j : Question q w) → Answer q w j :=
  sourceProtocolReply (DownstreamAnswer q w) (downstreamReply q w)

/--558's charge branch is the BEFORE-input normalized audit view. The raw
original answer is retained separately; no downstream standing quotient is made. -/
def RawTap (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) : Question q w → Type
  | .inl r => NativeAnswer r
  | .inr _ => Unit

def rawTap (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) : (j : Question q w) → RawTap q w j
  | .inl r => originalVReply r
  | .inr _ => ()

def WholeAnswer (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) (j : Question q w) := RawTap q w j × Answer q w j

def execute (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) (j : Question q w) : WholeAnswer q w j :=
  (rawTap q w j,protocolReply q w j)

/-- Independent original per-branch meanings: actual E/V source readback,
actual568 raw reduced replies, source/standing obstruction neutrality, and the
actual licensed native-coordinate guard. This is NOT meaning=execute or a
quotient-exactness surrogate for original fullSR4 survival. -/
def NativeMeaning (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) : (j : Question q w) → WholeAnswer q w j → Prop
  | .inl r, x =>
      Quotient.mk ((modules V a).chargeSite.answerEq r.role r.query) x.1 = x.2 ∧
      x.2 = Quotient.mk ((modules V a).chargeSite.answerEq r.role r.query) (originalEReply r)
  | .inr (.residual u t), x => x.2 = (rawActual q u t,rawVaried q u t)
  | .inr (.sourceAnomaly p), x => x.2.1 = p ∧
      sourceObstruction x.2 = obstructionZero (SourceStandingCarrier y)
  | .inr .standing, x => x.2.1 = standingEndpoints q w ∧
      x.2.2 = obstructionZero (NativeNF q)
  | .inr (.coordinate h), x => x.2.1.1 = sourceProbe w ∧
      x.2.2.1.1 = refinedProbe q ⟨w,h⟩ ∧
      (pointPreparation q).refinement.anomalyEq.r x.2.2.2 (pointPreparation q).refinement.zero

/-- Finite CONSUMER closure of this concrete inventory, with original source
hypotheses explicit. It is not fullWit, all14 predicates or a source existence
certificate. Missing coordinate licenses cannot bypass the source branches. -/
theorem original_native_consumer_closed
    (q : OriginalSourceQualification g rest (programme n))
    (physicalAdmission : OriginalAssemblyStanding y (pointPreparation q).assemble)
    (w : PreparedChoice (pointPreparation q)) :
    ∀ j : Question q w, NativeMeaning q w j (execute q w j) := by
  intro j
  cases j with
  | inl r =>
      exact ⟨(canonical_charge_reply_matches_original_V r).symm,
        canonical_charge_reply_matches_original_E r⟩
  | inr j =>
      cases j with
      | residual u t =>
          change choiceProfile q u w t = (rawActual q u t,rawVaried q u t)
          calc
            choiceProfile q u w t = (nativeActual q u t,nativeVaried q u t) :=
              congrFun (original_choice_preserves_entire_ratio_profile physicalAdmission q u w) t
            _ = (rawActual q u t,rawVaried q u t) := by
              rw [native_actual_is_original_raw_reply,native_varied_is_original_raw_reply]
      | sourceAnomaly p =>
          exact ⟨rfl,original_A5_derives_source_AnLed_zero y (pointPreparation q).assemble
            physicalAdmission p⟩
      | standing => exact ⟨rfl,bare_standing_guard_from_original_source q physicalAdmission w⟩
      | coordinate h =>
          exact ⟨rfl,rfl,actual_coordinate_guard_from_original_source q physicalAdmission ⟨w,h⟩⟩

theorem every_original_operand_query_is_consumed
    (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) (f : SourceFeature (receivePoint q))
    (b : SourceOperand f) (r : LedgerRole) (t : (modules V a).chargeSite.Query r) :
    (execute q w (.inl ⟨f,b,r,t⟩)).2 =
      Quotient.mk ((modules V a).chargeSite.answerEq r t)
        ((modules V a).responseChargeRead (core V a c).A.val (operandUse f b).response r t) :=
  consumed_protocol_covers_every_source_operand_query (DownstreamAnswer q w) (downstreamReply q w) f b r t

theorem raw_charge_answer_is_retained
    (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) (r : NativeRequest (receivePoint q)) :
    (execute q w (.inl r)).1 = originalVReply r := rfl

/-- Every ORIGINAL admitted source probe has an exact executable request,
without a coordinateDomain argument or a successful-only filter. -/
theorem every_original_source_obstruction_request_is_evaluated
    (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) (p : OriginalProbe y) :
    (execute q w (.inr (.sourceAnomaly p))).2 =
      sourceAnLed y (pointPreparation q).assemble p := rfl

theorem original_source_obstruction_guard_is_covered
    (q : OriginalSourceQualification g rest (programme n))
    (physicalAdmission : OriginalAssemblyStanding y (pointPreparation q).assemble)
    (w : PreparedChoice (pointPreparation q)) (p : OriginalProbe y) :
    sourceObstruction (execute q w (.inr (.sourceAnomaly p))).2 =
      obstructionZero (SourceStandingCarrier y) :=
  (original_native_consumer_closed q physicalAdmission w (.inr (.sourceAnomaly p))).2

theorem bare_standing_request_is_evaluated_without_coordinate_domain
    (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) :
    (execute q w (.inr .standing)).2 = (standingEndpoints q w,standingObstruction q w) := rfl

theorem licensed_coordinate_reply_is_existing_complete_handoff
    (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q))
    (h : (pointPreparation q).refinement.AnomalyDomain (sourceChoice w).probe) :
    (execute q w (.inr (.coordinate h))).2 =
      (sourceLedger q ⟨w,h⟩,residualLedger q ⟨w,h⟩,coordinate q ⟨w,h⟩) := rfl

theorem failed_actual_consumer_condition_refutes_original_source_admission
    (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) (j : Question q w)
    (failed : ¬ NativeMeaning q w j (execute q w j)) :
    ¬ OriginalAssemblyStanding y (pointPreparation q).assemble := by
  intro physicalAdmission
  exact failed (original_native_consumer_closed q physicalAdmission w j)

def completeReadout (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) (j : Question q w) :=
  (j,(receivePoint q).parent.val.C,(receivePoint q).parent.val.Z,
    (receivePoint q).parent.val.V,(receivePoint q).parent.val.DefBase,w,execute q w j)

theorem consumer_readout_retains_original_source_point_payload_and_request
    (q : OriginalSourceQualification g rest (programme n))
    (w : PreparedChoice (pointPreparation q)) (j : Question q w) :
    (completeReadout q w j).1 = j ∧ (completeReadout q w j).2.2.1 = V.sourceZ ∧
    (completeReadout q w j).2.2.2.1 = V ∧
    (completeReadout q w j).2.2.2.2.1 = c.baseline ∧
    (completeReadout q w j).2.2.2.2.2.1 = w := ⟨rfl,rfl,rfl,rfl,rfl⟩
end AASC.SMJointConsumer
