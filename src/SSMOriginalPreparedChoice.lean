import SSMRatioResidualGuard

/-! Original J5 source-choice binding at the actual prepared source.
Primitive same-test/gauge/load/vacuum/br witnesses are original inputs. The
actual left occurrence, right retained candidate/NF and entire fixed original
ratio-residual reply profile are constructed. No desired NF/profile equation,
new right fullV/qualification, choice selector or total classifier is supplied. -/
namespace AASC.SMPreparedChoice
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment AASC.SMAuthoritativeRatio
  AASC.SMPassiveRatio AASC.SMPreparedSource AASC.SMResidualRatio AASC.SMRatioResidualGuard
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}

/-- Original unphysical source-choice operation based at d's ACTUAL formation
and raw br witness. All local/gauge/domain and Type-valued response receipts
are retained. The desired NF/reader equalities do not occur among these fields. -/
structure PreparedChoice (d : OriginalPreparation y) where
  kind : SourceChoiceKind
  rightAssembly : OriginalAssembly d.formation.1
  gauge : OriginalGaugeFamily d.formation.2 rightAssembly
  sameDomain : OriginalSameDomain d.formation.2 rightAssembly
  rightVacuum : VacuumPresentation d.vacuum
  rightRepresentation : d.reduction.RepRaw
  rightCharge : d.reduction.ChargeRaw
  rightWitness : d.reduction.response rightVacuum.context.profile
    ⟨d.formation.1,rightAssembly⟩ rightRepresentation rightCharge
  originalChoice : d.reduction.originalChoice kind d.actual.vacuum rightVacuum
    ⟨d.formation.1,d.formation.2,rightAssembly,gauge,sameDomain⟩
    d.actual.representation d.actual.charge d.actual.witness
    rightRepresentation rightCharge rightWitness

variable {d : OriginalPreparation y}

def sourceProbe (w : PreparedChoice d) : OriginalProbe y :=
  ⟨d.formation.1,d.formation.2,w.rightAssembly,w.gauge,w.sameDomain⟩

def sourceChoice (w : PreparedChoice d) : SourceChoiceChange d.reduction where
  kind := w.kind
  source := sourceProbe w
  leftVacuum := d.actual.vacuum
  rightVacuum := w.rightVacuum
  leftRepresentation := d.actual.representation
  leftCharge := d.actual.charge
  leftWitness := d.actual.witness
  rightRepresentation := w.rightRepresentation
  rightCharge := w.rightCharge
  rightWitness := w.rightWitness
  witness := w.originalChoice

/-- This is an equality of entire occurrences, including the actual Type-valued
br witness, not equality of a selected charge coordinate. -/
theorem constructed_left_occurrence_is_actual_preparation (w : PreparedChoice d) :
    leftOccurrence (sourceChoice w).probe = occurrence d := rfl

theorem source_probe_is_same_original_test_and_assembly (w : PreparedChoice d) :
    (sourceProbe w).test = d.formation.1 ∧
    (sourceProbe w).left = d.formation.2 := ⟨rfl,rfl⟩

def rightOccurrence (w : PreparedChoice d) : Occurrence d.reduction :=
  AASC.SMA6.rightOccurrence (sourceChoice w).probe

def rightRetained (w : PreparedChoice d) :
    d.refinement.Retained (presentResidual d.reduction (rightOccurrence w)) :=
  (d.refinement.retainedChoiceInvariant (sourceChoice w)).mp d.retained

def rightCandidate (w : PreparedChoice d) :
    RefinedCandidate d.reduction d.schema d.refinement :=
  ⟨presentResidual d.reduction (rightOccurrence w),rightRetained w⟩

def rightNormalForm (w : PreparedChoice d) :
    RefinedNormalForm d.reduction d.schema d.refinement :=
  normalizeRefined d.reduction d.schema d.refinement (rightCandidate w)

/-- Original source assembly standing + the original admitted reduction prove
normal-form invariance. Equality is not a field of PreparedChoice. -/
theorem actual_normal_form_equals_computed_choice
    (physicalAdmission : OriginalAssemblyStanding y d.assemble) (w : PreparedChoice d) :
    residual d = rightNormalForm w :=
  refined_original_choices_add_no_standing d.reduction d.schema d.admitted
    d.refinement physicalAdmission (sourceChoice w) d.retained

theorem original_choice_preserves_actual_branch (w : PreparedChoice d) :
    d.reduction.branchEq.r
      (d.reduction.branch d.actual.vacuum.context.profile d.formation
        d.actual.representation d.actual.charge d.actual.witness)
      (d.reduction.branch w.rightVacuum.context.profile
        ⟨d.formation.1,w.rightAssembly⟩ w.rightRepresentation w.rightCharge w.rightWitness) :=
  d.reduction.choiceBranch w.kind d.actual.vacuum w.rightVacuum (sourceProbe w)
    d.actual.representation d.actual.charge d.actual.witness
    w.rightRepresentation w.rightCharge w.rightWitness w.originalChoice

section OriginalRatioPort
variable {P : OriginalProgramme d} {Z : Type}
  {R : OriginalRedChSignature d P} {o : OtherResidualCarriers d Z}
  {V : OriginalFullV d Z (sourceCarriers R o)}
  {a : OriginalModuleInputs (source d)} {c : OriginalCoreInputs (modules V a)}
  {n : OriginalNativeProgramme V a c}
  {g : OriginalQualifications (modules V a)} {rest : OriginalChargeRest (modules V a).chargeSite}
  {T : CarrierCodes (core V a c)}

/-- The SAME original whole RedCh port, complete probe family and full token
actively read an NF. No alternative preparation or right-hand fullV is chosen. -/
def ratioProfileAtNF (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q))
    (x : RefinedNormalForm d.reduction d.schema d.refinement) :=
  fun t : ResidualProbe q u =>
    (actualDecode (receivePoint q).parent.val.V.redCh (sourceVariationOf q u) t
      (normalChargeReply d ((receivePoint q).parent.val.V.redCh.actualQuery (sourceVariationOf q u) t) x),
     variedDecode (receivePoint q).parent.val.V.redCh (sourceVariationOf q u) t
      (normalChargeReply d ((receivePoint q).parent.val.V.redCh.variedQuery (sourceVariationOf q u) t) x))

theorem actual_profile_is_original_whole_ratio_profile
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q)) :
    ratioProfileAtNF q u (nfProjection (receivePoint q).parent.val.V) =
      (fun t : ResidualProbe q u => (nativeActual q u t,nativeVaried q u t)) := rfl

def choiceProfile (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) (w : PreparedChoice d) :=
  ratioProfileAtNF q u (rightNormalForm w)

theorem original_choice_preserves_entire_ratio_profile
    (physicalAdmission : OriginalAssemblyStanding y d.assemble)
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q))
    (w : PreparedChoice d) : choiceProfile q u w =
      (fun t : ResidualProbe q u => (nativeActual q u t,nativeVaried q u t)) := by
  unfold choiceProfile
  rw [← actual_normal_form_equals_computed_choice physicalAdmission w]
  rfl

def ChoiceDistinction (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) (w : PreparedChoice d) :=
  {t : ResidualProbe q u // (choiceProfile q u w t).1 ≠ (choiceProfile q u w t).2}

def ChoiceCollapse (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) (w : PreparedChoice d) : Prop :=
  ∀ t : ResidualProbe q u, (choiceProfile q u w t).1 = (choiceProfile q u w t).2

def choiceDistinctionEquiv (physicalAdmission : OriginalAssemblyStanding y d.assemble)
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q))
    (w : PreparedChoice d) : ChoiceDistinction q u w ≃ NativeDistinction q u := by
  unfold ChoiceDistinction NativeDistinction
  rw [original_choice_preserves_entire_ratio_profile physicalAdmission q u w]

theorem original_choice_preserves_continued_distinction_guard
    (physicalAdmission : OriginalAssemblyStanding y d.assemble)
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q))
    (w : PreparedChoice d) : Nonempty (ChoiceDistinction q u w) ↔ continuedDistinctionGuard q u :=
  ⟨fun ⟨t⟩ => ⟨choiceDistinctionEquiv physicalAdmission q u w t⟩,
    fun ⟨t⟩ => ⟨(choiceDistinctionEquiv physicalAdmission q u w).symm t⟩⟩

theorem original_choice_preserves_full_collapse_guard
    (physicalAdmission : OriginalAssemblyStanding y d.assemble)
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q))
    (w : PreparedChoice d) : ChoiceCollapse q u w ↔ NativeCollapse q u := by
  unfold ChoiceCollapse NativeCollapse
  rw [original_choice_preserves_entire_ratio_profile physicalAdmission q u w]

/-- Composition with accepted569, not a new passive covariance premise. -/
theorem passive_profile_agrees_with_computed_source_choice
    (physicalAdmission : OriginalAssemblyStanding y d.assemble)
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q))
    (w : PreparedChoice d) :
    HEq (passiveProfile q (encodeUse (T := T) q u)) (choiceProfile q u w) :=
  (passive_profile_is_entire_original_profile (T := T) q u).trans
    (heq_of_eq (original_choice_preserves_entire_ratio_profile physicalAdmission q u w).symm)

theorem original_raw_collapse_blocks_choice_continued_distinction
    (physicalAdmission : OriginalAssemblyStanding y d.assemble)
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q))
    (w : PreparedChoice d) (h : RawCollapse q u) : ¬ Nonempty (ChoiceDistinction q u w) := by
  intro claimed
  rcases (original_choice_preserves_continued_distinction_guard physicalAdmission q u w).mp claimed with ⟨t⟩
  exact native_distinction_excludes_full_collapse q u t
    ((residual_collapse_iff_all_original_raw_probes_agree q u).mpr h)

def choiceReadout (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) (w : PreparedChoice d) :=
  (u,(receivePoint q).parent.val.V,sourceChoice w,rightNormalForm w,choiceProfile q u w)

theorem readout_retains_original_token_fullV_and_actual_source
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q))
    (w : PreparedChoice d) : (choiceReadout q u w).1 = u ∧
      (choiceReadout q u w).2.1 = V ∧
      leftOccurrence (choiceReadout q u w).2.2.1.probe = occurrence d := ⟨rfl,rfl,rfl⟩

end OriginalRatioPort
end AASC.SMPreparedChoice
