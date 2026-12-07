import SSMOriginalChargeNeutral

/-! A4 Defs4.6-4.9/Th13.1/Cor13.2-13.4 -> PSM4 Def4.1,
Th7.1/Th8.2/Th14.1 clause1 -> actual SR4 CoordinateUse/558 readers.
Construct the canonical coordinate on the existing source quotient. Prove that
every lawful decoded coordinate is faithful on that quotient and that its
actual consumed coordinate kernel is EXACTLY the independent native V witness
profile. General decoded-coordinate changes preserve the SAME full source
reply and actual560 joint/ratio detection, without a multiplicative-unit or
same-coordinate-carrier premise. No new source law is assumed.

The original source-qualified p.C stays authoritative and unchanged. The
562 joined packet retains that Q as an operational view. No opaque whole
qualification is transported to an updated record, and no all-source physical
prescription, global normalization classification, optional feature existence,
or full SR4 survival follows. Joint ratio requests/witnesses remain retained;
their pairing output is not factored through two unary charge labels. -/
namespace AASC.SMChargeCoordinateView
open AASC.SMA5 AASC.SMChargeAttachment AASC.SMAbelianAction
set_option autoImplicit false
variable {I : Type} {D : I} {y : OriginalYD I D}

/-- Actual source-constructed coordinate; no numerical carrier/unit is input. -/
def canonicalCoordinate (site : ChargeWitnessSite y) : ChargeCoordinate site where
  Carrier := AASC.SMChargeAttachment.ChargeClass site
  Q := fun x => x
  read := fun x role q => chargeRead site role q x
  readback := fun _ _ _ => rfl

theorem source_classes_are_separated_by_all_original_reads (site : ChargeWitnessSite y)
    (x z : AASC.SMChargeAttachment.ChargeClass site)
    (h : ∀ role q, chargeRead site role q x = chargeRead site role q z) : x = z := by
  revert h
  refine Quotient.inductionOn₂ x z ?_
  intro a b same
  apply (source_charge_class_exact site a b).mpr
  intro role q
  exact Quotient.exact (same role q)

theorem every_lawful_coordinate_is_faithful (site : ChargeWitnessSite y)
    (Q : ChargeCoordinate site) : Function.Injective Q.Q := by
  intro x z same
  apply source_classes_are_separated_by_all_original_reads site x z
  intro role q
  exact (Q.readback x role q).symm.trans
    ((congrArg (fun a => Q.read a role q) same).trans (Q.readback z role q))

theorem coordinate_kernel_is_exact_original_witness_identity (site : ChargeWitnessSite y)
    (Q : ChargeCoordinate site) (a b : site.Raw) :
    Q.Q (chargeClass site a) = Q.Q (chargeClass site b) ↔ originalStanding site.answerEq site.rawRead a b := by
  constructor
  · intro h
    exact (source_charge_class_exact site a b).mp (every_lawful_coordinate_is_faithful site Q h)
  · intro h
    exact congrArg Q.Q ((source_charge_class_exact site a b).mpr h)

/-- Comparison is in the ORIGINAL answer quotient; Q0/Q1 carriers can differ. -/
theorem any_two_decoded_source_coordinates_agree (site : ChargeWitnessSite y)
    (Q0 Q1 : ChargeCoordinate site) (x : AASC.SMChargeAttachment.ChargeClass site)
    (role : LedgerRole) (q : site.Query role) :
    Q0.read (Q0.Q x) role q = Q1.read (Q1.Q x) role q :=
  (Q0.readback x role q).trans (Q1.readback x role q).symm

variable {m : SourceModules y} {c : ResponseCore m}

def nativeInputReply (u : CoreUse c) (role : LedgerRole) (q : m.chargeSite.Query role) :=
  m.responseChargeRead c.A.val u.response role q

def NativeInputStanding (u v : CoreUse c) : Prop :=
  ∀ role q, (m.chargeSite.answerEq role q).r (nativeInputReply u role q) (nativeInputReply v role q)

theorem consumed_coordinate_reply_is_actual_native (Q : ChargeCoordinate m.chargeSite)
    (u : CoreUse c) (role : LedgerRole) (q : m.chargeSite.Query role) :
    Q.read (Q.Q (inputCharge u)) role q =
      Quotient.mk (m.chargeSite.answerEq role q) (nativeInputReply u role q) :=
  (Q.readback _ role q).trans ((source_charge_readback m.chargeSite _ role q).trans
    (Quotient.sound (original_input_has_witness_comparison u role q)))

theorem source_class_identity_iff_independent_native_profile (u v : CoreUse c) :
    inputCharge u = inputCharge v ↔ NativeInputStanding u v := by
  constructor
  · intro same role q
    have source := (source_charge_class_exact m.chargeSite
      (m.responseCharge c.A.val u.response) (m.responseCharge c.A.val v.response)).mp same
    exact (m.chargeSite.answerEq role q).trans
      ((m.chargeSite.answerEq role q).symm (original_input_has_witness_comparison u role q))
      ((m.chargeSite.answerEq role q).trans (source role q)
        (original_input_has_witness_comparison v role q))
  · intro same
    apply (source_charge_class_exact m.chargeSite
      (m.responseCharge c.A.val u.response) (m.responseCharge c.A.val v.response)).mpr
    intro role q
    exact (m.chargeSite.answerEq role q).trans (original_input_has_witness_comparison u role q)
      ((m.chargeSite.answerEq role q).trans (same role q)
        ((m.chargeSite.answerEq role q).symm (original_input_has_witness_comparison v role q)))

theorem consumed_coordinate_kernel_is_exact_native_profile (Q : ChargeCoordinate m.chargeSite)
    (u v : CoreUse c) : Q.Q (inputCharge u) = Q.Q (inputCharge v) ↔ NativeInputStanding u v := by
  constructor
  · intro h
    exact (source_class_identity_iff_independent_native_profile u v).mp
      (every_lawful_coordinate_is_faithful m.chargeSite Q h)
  · intro h
    exact congrArg Q.Q ((source_class_identity_iff_independent_native_profile u v).mpr h)

theorem detected_native_witness_forbids_coordinate_collapse (Q : ChargeCoordinate m.chargeSite)
    (u v : CoreUse c) (role : LedgerRole) (q : m.chargeSite.Query role)
    (detected : ¬ (m.chargeSite.answerEq role q).r (nativeInputReply u role q) (nativeInputReply v role q)) :
    Q.Q (inputCharge u) ≠ Q.Q (inputCharge v) :=
  fun same => detected (((consumed_coordinate_kernel_is_exact_native_profile Q u v).mp same) role q)

variable {g : OriginalQualifications m} {p : RepresentationPoint m g}

/-- The ACTUAL mandatory CoordinateUse consumer of the authoritative C. -/
theorem original_coordinate_use_kernel_is_exact_native_profile (u v : CoordinateUse p) :
    coordinateValue u = coordinateValue v ↔ NativeInputStanding (coreUseFrom u) (coreUseFrom v) :=
  consumed_coordinate_kernel_is_exact_native_profile p.parent.val.C.val.Q (coreUseFrom u) (coreUseFrom v)

theorem original_coordinate_use_has_canonical_readback (u : CoordinateUse p)
    (role : LedgerRole) (q : m.chargeSite.Query role) :
    (canonicalCoordinate m.chargeSite).read
      ((canonicalCoordinate m.chargeSite).Q (inputCharge (coreUseFrom u))) role q =
      Quotient.mk (m.chargeSite.answerEq role q) (nativeInputReply (coreUseFrom u) role q) :=
  consumed_coordinate_reply_is_actual_native (canonicalCoordinate m.chargeSite) (coreUseFrom u) role q

variable {relative : AASC.SMRelativePresentation.OriginalRelativeSource p} {k : relative.Probe}

theorem actual_joint_reply_is_decoded_presentation_independent (Q0 Q1 : ChargeCoordinate m.chargeSite)
    (a : AASC.SMRelativePresentation.Application relative k)
    (role : LedgerRole) (q : m.chargeSite.Query role) :
    AASC.SMRelativePresentation.coordinateReply Q0 a role q =
      AASC.SMRelativePresentation.coordinateReply Q1 a role q :=
  (AASC.SMRelativePresentation.coordinate_joint_reply_matches_computed_native Q0 a role q).trans
    (AASC.SMRelativePresentation.coordinate_joint_reply_matches_computed_native Q1 a role q).symm

theorem actual_ratio_detection_is_decoded_presentation_independent (Q0 Q1 : ChargeCoordinate m.chargeSite)
    (w : AASC.SMRelativePresentation.RatioPresentation relative) :
    (AASC.SMRelativePresentation.coordinateReply Q0 w.actual w.role w.query ≠
      AASC.SMRelativePresentation.coordinateReply Q0 w.varied w.role w.query) ↔
    (AASC.SMRelativePresentation.coordinateReply Q1 w.actual w.role w.query ≠
      AASC.SMRelativePresentation.coordinateReply Q1 w.varied w.role w.query) := by
  rw [actual_joint_reply_is_decoded_presentation_independent Q0 Q1 w.actual w.role w.query,
    actual_joint_reply_is_decoded_presentation_independent Q0 Q1 w.varied w.role w.query]

theorem actual_ratio_witness_is_retained_by_canonical_coordinate
    (w : AASC.SMRelativePresentation.RatioPresentation relative) :
    AASC.SMRelativePresentation.coordinateReply (canonicalCoordinate m.chargeSite) w.actual w.role w.query ≠
      AASC.SMRelativePresentation.coordinateReply (canonicalCoordinate m.chargeSite) w.varied w.role w.query :=
  AASC.SMRelativePresentation.original_relative_change_remains_detected (canonicalCoordinate m.chargeSite) w

theorem joined_operational_view_retains_authoritative_Q
    (relative : AASC.SMRelativePresentation.OriginalRelativeSource p) (actions : ChargeActions (coreFrom p)) :
    (AASC.SMChargeNeutral.joinedWithNeutral relative actions).Q = p.parent.val.C.val.Q := rfl

theorem joined_coordinate_kernel_is_exact_native_profile
    (relative : AASC.SMRelativePresentation.OriginalRelativeSource p) (actions : ChargeActions (coreFrom p))
    (u v : CoordinateUse p) :
    (AASC.SMChargeNeutral.joinedWithNeutral relative actions).Q.Q (inputCharge (coreUseFrom u)) =
      (AASC.SMChargeNeutral.joinedWithNeutral relative actions).Q.Q (inputCharge (coreUseFrom v)) ↔
    NativeInputStanding (coreUseFrom u) (coreUseFrom v) :=
  consumed_coordinate_kernel_is_exact_native_profile
    (AASC.SMChargeNeutral.joinedWithNeutral relative actions).Q (coreUseFrom u) (coreUseFrom v)

end AASC.SMChargeCoordinateView
