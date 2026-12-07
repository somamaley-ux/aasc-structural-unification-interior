import SSMOriginalResidualRatio

/-! Restricted SR4 J2 ratio/residual guard covariance under the actual566
passive native programme. No held557 admission code is imported.
The whole dependent ratio witness AND its outer representation/product uses are
transported by proved equivalences. Type-valued variation/domain receipts are
not erased. The actual coded operations/readers are related to source detection.
The actual568 probe family/profile is pulled back along the constructed decoder;
no guard covariance equation is an input. Original source/complete-port/readout/
qualification inputs remain unchanged. Collapse can be lawful retirement: only
an asserted continued distinction is excluded, not automatic whole SR4 failure.
No physical algebra automorphism, independent primed recipe, total classifier,
full normalization skin, fullJ2/Kres/SR4/Stage5A/root claim. -/
namespace AASC.SMRatioResidualGuard
open AASC.SMA5 AASC.SMChargeAttachment AASC.SMAbelianAction
  AASC.SMAuthoritativeRatio AASC.SMPassiveRatio
set_option autoImplicit false
set_option maxHeartbeats 1500000

section WholeTokenTransport
variable {I : Type} {D : I} {y : OriginalYD I D}
  {m : SourceModules y} {c : ResponseCore m} {s : SourceRatioProgramme c}
  {T : CarrierCodes c} {k : s.Probe}

/-- Complete original dependent tail. Variation is Type-valued source data;
only the detection proof is lifted from Prop. No inner operand is substituted. -/
def WitnessTail (a b : SourceApplication s k) :=
  Σ _h : sourceVariation a b, Σ r : LedgerRole, Σ q : m.chargeSite.Query r,
    PLift (¬ (m.chargeSite.answerEq r q).r (sourceReply a r q) (sourceReply b r q))

def OriginalWitnessFields (s : SourceRatioProgramme c) :=
  Σ k : s.Probe, Σ a : SourceApplication s k, Σ b : SourceApplication s k, WitnessTail a b

/-- Coded applications are real566 operations; source variation and detection
are attached to their full decoded original fibres, never to chosen outcomes. -/
structure ViewWitness (T : CarrierCodes c) (s : SourceRatioProgramme c) where
  probe : s.Probe
  actual : ViewApplication T s probe
  varied : ViewApplication T s probe
  variation : viewVariation actual varied
  role : LedgerRole
  query : m.chargeSite.Query role
  detected : ¬ (m.chargeSite.answerEq role query).r
    (sourceReply (decodeApplication actual) role query)
    (sourceReply (decodeApplication varied) role query)

def ViewWitnessFields (T : CarrierCodes c) (s : SourceRatioProgramme c) :=
  Σ k : s.Probe, Σ a : ViewApplication T s k, Σ b : ViewApplication T s k,
    WitnessTail (decodeApplication a) (decodeApplication b)

def originalWitnessFieldsEquiv : OriginalRatioWitness s ≃ OriginalWitnessFields s where
  toFun w := ⟨w.probe,w.actual,w.varied,w.variation,w.role,w.query,⟨w.detected⟩⟩
  invFun w := ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2.1,w.2.2.2.2.2.2.down⟩
  left_inv w := by cases w; rfl
  right_inv w := by rcases w with ⟨k,a,b,h,r,q,⟨detected⟩⟩; rfl

def viewWitnessFieldsEquiv : ViewWitness T s ≃ ViewWitnessFields T s where
  toFun w := ⟨w.probe,w.actual,w.varied,w.variation,w.role,w.query,⟨w.detected⟩⟩
  invFun w := ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2.1,w.2.2.2.2.2.2.down⟩
  left_inv w := by cases w; rfl
  right_inv w := by rcases w with ⟨k,a,b,h,r,q,⟨detected⟩⟩; rfl

/-- Lifts the accepted exact APPLICATION equivalence through the FULL source
variation/query/detection fibre; the forward decoder uses both actual codes. -/
def decodeWitnessFields : ViewWitnessFields T s ≃ OriginalWitnessFields s :=
  Equiv.sigmaCongrRight fun k =>
    (Equiv.sigmaCongrRight fun a =>
      Equiv.sigmaCongrLeft (β := fun b => WitnessTail (decodeApplication a) b)
        (decodeApplicationEquiv (T := T) (s := s) (k := k))).trans
      (Equiv.sigmaCongrLeft (β := fun a => Σ b : SourceApplication s k, WitnessTail a b)
        (decodeApplicationEquiv (T := T) (s := s) (k := k)))

@[irreducible] def decodeWitnessEquiv : ViewWitness T s ≃ OriginalRatioWitness s :=
  viewWitnessFieldsEquiv.trans (decodeWitnessFields.trans originalWitnessFieldsEquiv.symm)

/-- Forward-only private codec equations: no traversal of inverse packages. -/
private theorem oldViewFields_apply_eq (w : ViewApplication T s k) :
    (AASC.SMPassiveRatio.viewFieldsEquiv (T := T) (s := s) (k := k)) w =
      ⟨w.i,w.j,w.v,w.w,w.receipts⟩ := rfl

private theorem oldSourceFields_symm_apply_eq (w : SourceFields s k) :
    (AASC.SMPassiveRatio.sourceFieldsEquiv (s := s) (k := k)).symm w =
      ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2⟩ := rfl

private theorem oldDecodeFields_apply_eq (w : ViewFields T s k) :
    (AASC.SMPassiveRatio.decodeFields (T := T) (s := s) (k := k)) w =
      ⟨w.1,w.2.1,(T w.1).symm w.2.2.1,(T w.2.1).symm w.2.2.2.1,w.2.2.2.2⟩ := by
  rfl

private theorem oldApplication_forward_eq (w : ViewApplication T s k) :
    (decodeApplicationEquiv (T := T) (s := s) (k := k)) w = decodeApplication w := by
  simp only [AASC.SMPassiveRatio.decodeApplicationEquiv, Equiv.trans_apply,
    oldViewFields_apply_eq, oldDecodeFields_apply_eq, oldSourceFields_symm_apply_eq,
    AASC.SMPassiveRatio.decodeApplication, ViewApplication.nativeDomain, ViewApplication.original]

private theorem viewWitnessFields_apply_eq (w : ViewWitness T s) :
    (viewWitnessFieldsEquiv (T := T) (s := s)) w =
      ⟨w.probe,w.actual,w.varied,w.variation,w.role,w.query,⟨w.detected⟩⟩ := rfl

private theorem originalWitnessFields_symm_apply_eq (w : OriginalWitnessFields s) :
    (originalWitnessFieldsEquiv (s := s)).symm w =
      ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2.1,w.2.2.2.2.2.2.down⟩ := rfl

private theorem decodeWitnessFields_apply_eq (w : ViewWitnessFields T s) :
    (decodeWitnessFields (T := T) (s := s)) w =
      ⟨w.1,decodeApplication w.2.1,decodeApplication w.2.2.1,w.2.2.2⟩ := by
  rfl

/-- Computational decoder: consumes both actual coded applications directly.
The independent equivalence proof package below is not unfolded to execute it. -/
def decodeWitness (w : ViewWitness T s) : OriginalRatioWitness s :=
  ⟨w.probe,decodeApplication w.actual,decodeApplication w.varied,w.variation,w.role,w.query,w.detected⟩

@[irreducible] def encodeWitness (w : OriginalRatioWitness s) : ViewWitness T s := decodeWitnessEquiv.symm w

/-- Checked forward equation; explicit projection simplification prevents eager
normalization of inverse proof packages while preserving their full fibre. -/
theorem decodeWitness_eq_equiv (w : ViewWitness T s) :
    decodeWitness w = decodeWitnessEquiv w := by
  simp only [decodeWitnessEquiv, Equiv.trans_apply,
    viewWitnessFields_apply_eq, decodeWitnessFields_apply_eq,
    originalWitnessFields_symm_apply_eq, decodeWitness]

theorem decode_encode_witness (w : OriginalRatioWitness s) :
    decodeWitness (encodeWitness (T := T) w) = w := by
  rw [decodeWitness_eq_equiv]
  unfold encodeWitness
  exact (decodeWitnessEquiv (T := T)).apply_symm_apply w

theorem encode_decode_witness (w : ViewWitness T s) :
    encodeWitness (decodeWitness w) = w := by
  rw [decodeWitness_eq_equiv]
  unfold encodeWitness
  exact (decodeWitnessEquiv (T := T)).symm_apply_apply w

theorem decoded_witness_consumes_both_coded_applications (w : ViewWitness T s) :
    (decodeWitness w).actual = decodeApplication w.actual ∧
    (decodeWitness w).varied = decodeApplication w.varied := ⟨rfl,rfl⟩

variable {g : OriginalQualifications m} {rest : OriginalChargeRest m.chargeSite}

/-- The ORIGINAL sourceRatio incidence on actual outer uses. It is not
replacement of either outer E/alpha/product receipt by canonical inner uses. -/
def UseIncidence (q : OriginalSourceQualification g rest s)
    (l r : RepresentationUse (receivePoint q)) (w : OriginalRatioWitness s) : Prop :=
  inputCharge (sourceInputUse w.actual.original.left) = responseChargeClass (receivePoint q) l.response ∧
  inputCharge (sourceInputUse w.actual.original.right) = responseChargeClass (receivePoint q) r.response

structure ViewRatioUse (T : CarrierCodes c) (q : OriginalSourceQualification g rest s) where
  left : RepresentationUse (receivePoint q)
  right : RepresentationUse (receivePoint q)
  witnessed : {w : ViewWitness T s // UseIncidence q left right (decodeWitness w)}

def OriginalUseFields (q : OriginalSourceQualification g rest s) :=
  Σ l : RepresentationUse (receivePoint q), Σ r : RepresentationUse (receivePoint q),
    {w : OriginalRatioWitness s // UseIncidence q l r w}

def ViewUseFields (T : CarrierCodes c) (q : OriginalSourceQualification g rest s) :=
  Σ l : RepresentationUse (receivePoint q), Σ r : RepresentationUse (receivePoint q),
    {w : ViewWitness T s // UseIncidence q l r (decodeWitness w)}

def originalUseFieldsEquiv (q : OriginalSourceQualification g rest s) :
    RatioUse (receivePoint q) ≃ OriginalUseFields q where
  toFun u := ⟨u.left,u.right,u.witnessed⟩
  invFun u := ⟨u.1,u.2.1,u.2.2⟩
  left_inv u := by cases u; rfl
  right_inv u := by rcases u with ⟨l,r,w⟩; rfl

def viewUseFieldsEquiv (q : OriginalSourceQualification g rest s) :
    ViewRatioUse T q ≃ ViewUseFields T q where
  toFun u := ⟨u.left,u.right,u.witnessed⟩
  invFun u := ⟨u.1,u.2.1,u.2.2⟩
  left_inv u := by cases u; rfl
  right_inv u := by rcases u with ⟨l,r,w⟩; rfl

def decodeIncidenceEquiv (q : OriginalSourceQualification g rest s)
    (l r : RepresentationUse (receivePoint q)) :
    {w : ViewWitness T s // UseIncidence q l r (decodeWitness w)} ≃
      {w : OriginalRatioWitness s // UseIncidence q l r w} where
  toFun w := ⟨decodeWitness w.val,w.property⟩
  invFun w := ⟨encodeWitness w.val,by simpa only [decode_encode_witness] using w.property⟩
  left_inv w := by apply Subtype.ext; exact encode_decode_witness w.val
  right_inv w := by apply Subtype.ext; exact decode_encode_witness w.val

def decodeUseFields (q : OriginalSourceQualification g rest s) : ViewUseFields T q ≃ OriginalUseFields q :=
  Equiv.sigmaCongrRight fun l => Equiv.sigmaCongrRight fun r => decodeIncidenceEquiv q l r

@[irreducible] def decodeUseEquiv (q : OriginalSourceQualification g rest s) :
    ViewRatioUse T q ≃ RatioUse (receivePoint q) :=
  (viewUseFieldsEquiv q).trans ((decodeUseFields q).trans (originalUseFieldsEquiv q).symm)

private theorem viewUseFields_apply_eq (q : OriginalSourceQualification g rest s)
    (u : ViewRatioUse T q) : (viewUseFieldsEquiv (T := T) q) u = ⟨u.left,u.right,u.witnessed⟩ := rfl

private theorem originalUseFields_symm_apply_eq (q : OriginalSourceQualification g rest s)
    (u : OriginalUseFields q) : (originalUseFieldsEquiv q).symm u = ⟨u.1,u.2.1,u.2.2⟩ := rfl

private theorem decodeIncidence_apply_eq (q : OriginalSourceQualification g rest s)
    (l r : RepresentationUse (receivePoint q))
    (w : {v : ViewWitness T s // UseIncidence q l r (decodeWitness v)}) :
    (decodeIncidenceEquiv (T := T) q l r) w = ⟨decodeWitness w.val,w.property⟩ := rfl

private theorem decodeUseFields_apply_eq (q : OriginalSourceQualification g rest s)
    (u : ViewUseFields T q) : (decodeUseFields (T := T) q) u =
      ⟨u.1,u.2.1,⟨decodeWitness u.2.2.val,u.2.2.property⟩⟩ := by
  rfl

/-- Computational full-token decoder; no canonical inner-operand substitute. -/
def decodeUse (q : OriginalSourceQualification g rest s) (u : ViewRatioUse T q) :
    RatioUse (receivePoint q) :=
  ⟨u.left,u.right,⟨decodeWitness u.witnessed.val,u.witnessed.property⟩⟩

@[irreducible] def encodeUse (q : OriginalSourceQualification g rest s)
    (u : RatioUse (receivePoint q)) : ViewRatioUse T q := (decodeUseEquiv q).symm u

theorem decodeUse_eq_equiv (q : OriginalSourceQualification g rest s) (u : ViewRatioUse T q) :
    decodeUse q u = decodeUseEquiv q u := by
  simp only [decodeUseEquiv, Equiv.trans_apply,
    viewUseFields_apply_eq, decodeUseFields_apply_eq, originalUseFields_symm_apply_eq, decodeUse]

theorem decode_encode_entire_ratio_use (q : OriginalSourceQualification g rest s)
    (u : RatioUse (receivePoint q)) : decodeUse q (encodeUse (T := T) q u) = u := by
  rw [decodeUse_eq_equiv]
  unfold encodeUse
  exact (decodeUseEquiv (T := T) q).apply_symm_apply u

theorem encode_decode_entire_ratio_use (q : OriginalSourceQualification g rest s)
    (u : ViewRatioUse T q) : encodeUse q (decodeUse q u) = u := by
  rw [decodeUse_eq_equiv]
  unfold encodeUse
  exact (decodeUseEquiv (T := T) q).symm_apply_apply u

theorem decoded_use_preserves_outer_uses (q : OriginalSourceQualification g rest s)
    (u : ViewRatioUse T q) : (decodeUse q u).left = u.left ∧ (decodeUse q u).right = u.right := ⟨rfl,rfl⟩

theorem decoded_use_consumes_actual_coded_witness (q : OriginalSourceQualification g rest s)
    (u : ViewRatioUse T q) : (decodeUse q u).witnessed.val = decodeWitness u.witnessed.val := rfl

/-- Actual566 conjugated programme/readers, not a supplied covariance law.
Source detection is transported using the original per-application realization. -/
theorem coded_programme_retains_source_detection (q : OriginalSourceQualification g rest s)
    (w : ViewWitness T s) :
    ¬ (m.chargeSite.answerEq w.role w.query).r
      (viewReply w.actual w.role w.query) (viewReply w.varied w.role w.query) := by
  intro same
  have ha := view_retains_independent_source_reply q w.actual w.role w.query
  have hb := view_retains_independent_source_reply q w.varied w.role w.query
  exact w.detected ((m.chargeSite.answerEq w.role w.query).trans ha
    ((m.chargeSite.answerEq w.role w.query).trans same
      ((m.chargeSite.answerEq w.role w.query).symm hb)))

end WholeTokenTransport

section OriginalResidualGuard
open AASC.SMPreparedSource AASC.SMResidualRatio
variable {I : Type} {D : I} {y : OriginalYD I D}
  {d : OriginalPreparation y} {P : OriginalProgramme d} {Z : Type}
  {R : OriginalRedChSignature d P} {o : OtherResidualCarriers d Z}
  {V : OriginalFullV d Z (sourceCarriers R o)}
  {a : OriginalModuleInputs (source d)} {c : OriginalCoreInputs (modules V a)}
  {n : OriginalNativeProgramme V a c}
  {g : OriginalQualifications (modules V a)} {rest : OriginalChargeRest (modules V a).chargeSite}
  {T : CarrierCodes (core V a c)}

/-- Inverse pullback of the ORIGINAL admitted568 family, including all typed
support/domain receipts. No successful-only restriction or chosen probe. -/
def PassiveProbe (q : OriginalSourceQualification g rest (programme n))
    (u : ViewRatioUse T q) := ResidualProbe q (decodeUse q u)

def passiveProfile (q : OriginalSourceQualification g rest (programme n))
    (u : ViewRatioUse T q) :=
  fun t : PassiveProbe q u => (nativeActual q (decodeUse q u) t,nativeVaried q (decodeUse q u) t)

def passiveProbeEquiv (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) : PassiveProbe q (encodeUse (T := T) q u) ≃ ResidualProbe q u := by
  change ResidualProbe q (decodeUse q (encodeUse (T := T) q u)) ≃ ResidualProbe q u
  rw [decode_encode_entire_ratio_use]

theorem passive_probe_coverage_iff_original (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) :
    Nonempty (PassiveProbe q (encodeUse (T := T) q u)) ↔ Nonempty (ResidualProbe q u) :=
  ⟨fun ⟨t⟩ => ⟨passiveProbeEquiv q u t⟩,fun ⟨t⟩ => ⟨(passiveProbeEquiv q u).symm t⟩⟩

/-- The WHOLE dependent actual/varied normalized reply profile, not equality
of selected coefficients or a Boolean result alone. -/
theorem passive_profile_is_entire_original_profile
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q)) :
    HEq (passiveProfile q (encodeUse (T := T) q u))
      (fun t : ResidualProbe q u => (nativeActual q u t,nativeVaried q u t)) := by
  change HEq (fun t : ResidualProbe q (decodeUse q (encodeUse (T := T) q u)) =>
    (nativeActual q (decodeUse q (encodeUse (T := T) q u)) t,
      nativeVaried q (decodeUse q (encodeUse (T := T) q u)) t)) _
  rw [decode_encode_entire_ratio_use]

/-- Exact existing568 predicates, reindexed by the constructed full decoder.
These are not total classification functions and need not hold for a candidate. -/
def PassiveDistinction (q : OriginalSourceQualification g rest (programme n))
    (u : ViewRatioUse T q) := NativeDistinction q (decodeUse q u)

def PassiveCollapse (q : OriginalSourceQualification g rest (programme n))
    (u : ViewRatioUse T q) : Prop := NativeCollapse q (decodeUse q u)

def passiveDistinctionEquiv (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) :
    PassiveDistinction q (encodeUse (T := T) q u) ≃ NativeDistinction q u := by
  change NativeDistinction q (decodeUse q (encodeUse (T := T) q u)) ≃ NativeDistinction q u
  rw [decode_encode_entire_ratio_use]

/-- Guard for a claim of CONTINUED residual distinction, not wholeKres/SR4.
A lawful reduction may instead retire the feature with full-collapse evidence. -/
def continuedDistinctionGuard (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) : Prop := Nonempty (NativeDistinction q u)

def passiveContinuedDistinctionGuard (q : OriginalSourceQualification g rest (programme n))
    (u : ViewRatioUse T q) : Prop := Nonempty (PassiveDistinction q u)

theorem passive_continued_distinction_guard_iff_original
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q)) :
    passiveContinuedDistinctionGuard q (encodeUse (T := T) q u) ↔ continuedDistinctionGuard q u :=
  ⟨fun ⟨w⟩ => ⟨passiveDistinctionEquiv q u w⟩,
    fun ⟨w⟩ => ⟨(passiveDistinctionEquiv q u).symm w⟩⟩

theorem passive_collapse_guard_iff_original
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q)) :
    PassiveCollapse q (encodeUse (T := T) q u) ↔ NativeCollapse q u := by
  unfold PassiveCollapse
  rw [decode_encode_entire_ratio_use]

theorem passive_positive_claim_rejection_iff_original
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q)) :
    ¬ passiveContinuedDistinctionGuard q (encodeUse (T := T) q u) ↔ ¬ continuedDistinctionGuard q u :=
  not_congr (passive_continued_distinction_guard_iff_original q u)

theorem original_raw_collapse_blocks_passive_continued_distinction
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q))
    (h : RawCollapse q u) : ¬ passiveContinuedDistinctionGuard q (encodeUse (T := T) q u) := by
  intro claimed
  have original := (passive_continued_distinction_guard_iff_original q u).mp claimed
  rcases original with ⟨w⟩
  exact native_distinction_excludes_full_collapse q u w
    ((residual_collapse_iff_all_original_raw_probes_agree q u).mpr h)

/-- The point and fullV remain literally original; coded operations, decoder,
actual original family and guard profile travel together for this exact token. -/
def passiveGuardReadout (q : OriginalSourceQualification g rest (programme n))
    (u : RatioUse (receivePoint q)) :=
  (u,(receivePoint q).parent.val.V,encodeUse (T := T) q u,
    passiveProfile q (encodeUse (T := T) q u))

theorem passive_guard_readout_retains_same_point_fullV_and_token
    (q : OriginalSourceQualification g rest (programme n)) (u : RatioUse (receivePoint q)) :
    (receivePoint q).parent.val.C = ⟨authoritativeCharge rest (programme n),q.psm4⟩ ∧
    (passiveGuardReadout (T := T) q u).1 = u ∧
    (passiveGuardReadout (T := T) q u).2.1 = V := ⟨rfl,rfl,rfl⟩

end OriginalResidualGuard
end AASC.SMRatioResidualGuard
