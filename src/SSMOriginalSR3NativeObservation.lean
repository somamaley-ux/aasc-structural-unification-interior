import SSMOriginalSR3OperationObservation

/-! A4 Defs4.6/4.10, PSM3 Defs4.1-4.3/Th5.2 and original SR3 Def7.1.

Native reads below are the EXISTING Protocol.read at literal source frames.
They are not new callbacks and are not identified with higher extraction.
Actual Application and nativeStatus receipts construct their native support.
Input/factor reads need no successful application; output reads require an
actual retained application. No result selector or PairingValue lift occurs.

Both original ratio/conjugate operands and ALL original generated channels
are exposed. Original authority, complete-source interpretation, formation and
per-use receipts remain conditional inputs. This is NOT the full fifteen-column
SR3 comparison, invariant/tensor/dual standing, whole continuation transport,
the sixteen fixed predicates, fresh S3 qualification, or N2/root closure.
-/
namespace AASC.SMOriginalSR3NativeObservation
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMContextAlgebraicReader
  AASC.SMOriginalSR3CarrierIncidence AASC.SMOriginalSR3SourceExtraction
  AASC.SMOriginalSR3OperationObservation
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R) (x : AlgRefInput p) (g : SourceContext x.carriers)
  (a : x.carriers.AlgebraIndex)

def atFrame {site : SourceSite (programme p)}
    {ctx : ClassifiedContext k site.val.1 site.val.2} (u : At p x a site ctx) :
    SourceFrame R := ⟨site.val.1,site.val.2,ctx,u.original⟩

def representedFrame (u : RepresentedUse x.carriers) : SourceFrame R :=
  ⟨u.site.val.1,u.site.val.2,u.context,u.original⟩

theorem actual_application_boundary_is_read {s : SourceFrame R}
    {r : LedgerRole} {q : p.AD r} (app : Application p s r q) :
    (read p s r q).boundary app.boundary :=
  ⟨⟨app,⟨(p.boundaryEq r q).refl app.boundary⟩⟩⟩

def statusReceipt (s : SourceFrame R) (r : LedgerRole) (q : p.AD r)
    (b : p.Status r q) (h : p.StatusGraph s r q b) : StatusReceipt p s r q :=
  ⟨b,h⟩

theorem actual_status_is_read (s : SourceFrame R) (r : LedgerRole) (q : p.AD r)
    (b : p.Status r q) (h : p.StatusGraph s r q b) :
    (read p s r q).status b :=
  ⟨⟨statusReceipt p s r q b h,⟨(p.statusEq r q).refl b⟩⟩⟩

/-- One original quotient at every ORIGINAL admissible query. -/
def nativeProfile (s : SourceFrame R) :=
  fun (r : LedgerRole) (q : p.AD r) => Quotient.mk (replyEq p r q) (read p s r q)

def higherProfile {c : NativePort} {i : c.Input} (e : OriginalExtraction p c i) :=
  fun (r : LedgerRole) (q : p.AD r) => Quotient.mk (replyEq p r q) (observe p e r q)

theorem native_profile_exact (s t : SourceFrame R) :
    nativeProfile p s = nativeProfile p t ↔
      ∀ r q, (replyEq p r q).r (read p s r q) (read p t r q) := by
  constructor
  · intro h r q
    exact Quotient.exact (congrFun (congrFun h r) q)
  · intro h
    funext r q
    exact Quotient.sound (h r q)

theorem higher_profile_exact {c d : NativePort} {i : c.Input} {j : d.Input}
    (e : OriginalExtraction p c i) (f : OriginalExtraction p d j) :
    higherProfile p e = higherProfile p f ↔
      ∀ r q, (replyEq p r q).r (observe p e r q) (observe p f r q) := by
  constructor
  · intro h r q
    exact Quotient.exact (congrFun (congrFun h r) q)
  · intro h
    funext r q
    exact Quotient.sound (h r q)

/-- Ordered product: native and higher support are never unioned. -/
def inputProfile {c : NativePort} {i : c.Input}
    (s : SourceFrame R) (e : OriginalExtraction p c i) :=
  (nativeProfile p s,higherProfile p e)

theorem input_profile_exact {c d : NativePort} {i : c.Input} {j : d.Input}
    (s t : SourceFrame R) (e : OriginalExtraction p c i) (f : OriginalExtraction p d j) :
    inputProfile p s e = inputProfile p t f ↔
      (∀ r q, (replyEq p r q).r (read p s r q) (read p t r q)) ∧
      (∀ r q, (replyEq p r q).r (observe p e r q) (observe p f r q)) := by
  constructor
  · intro h
    exact ⟨(native_profile_exact p s t).mp (congrArg Prod.fst h),
      (higher_profile_exact p e f).mp (congrArg Prod.snd h)⟩
  · rintro ⟨hn,hh⟩
    exact Prod.ext ((native_profile_exact p s t).mpr hn)
      ((higher_profile_exact p e f).mpr hh)

/-- Input and actual result are separate native coordinates. -/
def resultProfile {c : NativePort} {i : c.Input}
    (input result : SourceFrame R) (e : OriginalExtraction p c i) :=
  (nativeProfile p input,inputProfile p result e)

theorem result_profile_exact {c d : NativePort} {i : c.Input} {j : d.Input}
    (si so ti tout : SourceFrame R) (e : OriginalExtraction p c i)
    (f : OriginalExtraction p d j) :
    resultProfile p si so e = resultProfile p ti tout f ↔
      (∀ r q, (replyEq p r q).r (read p si r q) (read p ti r q)) ∧
      ((∀ r q, (replyEq p r q).r (read p so r q) (read p tout r q)) ∧
      (∀ r q, (replyEq p r q).r (observe p e r q) (observe p f r q))) := by
  constructor
  · intro h
    exact ⟨(native_profile_exact p si ti).mp (congrArg Prod.fst h),
      (input_profile_exact p so tout e f).mp (congrArg Prod.snd h)⟩
  · rintro ⟨hi,ho⟩
    exact Prod.ext ((native_profile_exact p si ti).mpr hi)
      ((input_profile_exact p so tout e f).mpr ho)

def operationInputProfile (o : OperationDeclaration p x a)
    (i : (operationPort p x a o).Input)
    (e : OriginalExtraction p (operationPort p x a o) i) :=
  inputProfile p (atFrame p x a i) e

def operationResultProfile (o : OperationDeclaration p x a)
    (i : (operationPort p x a o).Input)
    (e : OriginalExtraction p (operationPort p x a o) i)
    {d : (operationPort p x a o).Domain i}
    (w : (operationPort p x a o).Receipt i d) :=
  resultProfile p (atFrame p x a i) (applicationFrame p w.native.1) e

theorem declared_boundary_is_read (o : OperationDeclaration p x a)
    (i : (operationPort p x a o).Input) {d : (operationPort p x a o).Domain i}
    (w : (operationPort p x a o).Receipt i d) :
    (read p (atFrame p x a i) o.role o.query).boundary w.native.1.boundary :=
  actual_application_boundary_is_read p w.native.1

theorem operation_occurrence_boundary_is_read (o : OperationDeclaration p x a)
    (u : OperationOccurrence p x a o) :
    (read p (atFrame p x a u.input) o.role o.query).boundary u.native.1.boundary :=
  actual_application_boundary_is_read p u.native.1

/-- There is deliberately no application/domain/success argument. -/
theorem operation_status_is_read (o : OperationDeclaration p x a)
    (u : StatusOccurrence p x a o) :
    (read p (atFrame p x a u.input) o.role o.query).status u.status :=
  actual_status_is_read p (atFrame p x a u.input) o.role o.query u.status u.native

def jointFactorProfile (j : JointDeclaration p x a) (f : JointInputs p x a j) :=
  fun i : j.Part => nativeProfile p (atFrame p x a (f i))

/-- Every actual factor is read even before an assembly application exists. -/
def jointInputProfile (j : JointDeclaration p x a) (f : JointInputs p x a j)
    (e : OriginalExtraction p (jointPort p x a j) f) :=
  (jointFactorProfile p x a j f,higherProfile p e)

/-- Factor, COMPUTED assembled input, actual output, and higher graph coordinates. -/
def jointResultProfile (j : JointDeclaration p x a) (f : JointInputs p x a j)
    (e : OriginalExtraction p (jointPort p x a j) f)
    (d : (jointPort p x a j).Domain f) (w : (jointPort p x a j).Receipt f d) :=
  (jointFactorProfile p x a j f,
    resultProfile p (atFrame p x a (jointApplicationInput p x a d))
      (applicationFrame p w.native.1) e)

theorem computed_joint_boundary_is_read (j : JointDeclaration p x a)
    (f : JointInputs p x a j) (d : (jointPort p x a j).Domain f)
    (w : (jointPort p x a j).Receipt f d) :
    (read p (atFrame p x a (jointApplicationInput p x a d))
      j.operation.role j.operation.query).boundary w.native.1.boundary :=
  actual_application_boundary_is_read p w.native.1

def mapInputProfile {u v : SourceSite (programme p)}
    {f : PartialMap (x.carriers.V a u) (x.carriers.V a v)}
    (m : SourceMap p x a u v f) (i : (mapPort p x a m).Input)
    (e : OriginalExtraction p (mapPort p x a m) i) :=
  inputProfile p (atFrame p x a i) e

def mapResultProfile {u v : SourceSite (programme p)}
    {f : PartialMap (x.carriers.V a u) (x.carriers.V a v)}
    (m : SourceMap p x a u v f) (i : (mapPort p x a m).Input)
    (e : OriginalExtraction p (mapPort p x a m) i)
    {d : (mapPort p x a m).Domain i} (w : (mapPort p x a m).Receipt i d) :=
  resultProfile p (atFrame p x a i) (applicationFrame p w.native.1) e

theorem map_boundary_is_read {u v : SourceSite (programme p)}
    {f : PartialMap (x.carriers.V a u) (x.carriers.V a v)}
    (m : SourceMap p x a u v f) (i : (mapPort p x a m).Input)
    {d : (mapPort p x a m).Domain i} (w : (mapPort p x a m).Receipt i d) :
    (read p (atFrame p x a i) m.role m.query).boundary w.native.1.boundary :=
  actual_application_boundary_is_read p w.native.1

theorem map_result_frame_is_computed_output {u v : SourceSite (programme p)}
    {f : PartialMap (x.carriers.V a u) (x.carriers.V a v)}
    (m : SourceMap p x a u v f) {i : (mapPort p x a m).Input}
    {d : (mapPort p x a m).Domain i} (w : (mapPort p x a m).Receipt i d) :
    applicationFrame p w.native.1 = atFrame p x a (mapOutput p x a m w) :=
  w.native.2.2.down

/-- Both actual native legs remain separate from heterogeneous pairing support.
No PairingValue -> original E conversion, scalar or successful pairing is needed. -/
def pairInputProfile (d : DualDeclaration p x a) (i : (pairPort p x a d).Input)
    (e : OriginalExtraction p (pairPort p x a d) i) :=
  (nativeProfile p (atFrame p x a i.left),
    inputProfile p (atFrame p x a i.right) e)

theorem native_difference_cannot_be_hidden_by_higher_support
    {c d : NativePort} {i : c.Input} {j : d.Input}
    (s t : SourceFrame R) (e : OriginalExtraction p c i)
    (f : OriginalExtraction p d j) (r : LedgerRole) (q : p.AD r)
    (b : p.BoundaryAnswer r q) (left : (read p s r q).boundary b)
    (right : ¬ (read p t r q).boundary b) :
    inputProfile p s e ≠ inputProfile p t f := by
  intro h
  have hn := ((input_profile_exact p s t e f).mp h).1 r q
  exact right ((hn.1 b).mp left)

variable {C : AbelianRefinement (SourceChargeSite p x g)}

/-- This is the original operand arity, not an added standing multiplicity. -/
def ChargeOperandIndex (u : ChargeOperand p x g C) : Type :=
  match u with
  | .ratio _ _ _ => Bool
  | .conjugate _ _ _ => Bool
  | .response _ _ => Unit
  | .normalization _ _ _ _ => Unit
  | .lattice _ _ _ _ => Unit
  | .neutral _ _ => Unit
  | .periodic _ _ => Unit

def chargeOperandRaw (u : ChargeOperand p x g C) :
    ChargeOperandIndex p x g u → (SourceChargeSite p x g).Raw :=
  match u with
  | .ratio l r _ => fun b => match b with | false => l | true => r
  | .conjugate l r _ => fun b => match b with | false => l | true => r
  | .response raw _ => fun _ => raw
  | .normalization raw _ _ _ => fun _ => raw
  | .lattice raw _ _ _ => fun _ => raw
  | .neutral raw _ => fun _ => raw
  | .periodic raw _ => fun _ => raw

def primaryOperandIndex (u : ChargeOperand p x g C) : ChargeOperandIndex p x g u :=
  match u with
  | .ratio _ _ _ => false
  | .conjugate _ _ _ => false
  | .response _ _ => ()
  | .normalization _ _ _ _ => ()
  | .lattice _ _ _ _ => ()
  | .neutral _ _ => ()
  | .periodic _ _ => ()

theorem original_primary_operand_retained (u : ChargeOperand p x g C) :
    chargeOperandRaw p x g u (primaryOperandIndex p x g u) =
      ChargeOperand.primary p x g u := by
  cases u <;> rfl

theorem ratio_second_operand_retained (l r : (SourceChargeSite p x g).Raw)
    (w : C.Ratio (AASC.SMChargeAttachment.chargeClass _ l)
      (AASC.SMChargeAttachment.chargeClass _ r)) :
    chargeOperandRaw p x g (.ratio l r w : ChargeOperand p x g C) true = r := rfl

theorem conjugate_second_operand_retained (l r : (SourceChargeSite p x g).Raw)
    (w : C.ConjCh (AASC.SMChargeAttachment.chargeClass _ l)
      (AASC.SMChargeAttachment.chargeClass _ r)) :
    chargeOperandRaw p x g (.conjugate l r w : ChargeOperand p x g C) true = r := rfl

def chargeOperandClass (u : ChargeOperand p x g C) (i : ChargeOperandIndex p x g u) :=
  AASC.SMChargeAttachment.chargeClass _ (chargeOperandRaw p x g u i)

def chargeOperandCoordinate (u : ChargeOperand p x g C) (i : ChargeOperandIndex p x g u) :=
  C.Q.Q (chargeOperandClass p x g u i)

/-- Original witnesses, normalization descriptions, lattice/readiness and all
other payload remain IN u; no witness is inferred from the numerical readout. -/
def chargeOperandProfile (u : ChargeOperand p x g C) :=
  fun i : ChargeOperandIndex p x g u =>
    (chargeOperandClass p x g u i,chargeOperandCoordinate p x g u i,
      nativeProfile p (chargeFrame p x g (chargeOperandRaw p x g u i)))

theorem ratio_second_native_read_retained (l r : (SourceChargeSite p x g).Raw)
    (w : C.Ratio (AASC.SMChargeAttachment.chargeClass _ l)
      (AASC.SMChargeAttachment.chargeClass _ r)) :
    nativeProfile p (chargeFrame p x g (chargeOperandRaw p x g
      (.ratio l r w : ChargeOperand p x g C) true)) =
      nativeProfile p (chargeFrame p x g r) := rfl

variable {Z : Type} {F : OriginalResidualCarriers (sourcePreparation g) Z}
  {full : OriginalFullV (sourcePreparation g) Z F} (s : FullSource p x g C full)

def channelContributionFrame (ch : s.anomalySchema.Channel full.sourceZ)
    (slot : s.anomalySchema.Slot full.sourceZ ch) : SourceFrame R :=
  representedFrame p x (s.anomalySchema.contribution full.sourceZ ch slot).represented

def channelContributionProfile (ch : s.anomalySchema.Channel full.sourceZ)
    (slot : s.anomalySchema.Slot full.sourceZ ch) :=
  nativeProfile p (channelContributionFrame p x g s ch slot)

def channelObstruction (ch : s.anomalySchema.Channel full.sourceZ) :=
  Quotient.mk s.anomalySchema.obstructionEq (s.anomalySchema.obstruction full.sourceZ ch)

def channelNeutral (ch : s.anomalySchema.Channel full.sourceZ) :=
  Quotient.mk s.anomalySchema.obstructionEq (s.anomalySchema.neutral full.sourceZ ch)

/-- The Channel index is the FULL original schema family. Obstruction/neutral
coordinates are present even when a channel has NO contribution slots. -/
def fullAnomalyProfile := fun ch : s.anomalySchema.Channel full.sourceZ =>
  (channelObstruction p x g s ch,channelNeutral p x g s ch,
    fun slot : s.anomalySchema.Slot full.sourceZ ch =>
      channelContributionProfile p x g s ch slot)

theorem every_original_channel_is_exposed (ch : s.anomalySchema.Channel full.sourceZ) :
    fullAnomalyProfile p x g s ch =
      (channelObstruction p x g s ch,channelNeutral p x g s ch,
        fun slot => channelContributionProfile p x g s ch slot) := rfl

theorem declared_channel_is_literal_restriction (n : (s.declarations a).Anomaly)
    (slot : s.anomalySchema.Slot full.sourceZ ((s.declarations a).anomaly n).channel) :
    channelContributionProfile p x g s ((s.declarations a).anomaly n).channel slot =
      nativeProfile p (representedFrame p x
        (s.anomalySchema.contribution full.sourceZ
          ((s.declarations a).anomaly n).channel slot).represented) := rfl

/-- This uses the ACTUAL retained Invocation's graph; an Invocation descriptor
alone is not a success. No output representative or selector is constructed. -/
theorem channel_native_application_is_read (ch : s.anomalySchema.Channel full.sourceZ)
    (slot : s.anomalySchema.Slot full.sourceZ ch)
    (out : R.E (s.anomalySchema.contribution full.sourceZ ch slot).sourceOperation.target.val.1
      (s.anomalySchema.contribution full.sourceZ ch slot).sourceOperation.target.val.2)
    (app : Invocation.nativeGraph p x
      (s.anomalySchema.contribution full.sourceZ ch slot).sourceOperation out) :
    (read p (channelContributionFrame p x g s ch slot)
      (s.anomalySchema.contribution full.sourceZ ch slot).sourceOperation.role
      (s.anomalySchema.contribution full.sourceZ ch slot).sourceOperation.query).boundary
      app.1.boundary := actual_application_boundary_is_read p app.1

end AASC.SMOriginalSR3NativeObservation
