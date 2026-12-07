import SSMContextActionDescent

/-! Original request-incidence diagnostics, CSP-R Eq7/Prop2.2/Lem2.3.
The original Protocol.Domain is retained independently of actual Application and
StatusGraph. Compute its inhabitance and the WHOLE original reply; receive no
finished diagnostic callback or comparison. Quotients stay at one fixed original
U/particle/classified-context fibre. Output ports evaluate actual native result
frames without identifying contexts. Request incidence is neither physical
licensing nor successful action availability. Missing incidence is not failure
or zero. Original status labels and all their witnesses stay original. Full
post-operation contextual coverage, WV-domain fidelity, physical authority,
PSM6-induced RedRep and Mraw remain separate obligations. -/
namespace AASC.SMOperationDiagnostics
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMContextActionDescent
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}

def localFrame {U : y.roles.Domain} {pi : k.ParticleClass U}
    (ctx : ClassifiedContext k U pi) (e : R.E U pi) : SourceFrame R :=
  ⟨U, pi, ctx, e⟩

variable (p : Protocol R)

structure DiagnosticReply (r : LedgerRole) (q : p.AD r) where
  admittedRequest : Prop
  reply : Reply p r q

def diagnosticEq (r : LedgerRole) (q : p.AD r) : Setoid (DiagnosticReply p r q) where
  r := fun a b => (a.admittedRequest ↔ b.admittedRequest) ∧ (replyEq p r q).r a.reply b.reply
  iseqv := ⟨fun _ => ⟨Iff.rfl, (replyEq p r q).refl _⟩,
    fun h => ⟨h.1.symm, (replyEq p r q).symm h.2⟩,
    fun h g => ⟨h.1.trans g.1, (replyEq p r q).trans h.2 g.2⟩⟩

def diagnosticRead (s : SourceFrame R) (r : LedgerRole) (q : p.AD r) :
    DiagnosticReply p r q where
  admittedRequest := Nonempty (p.Domain s r q)
  reply := read p s r q

abbrev DiagnosticRecord := (r : LedgerRole) → (q : p.AD r) → Quotient (diagnosticEq p r q)

variable {U : y.roles.Domain} {pi : k.ParticleClass U}
  (ctx : ClassifiedContext k U pi)

/-- Same intrinsic context only; not a quotient of arbitrary source frames. -/
def diagnosticSetoid : Setoid (R.E U pi) where
  r := fun e e' => ∀ r q, (diagnosticEq p r q).r
    (diagnosticRead p (localFrame ctx e) r q) (diagnosticRead p (localFrame ctx e') r q)
  iseqv := ⟨fun _ r q => (diagnosticEq p r q).refl _,
    fun h r q => (diagnosticEq p r q).symm (h r q),
    fun h g r q => (diagnosticEq p r q).trans (h r q) (g r q)⟩

def diagnosticRecord (e : R.E U pi) : DiagnosticRecord p :=
  fun r q => Quotient.mk (diagnosticEq p r q) (diagnosticRead p (localFrame ctx e) r q)

theorem record_equality_is_exact_original_kernel (e e' : R.E U pi) :
    diagnosticRecord p ctx e = diagnosticRecord p ctx e' ↔ (diagnosticSetoid p ctx).r e e' := by
  constructor
  · intro h r q
    exact Quotient.exact (congrArg (fun f : DiagnosticRecord p => f r q) h)
  · intro h
    exact funext (fun r => funext (fun q => Quotient.sound (h r q)))

theorem kernel_retains_whole_original_diagnostics (e e' : R.E U pi) :
    (diagnosticSetoid p ctx).r e e' ↔
      (∀ r q, Nonempty (p.Domain (localFrame ctx e) r q) ↔
        Nonempty (p.Domain (localFrame ctx e') r q)) ∧
      (∀ r q, (replyEq p r q).r (read p (localFrame ctx e) r q)
        (read p (localFrame ctx e') r q)) :=
  ⟨fun h => ⟨fun r q => (h r q).1, fun r q => (h r q).2⟩,
    fun h r q => ⟨h.1 r q, h.2 r q⟩⟩

def diagnosticClassRead (r : LedgerRole) (q : p.AD r) :
    Quotient (diagnosticSetoid p ctx) → Quotient (diagnosticEq p r q) :=
  Quotient.lift (fun e => Quotient.mk _ (diagnosticRead p (localFrame ctx e) r q))
    (fun _ _ h => Quotient.sound (h r q))

def domainOnClass (r : LedgerRole) (q : p.AD r) :
    Quotient (diagnosticSetoid p ctx) → Prop :=
  Quotient.lift (fun e => Nonempty (p.Domain (localFrame ctx e) r q))
    (fun _ _ h => propext (h r q).1)

def boundaryOnClass (r : LedgerRole) (q : p.AD r) (b : p.BoundaryAnswer r q) :
    Quotient (diagnosticSetoid p ctx) → Prop :=
  Quotient.lift (fun e => (read p (localFrame ctx e) r q).boundary b)
    (fun _ _ h => propext ((h r q).2.1 b))

def statusOnClass (r : LedgerRole) (q : p.AD r) (b : p.Status r q) :
    Quotient (diagnosticSetoid p ctx) → Prop :=
  Quotient.lift (fun e => (read p (localFrame ctx e) r q).status b)
    (fun _ _ h => propext ((h r q).2.2 b))

theorem quotient_domain_is_original_request_incidence (e : R.E U pi)
    (r : LedgerRole) (q : p.AD r) :
    domainOnClass p ctx r q (Quotient.mk _ e) ↔ Nonempty (p.Domain (localFrame ctx e) r q) := Iff.rfl

theorem quotient_boundary_is_original_application_graph (e : R.E U pi)
    (r : LedgerRole) (q : p.AD r) (b : p.BoundaryAnswer r q) :
    boundaryOnClass p ctx r q b (Quotient.mk _ e) ↔
      Nonempty (Σ a : Application p (localFrame ctx e) r q,
        PLift ((p.boundaryEq r q).r a.boundary b)) := Iff.rfl

theorem quotient_status_is_original_status_graph (e : R.E U pi)
    (r : LedgerRole) (q : p.AD r) (b : p.Status r q) :
    statusOnClass p ctx r q b (Quotient.mk _ e) ↔
      Nonempty (Σ a : StatusReceipt p (localFrame ctx e) r q,
        PLift ((p.statusEq r q).r a.status b)) := Iff.rfl

theorem differing_original_request_incidence_separates_classes
    (e e' : R.E U pi) (r : LedgerRole) (q : p.AD r)
    (h : ¬ (Nonempty (p.Domain (localFrame ctx e) r q) ↔
      Nonempty (p.Domain (localFrame ctx e') r q))) :
    Quotient.mk (diagnosticSetoid p ctx) e ≠ Quotient.mk (diagnosticSetoid p ctx) e' :=
  fun heq => h ((Quotient.exact heq) r q).1

def forgetReplyClass (r : LedgerRole) (q : p.AD r) :
    Quotient (diagnosticEq p r q) → Quotient (replyEq p r q) :=
  Quotient.map DiagnosticReply.reply (fun _ _ h => h.2)

def forgetLocalRecord : Quotient (diagnosticSetoid p ctx) → ResponseRecord p :=
  Quotient.lift (fun e => sourceRecord p (localFrame ctx e))
    (fun _ _ h => funext (fun r => funext (fun q => Quotient.sound (h r q).2)))

theorem forgetful_readback_keeps_whole_original_reply
    (z : Quotient (diagnosticSetoid p ctx)) (r : LedgerRole) (q : p.AD r) :
    forgetReplyClass p r q (diagnosticClassRead p ctx r q z) = forgetLocalRecord p ctx z r q := by
  induction z using Quotient.inductionOn with | h e => rfl

theorem actual_domain_receipt_witnesses_readback (e : R.E U pi) (r : LedgerRole) (q : p.AD r)
    (d : p.Domain (localFrame ctx e) r q) :
    domainOnClass p ctx r q (Quotient.mk _ e) := ⟨d⟩

theorem actual_application_retains_its_request (e : R.E U pi) (r : LedgerRole) (q : p.AD r)
    (a : Application p (localFrame ctx e) r q) :
    domainOnClass p ctx r q (Quotient.mk _ e) := ⟨a.domain⟩

variable (G : NativeFamily (programme p))

/-- Same complete NativeRep and actual result context; no source-section choice. -/
def outputDiagnosticPort : AASC.SMWholeResidualClass.Port (NativeRep G) where
  Probe := Σ r, p.AD r
  Answer := fun q => DiagnosticReply p q.1 q.2
  answerEq := fun q => diagnosticEq p q.1 q.2
  read := fun rep q => diagnosticRead p (outputFrame p G rep) q.1 q.2

theorem output_port_domain_is_same_original_request (rep : NativeRep G)
    (r : LedgerRole) (q : p.AD r) :
    ((outputDiagnosticPort p G).read rep ⟨r,q⟩).admittedRequest ↔
      Nonempty (p.Domain (outputFrame p G rep) r q) := Iff.rfl

theorem output_port_forgets_to_same_whole_source_reply (rep : NativeRep G)
    (r : LedgerRole) (q : p.AD r) :
    ((outputDiagnosticPort p G).read rep ⟨r,q⟩).reply =
      (sourceWitnessPort p G).read rep ⟨r,q⟩ := rfl

theorem output_quotient_reply_forgets_to_original_port (rep : NativeRep G)
    (r : LedgerRole) (q : p.AD r) :
    forgetReplyClass p r q ((outputDiagnosticPort p G).reply rep ⟨r,q⟩) =
      (sourceWitnessPort p G).reply rep ⟨r,q⟩ := rfl

theorem output_port_retains_status_without_application (rep : NativeRep G)
    (r : LedgerRole) (q : p.AD r) (a : StatusReceipt p (outputFrame p G rep) r q) :
    ((outputDiagnosticPort p G).read rep ⟨r,q⟩).reply.status a.status :=
  actual_source_status_is_reported p _ _ _ a

end AASC.SMOperationDiagnostics
