import SSMOriginalPeriodicCharacter

/-! Original PSM4 source-lattice output -> actual native lattice operation port.
Entry/Member/Ready and all operations are projections of the FIXED WHOLE actual
qualified original source object. No arbitrary finite set/label or weak readout
law certifies lattice readiness. Original source origin/qualification/local finite
witness-presentability/completeness remain inputs at their original hypotheses.
Native operations/readouts/membership below are derived. No full SR4Klat claim:
the lattice-specific A5/RedCh incidence maps are separate original obligations.
-/
namespace AASC.SMLatticeSource
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment AASC.SMAbelianAction
  AASC.SMAuthoritativeRatio AASC.SMAuthoritativeNormalization AASC.SMPreparedSource
  AASC.SMResidualRatio AASC.SMSourceChargeInput AASC.SMA4Origin AASC.SMA4Retention
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {m : SourceModules y} {c : ResponseCore m}

inductive OperationKind where | neutral | dual | composition

/-- Exact original arities; no dummy operand represents a nullary/unary action. -/
def Operand : OperationKind → Type
  | .neutral => Empty
  | .dual => Unit
  | .composition => Bool

/-- Original heterogeneous source operations and their licensed PSM3 native
halves. Admission and both domain graphs precede any membership/readout test.
Output index may depend on actual source operand indices. No all-pairs closure.
-/
structure OperationProgramme (c : ResponseCore m) where
  Operation : OperationKind → Type
  admission : (k : OperationKind) → Operation k → Type
  outputIndex : (k : OperationKind) → Operation k →
    (Operand k → m.responseSource.ParticleLocalIndex) → m.responseSource.ParticleLocalIndex
  SourceDomain : (k : OperationKind) → (op : Operation k) →
    (indices : Operand k → m.responseSource.ParticleLocalIndex) →
    ((s : Operand k) → m.responseSource.E (indices s)) → Type
  sourceOperation : (k : OperationKind) → (op : Operation k) →
    (indices : Operand k → m.responseSource.ParticleLocalIndex) →
    (inputs : (s : Operand k) → m.responseSource.E (indices s)) →
    SourceDomain k op indices inputs → m.responseSource.E (outputIndex k op indices)
  NativeDomain : (k : OperationKind) → (op : Operation k) →
    (indices : Operand k → m.responseSource.ParticleLocalIndex) →
    ((s : Operand k) → m.V c.A.val (indices s)) → Type
  nativeOperation : (k : OperationKind) → (op : Operation k) →
    (indices : Operand k → m.responseSource.ParticleLocalIndex) →
    (inputs : (s : Operand k) → m.V c.A.val (indices s)) →
    NativeDomain k op indices inputs → m.V c.A.val (outputIndex k op indices)
  domainLift : ∀ k op, admission k op → ∀ indices source native,
    (∀ s, WitnessComparison c (indices s) (source s) (native s)) →
    SourceDomain k op indices source → Nonempty (NativeDomain k op indices native)
  actionSquare : ∀ k op, admission k op → ∀ indices source native,
    (∀ s, WitnessComparison c (indices s) (source s) (native s)) →
    ∀ (sd : SourceDomain k op indices source) (nd : NativeDomain k op indices native),
    WitnessComparison c (outputIndex k op indices)
      (sourceOperation k op indices source sd) (nativeOperation k op indices native nd)

/-- READOUT view only: not a constructor/certificate of a qualified lattice.
The complete original entry/member/ready objects and original operation families
are preserved as source projections, not chosen from a successful subset. -/
structure LatticeView (c : ResponseCore m) where
  Entry : Type
  Member : Entry → Type
  Ready : Entry → Type
  memberInput : (e : Entry) → Member e → CoreUse c
  programme : Entry → OperationProgramme c

variable {v : LatticeView c}

structure SourceRequest (v : LatticeView c) where
  entry : v.Entry
  ready : v.Ready entry
  kind : OperationKind
  operation : (v.programme entry).Operation kind
  admission : (v.programme entry).admission kind operation
  operands : Operand kind → v.Member entry
  domain : (v.programme entry).SourceDomain kind operation
    (fun s => (v.memberInput entry (operands s)).response.index)
    (fun s => (v.memberInput entry (operands s)).response.original)

def indices (a : SourceRequest v) :=
  fun s => (v.memberInput a.entry (a.operands s)).response.index

def sourceInputs (a : SourceRequest v) :=
  fun s => (v.memberInput a.entry (a.operands s)).response.original

def nativeInputs (a : SourceRequest v) :=
  fun s => (v.memberInput a.entry (a.operands s)).response.realized

def resultIndex (a : SourceRequest v) := (v.programme a.entry).outputIndex a.kind a.operation (indices a)

def sourceOutput (a : SourceRequest v) :=
  (v.programme a.entry).sourceOperation a.kind a.operation (indices a) (sourceInputs a) a.domain

abbrev NativeLift (a : SourceRequest v) :=
  (v.programme a.entry).NativeDomain a.kind a.operation (indices a) (nativeInputs a)

def nativeOutput (a : SourceRequest v) (n : NativeLift a) :=
  (v.programme a.entry).nativeOperation a.kind a.operation (indices a) (nativeInputs a) n

theorem every_original_lattice_request_has_native_lift (a : SourceRequest v) : Nonempty (NativeLift a) :=
  (v.programme a.entry).domainLift a.kind a.operation a.admission (indices a) (sourceInputs a)
    (nativeInputs a) (fun s => original_input_has_witness_comparison (v.memberInput a.entry (a.operands s))) a.domain

theorem lattice_operation_action_square (a : SourceRequest v) (n : NativeLift a) :
    WitnessComparison c (resultIndex a) (sourceOutput a) (nativeOutput a n) :=
  (v.programme a.entry).actionSquare a.kind a.operation a.admission (indices a) (sourceInputs a)
    (nativeInputs a) (fun s => original_input_has_witness_comparison (v.memberInput a.entry (a.operands s))) a.domain n

def sourceReply (a : SourceRequest v) (r : LedgerRole) (q : m.chargeSite.Query r) :=
  m.responseSource.W_R (resultIndex a) (sourceOutput a) r q

def nativeReply (a : SourceRequest v) (n : NativeLift a) (r : LedgerRole) (q : m.chargeSite.Query r) :=
  m.algebraRead c.A.val (resultIndex a) (nativeOutput a n) r q

def operationCharge (a : SourceRequest v) : ChargeClass m.chargeSite :=
  chargeClass m.chargeSite ⟨resultIndex a,sourceOutput a⟩

/-- ORIGINAL source closure/membership operation at its actual admitted scope.
The result member is a whole source object. Matching is solely ORIGINAL W_R,
not native V/readout or finished native membership/guard matching. This weaker
view/law pair does not define original lattice qualification or local finiteness.
-/
structure SourceLaws (v : LatticeView c) where
  outputMember : (a : SourceRequest v) → v.Member a.entry
  outputWitness : ∀ a r q, (m.chargeSite.answerEq r q).r
    (m.responseSource.W_R (v.memberInput a.entry (outputMember a)).response.index
      (v.memberInput a.entry (outputMember a)).response.original r q)
    (sourceReply a r q)

/-- FIXED whole original qualified PSM4 source output, received at Def4.5/
Def10.1/Th10.3 hypotheses. Witness is NOT defined by LatticeView×SourceLaws.
Its original source origin, complete projections, genuine readiness and LOCAL
finite witness presentation are inputs, not inferred from arbitrary Types or
finite labels. No SR4 lattice-to-A5/RedCh compatibility is assumed here. -/
structure OriginalLatticeSource (c : ResponseCore m) where
  Witness : Type
  view : Witness → LatticeView c
  laws : (w : Witness) → SourceLaws (view w)

variable (src : OriginalLatticeSource c)

/-- Each entry retains its WHOLE original qualified source output as data. -/
abbrev SourceEntry := Σ w : src.Witness, (src.view w).Entry

def sourceLambda : LatticeData m.chargeSite where
  Entry := SourceEntry src
  member := fun e charge => {w : (src.view e.1).Member e.2 //
    inputCharge ((src.view e.1).memberInput e.2 w) = charge}
  ready := fun e => (src.view e.1).Ready e.2

abbrev latticeRest (rest : OriginalChargeRest m.chargeSite) : OriginalChargeRest m.chargeSite :=
  {rest with Lambda := sourceLambda src}

theorem original_source_closure_gives_output_charge (w : src.Witness)
    (a : SourceRequest (src.view w)) :
    inputCharge ((src.view w).memberInput a.entry ((src.laws w).outputMember a)) = operationCharge a :=
  (source_charge_class_exact m.chargeSite _ _).mpr ((src.laws w).outputWitness a)

theorem output_member_coordinate_is_actual_native_readout (w : src.Witness)
    (a : SourceRequest (src.view w)) (n : NativeLift a) (Q : ChargeCoordinate m.chargeSite)
    (r : LedgerRole) (q : m.chargeSite.Query r) :
    Q.read (Q.Q (inputCharge ((src.view w).memberInput a.entry ((src.laws w).outputMember a)))) r q =
      Quotient.mk (m.chargeSite.answerEq r q) (nativeReply a n r q) := by
  rw [original_source_closure_gives_output_charge src w a]
  exact (Q.readback _ r q).trans
    ((source_charge_readback m.chargeSite _ r q).trans (Quotient.sound (lattice_operation_action_square a n r q)))

theorem every_native_lift_has_same_whole_quotient_readout (w : src.Witness)
    (a : SourceRequest (src.view w)) (n k : NativeLift a) (r : LedgerRole) (q : m.chargeSite.Query r) :
    Quotient.mk (m.chargeSite.answerEq r q) (nativeReply a n r q) =
      Quotient.mk (m.chargeSite.answerEq r q) (nativeReply a k r q) :=
  (Quotient.sound (lattice_operation_action_square a n r q)).symm.trans
    (Quotient.sound (lattice_operation_action_square a k r q))

section Authoritative
variable {g : OriginalQualifications m} {s : SourceRatioProgramme c}
  {rest : OriginalChargeRest m.chargeSite}
  (q : OriginalSourceQualification g (latticeRest src rest) s)

def originalWitness (u : LatticeUse (receivePoint q)) : src.Witness := u.entry.1
def originalEntry (u : LatticeUse (receivePoint q)) : (src.view (originalWitness src q u)).Entry := u.entry.2
def originalMember (u : LatticeUse (receivePoint q)) := u.member.val
def originalReady (u : LatticeUse (receivePoint q)) := u.ready

theorem authoritative_lattice_is_entire_source_image :
    (projectCharge (receivePoint q)).Lat = sourceLambda src := rfl

theorem actual_lattice_member_has_original_outer_charge (u : LatticeUse (receivePoint q)) :
    inputCharge ((src.view (originalWitness src q u)).memberInput (originalEntry src q u)
      (originalMember src q u)) = responseChargeClass (receivePoint q) u.source.response := u.member.property

def memberUse (w : src.Witness) (e : (src.view w).Entry) (member : (src.view w).Member e) :
    RepresentationUse (receivePoint q) :=
  let use := (src.view w).memberInput e member
  ⟨use.response,use.retained,use.productRole,use.productWitness⟩

def sourceOperandUse (w : src.Witness) (a : SourceRequest (src.view w)) (slot : Operand a.kind) :
    LatticeUse (receivePoint q) :=
  ⟨memberUse src q w a.entry (a.operands slot),⟨w,a.entry⟩,⟨a.operands slot,rfl⟩,a.ready⟩

def sourceResultUse (w : src.Witness) (a : SourceRequest (src.view w)) : LatticeUse (receivePoint q) :=
  ⟨memberUse src q w a.entry ((src.laws w).outputMember a),⟨w,a.entry⟩,
    ⟨(src.laws w).outputMember a,rfl⟩,a.ready⟩

/-- Exact per-entry view of the existing LatticeUse fields. An outer use
and its whole original inner member are retained; class incidence does NOT
identify their states/histories or license acting on an arbitrary representative.
-/
structure ClaimedInput (entry : SourceEntry src) where
  use : RepresentationUse (receivePoint q)
  member : (receivePoint q).parent.val.C.val.Lambda.member entry
    (responseChargeClass (receivePoint q) use.response)

def inputOfUse (u : LatticeUse (receivePoint q)) : ClaimedInput src q u.entry :=
  ⟨u.source,u.member⟩

def useOfInput {entry : SourceEntry src} (ready : (sourceLambda src).ready entry)
    (u : ClaimedInput src q entry) : LatticeUse (receivePoint q) :=
  ⟨u.use,entry,u.member,ready⟩

theorem existing_lattice_claim_is_retained_exactly (u : LatticeUse (receivePoint q)) :
    useOfInput src q u.ready (inputOfUse src q u) = u := by cases u; rfl

/-- Actual point-claimed operation, before native outputs/tests. Every operand
is an actual source-qualified member use of this same entry; nullary operations
retain the actual original ready/admission/domain and require no dummy operand.
-/
structure ClaimedOperation where
  origin : src.Witness
  entry : (src.view origin).Entry
  ready : (src.view origin).Ready entry
  kind : OperationKind
  operation : ((src.view origin).programme entry).Operation kind
  admission : ((src.view origin).programme entry).admission kind operation
  operands : Operand kind → ClaimedInput src q ⟨origin,entry⟩
  domain : ((src.view origin).programme entry).SourceDomain kind operation
    (fun k => ((src.view origin).memberInput entry ((operands k).member.val)).response.index)
    (fun k => ((src.view origin).memberInput entry ((operands k).member.val)).response.original)

def rawRequest (a : ClaimedOperation src q) : SourceRequest (src.view a.origin) :=
  ⟨a.entry,a.ready,a.kind,a.operation,a.admission,fun k => (a.operands k).member.val,a.domain⟩

def claimOriginalRequest (w : src.Witness) (a : SourceRequest (src.view w)) : ClaimedOperation src q where
  origin := w
  entry := a.entry
  ready := a.ready
  kind := a.kind
  operation := a.operation
  admission := a.admission
  operands := fun k => ⟨memberUse src q w a.entry (a.operands k),⟨a.operands k,rfl⟩⟩
  domain := a.domain

theorem original_operation_and_all_source_domains_retained (w : src.Witness)
    (a : SourceRequest (src.view w)) : rawRequest src q (claimOriginalRequest src q w a) = a := rfl

/-- Actual native operation and all source/member/readiness/domain witnesses
remain separate. The represented source-result member is NOT asserted to be
the same V state/history as computed native output; full readout is proved.
-/
structure LatticeQuestion where
  original : ClaimedOperation src q
  lift : NativeLift (rawRequest src q original)
  role : LedgerRole
  probe : m.chargeSite.Query role

def questionRequest (a : LatticeQuestion src q) := rawRequest src q a.original

def LatticeAnswer (a : LatticeQuestion src q) :=
  (src.view a.original.origin).Member a.original.entry ×
  m.V c.A.val (resultIndex (questionRequest src q a)) ×
  m.chargeSite.Answer a.role a.probe × Quotient (m.chargeSite.answerEq a.role a.probe)

def latticeReply (a : LatticeQuestion src q) : LatticeAnswer src q a :=
  ((src.laws a.original.origin).outputMember (questionRequest src q a),
    nativeOutput (questionRequest src q a) a.lift,
    nativeReply (questionRequest src q a) a.lift a.role a.probe,
    Quotient.mk _ (nativeReply (questionRequest src q a) a.lift a.role a.probe))

def latticeReadout (a : LatticeQuestion src q) := (a,latticeReply src q a)

theorem lattice_reply_retains_original_output_member (a : LatticeQuestion src q) :
    (latticeReply src q a).1 = (src.laws a.original.origin).outputMember (questionRequest src q a) := rfl

theorem lattice_reply_is_independently_computed_native_operation (a : LatticeQuestion src q) :
    (latticeReply src q a).2.1 = nativeOutput (questionRequest src q a) a.lift := rfl

theorem lattice_reply_coordinate_is_source_result_membership (a : LatticeQuestion src q) :
    (projectCharge (receivePoint q)).C.Q.read
      ((projectCharge (receivePoint q)).C.Q.Q
        (responseChargeClass (receivePoint q)
          (sourceResultUse src q a.original.origin (questionRequest src q a)).source.response))
      a.role a.probe = (latticeReply src q a).2.2.2 :=
  output_member_coordinate_is_actual_native_readout src a.original.origin (questionRequest src q a) a.lift
    (projectCharge (receivePoint q)).C.Q a.role a.probe

theorem actual_native_operation_has_authoritative_source_membership (a : LatticeQuestion src q) :
    Nonempty ((receivePoint q).parent.val.C.val.Lambda.member ⟨a.original.origin,a.original.entry⟩
      (operationCharge (questionRequest src q a))) :=
  ⟨⟨(src.laws a.original.origin).outputMember (questionRequest src q a),
    original_source_closure_gives_output_charge src a.original.origin (questionRequest src q a)⟩⟩

theorem every_original_lattice_request_query_is_consumed (w : src.Witness)
    (a : SourceRequest (src.view w)) (r : LedgerRole) (probe : m.chargeSite.Query r) :
    ∃ n : NativeLift a,
      (latticeReply src q (⟨claimOriginalRequest src q w a,n,r,probe⟩ : LatticeQuestion src q)).2.2.1 =
        nativeReply a n r probe := by
  cases every_original_lattice_request_has_native_lift a with
  | intro n => exact ⟨n,rfl⟩

theorem every_actual_point_claimed_lattice_operation_query_is_consumed
    (a : ClaimedOperation src q) (r : LedgerRole) (probe : m.chargeSite.Query r) :
    ∃ n : NativeLift (rawRequest src q a),
      (latticeReply src q (⟨a,n,r,probe⟩ : LatticeQuestion src q)).2.2.1 =
        nativeReply (rawRequest src q a) n r probe := by
  cases every_original_lattice_request_has_native_lift (rawRequest src q a) with
  | intro n => exact ⟨n,rfl⟩

theorem lattice_readout_keeps_whole_original_source_and_request (a : LatticeQuestion src q) :
    (latticeReadout src q a).1 = a := rfl

theorem all_original_lattice_use_input_queries_still_consumed (u : LatticeUse (receivePoint q))
    (r : LedgerRole) (probe : m.chargeSite.Query r) :
    canonicalChargeReply (latticeRequest u r probe) = originalVReplyClass (latticeRequest u r probe) :=
  canonical_charge_reply_matches_original_V (latticeRequest u r probe)

end Authoritative

theorem lattice_rest_preserves_character_and_other_whole_source_fields
    (rest : OriginalChargeRest m.chargeSite) :
    (latticeRest src rest).Q = rest.Q ∧ (latticeRest src rest).AbResp = rest.AbResp ∧
    (latticeRest src rest).NormalizationDescription = rest.NormalizationDescription ∧
    (latticeRest src rest).normalizationSkin = rest.normalizationSkin ∧
    (latticeRest src rest).Neutral = rest.Neutral ∧ (latticeRest src rest).ConjCh = rest.ConjCh ∧
    (latticeRest src rest).U1Like = rest.U1Like ∧
    (latticeRest src rest).anomalyGuardFail = rest.anomalyGuardFail ∧
    (latticeRest src rest).vacuumGuardFail = rest.vacuumGuardFail :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem lattice_and_character_source_installations_commute
    (character : AASC.SMPeriodicCharacter.OriginalCharacterSource c)
    (rest : OriginalChargeRest m.chargeSite) :
    latticeRest src (AASC.SMPeriodicCharacter.characterRest character rest) =
      AASC.SMPeriodicCharacter.characterRest character (latticeRest src rest) := rfl


section Canonical
variable {d : OriginalPreparation y} {R : ResponseGraphs d.particles}
  (p : Programme R d.formation) (out : OriginalOutput p) (J : OriginalSourceRelations p)
  (a : OriginalModuleInputs (source (sourcePreparation d p out)))
  (sectors : a.SectorLedger) (product : a.ProductStatus sectors) (coupled : a.CoupledLedger sectors)
  {P : OriginalProgramme (sourcePreparation d p out)} {Z : Type}
  {S : OriginalRedChSignature (sourcePreparation d p out) P}
  {o : OtherResidualCarriers (sourcePreparation d p out) Z}
  {V : OriginalFullV (sourcePreparation d p out) Z (sourceCarriers S o)}
  {A : {A : a.Algebra // a.algebraQualified A}} {baseline : a.DefBase}
  {n : OriginalNativeProgramme V (AASC.SMA4Retention.sourceInputs p out J a sectors product coupled)
    (AASC.SMA4Retention.sourceCore p out J a sectors product coupled V A baseline)}
  {g : OriginalQualifications (modules V (AASC.SMA4Retention.sourceInputs p out J a sectors product coupled))}
  {rest : OriginalChargeRest (modules V (AASC.SMA4Retention.sourceInputs p out J a sectors product coupled)).chargeSite}
  {lattice : OriginalLatticeSource (core V (AASC.SMA4Retention.sourceInputs p out J a sectors product coupled)
    (AASC.SMA4Retention.sourceCore p out J a sectors product coupled V A baseline))}
  {character : AASC.SMPeriodicCharacter.OriginalCharacterSource
    (core V (AASC.SMA4Retention.sourceInputs p out J a sectors product coupled)
      (AASC.SMA4Retention.sourceCore p out J a sectors product coupled V A baseline))}
  (q : OriginalSourceQualification g
    (AASC.SMPeriodicCharacter.characterRest character (latticeRest lattice rest)) (programme n))

/-- SAME q can use this lattice receiver and accepted578's character receiver.
No old qualified point is changed; the two source fields are installed before q.
-/
def latticeQualification : OriginalSourceQualification g
    (latticeRest lattice (AASC.SMPeriodicCharacter.characterRest character rest)) (programme n) := q

theorem lattice_and_character_receivers_use_identical_qualified_point :
    receivePoint (latticeQualification p out J a sectors product coupled q) = receivePoint q := rfl

/-- All actual outer operand uses, and the actual represented original source
result member, retain SAME canonical source admission. Computed native V output
is not falsely given an exact alpha/retention or product-incidence receipt. -/
theorem actual_lattice_inputs_and_source_result_keep_original_admission
    (req : LatticeQuestion lattice (latticeQualification p out J a sectors product coupled q)) :
    (∀ slot : Operand req.original.kind,
      Nonempty (OriginalOccurrence p out J a sectors product coupled A.val
        (req.original.operands slot).use.response)) ∧
    Nonempty (OriginalOccurrence p out J a sectors product coupled A.val
      (sourceResultUse lattice (latticeQualification p out J a sectors product coupled q)
        req.original.origin (questionRequest lattice (latticeQualification p out J a sectors product coupled q) req)).source.response) :=
  ⟨fun slot => (req.original.operands slot).use.retained,
    (sourceResultUse lattice (latticeQualification p out J a sectors product coupled q)
      req.original.origin (questionRequest lattice (latticeQualification p out J a sectors product coupled q) req)).source.retained⟩

theorem actual_lattice_native_output_keeps_original_boundary
    (req : LatticeQuestion lattice (latticeQualification p out J a sectors product coupled q))
    {role : LedgerRole} {probe : p.AD role}
    (entry : ApplicationEntry p
      (resultIndex (questionRequest lattice (latticeQualification p out J a sectors product coupled q) req))
      (sourceOutput (questionRequest lattice (latticeQualification p out J a sectors product coupled q) req)) role probe) :
    p.supportsBoundary role probe
      (nativeReply (questionRequest lattice (latticeQualification p out J a sectors product coupled q) req) req.lift role probe)
      entry.boundary :=
  (p.boundarySupportStable role probe _ _
    (lattice_operation_action_square _ req.lift role probe) entry.boundary).mp
      (actual_application_result_is_reported p out entry)

theorem actual_lattice_native_output_keeps_original_status
    (req : LatticeQuestion lattice (latticeQualification p out J a sectors product coupled q))
    {role : LedgerRole} {probe : p.AD role}
    (entry : StatusEntry p
      (resultIndex (questionRequest lattice (latticeQualification p out J a sectors product coupled q) req))
      (sourceOutput (questionRequest lattice (latticeQualification p out J a sectors product coupled q) req)) role probe) :
    p.supportsStatus role probe
      (nativeReply (questionRequest lattice (latticeQualification p out J a sectors product coupled q) req) req.lift role probe)
      entry.status := by
  apply (p.statusSupportStable role probe _ _ (lattice_operation_action_square _ req.lift role probe)
    entry.status).mp
  exact ((out.wholeReply _ _ role probe).statusFidelity entry.status).mpr
    ⟨⟨entry,⟨(p.statusEq role probe).refl entry.status⟩⟩⟩

theorem actual_lattice_output_keeps_full_original_global_comparison
    (req : LatticeQuestion lattice (latticeQualification p out J a sectors product coupled q))
    {role : LedgerRole} {probe : p.AD role}
    (entry : ApplicationEntry p
      (resultIndex (questionRequest lattice (latticeQualification p out J a sectors product coupled q) req))
      (sourceOutput (questionRequest lattice (latticeQualification p out J a sectors product coupled q) req)) role probe)
    (admission : SourceAdmission p J entry) :
    p.supportsBoundary role probe
      (nativeReply (questionRequest lattice (latticeQualification p out J a sectors product coupled q) req) req.lift role probe)
      entry.boundary ∧
    ∀ (kind : ComparisonKind) (other : OriginalObservation p J)
      (comparison : J.inputComparison kind (localProbeFrame p entry) other.frame admission.originalDomain other.domain)
      (probes : J.probeCorrespondence kind (localProbeFrame p entry) other.frame
        admission.originalDomain other.domain comparison),
      J.boundaryComparison kind (localProbeFrame p entry) other.frame admission.originalDomain other.domain
        comparison probes entry.boundary other.boundary :=
  ⟨actual_lattice_native_output_keeps_original_boundary p out J a sectors product coupled q req entry,
    admission.compatible⟩

abbrev Question (w : AASC.SMPreparedChoice.PreparedChoice (AASC.SMPreparedAnomaly.pointPreparation q)) :=
  Sum (LatticeQuestion lattice (latticeQualification p out J a sectors product coupled q))
    (AASC.SMPeriodicCharacter.Question p out J a sectors product coupled q w)

def Answer (w : AASC.SMPreparedChoice.PreparedChoice (AASC.SMPreparedAnomaly.pointPreparation q)) :
    Question p out J a sectors product coupled q w → Type
  | .inl req => LatticeAnswer lattice (latticeQualification p out J a sectors product coupled q) req
  | .inr req => AASC.SMPeriodicCharacter.Answer p out J a sectors product coupled q w req

def execute (w : AASC.SMPreparedChoice.PreparedChoice (AASC.SMPreparedAnomaly.pointPreparation q)) :
    (req : Question p out J a sectors product coupled q w) → Answer p out J a sectors product coupled q w req
  | .inl req => latticeReply lattice (latticeQualification p out J a sectors product coupled q) req
  | .inr req => AASC.SMPeriodicCharacter.execute p out J a sectors product coupled q w req

theorem mandatory_character_and_original_consumer_is_preserved
    (w : AASC.SMPreparedChoice.PreparedChoice (AASC.SMPreparedAnomaly.pointPreparation q))
    (req : AASC.SMPeriodicCharacter.Question p out J a sectors product coupled q w) :
    execute p out J a sectors product coupled q w (.inr req) =
      AASC.SMPeriodicCharacter.execute p out J a sectors product coupled q w req := rfl

theorem actual_lattice_operation_is_consumed
    (w : AASC.SMPreparedChoice.PreparedChoice (AASC.SMPreparedAnomaly.pointPreparation q))
    (req : LatticeQuestion lattice (latticeQualification p out J a sectors product coupled q)) :
    execute p out J a sectors product coupled q w (.inl req) =
      latticeReply lattice (latticeQualification p out J a sectors product coupled q) req := rfl

end Canonical
end AASC.SMLatticeSource
