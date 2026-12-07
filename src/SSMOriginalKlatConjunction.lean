import SSMOriginalLatticeContinuation

/-! Original SR4 Def16.1/Th16.2 seven-clause consumer conjunction.
The incoming original PSM4 and PSM5 producers keep their source-qualified
interpretation, original domains and completeness hypotheses. No arbitrary
Types are certified as those producers. Native guard/readback/conjunction
conclusions below are computed and proved, not fields of an input certificate.
PSM5 source coordinates precede PSM6; residual handoffs remain separate.
-/
namespace AASC.SMOriginalKlat
open AASC.SMA5 AASC.SMA6 AASC.SMAnomaly AASC.SMChargeAttachment
  AASC.SMPreparedSource AASC.SMA4Origin AASC.SMA4Retention AASC.SMAbelianAction
  AASC.SMAuthoritativeRatio AASC.SMSourceChargeInput AASC.SMResidualRatio AASC.SMLatticeSource
  AASC.SMLatticeResidual AASC.SMLatticeComparison AASC.SMLatticeContinuation
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {d0 : OriginalPreparation y} {R0 : ResponseGraphs d0.particles}
  {p : Programme R0 d0.formation} {s : OriginalStateFormation (d0 := d0) R0}
  {encoding : OriginalEncoding p s} {P : RawProgramme (prepared p s encoding)}
  {J : OriginalSourceRelations p}
  {a : OriginalModuleInputs (source (prepared p s encoding))}
  {sectors : a.SectorLedger} {product : a.ProductStatus sectors} {coupled : a.CoupledLedger sectors}
  {A : {A : a.Algebra // a.algebraQualified A}}

/-- Actual ORIGINAL lattice-related PSM5 contribution input. Its own whole
E/V/alpha, source retention and product incidence are retained. A different
same-charge representative is never substituted into a joint operation. -/
structure OriginalContribution where
  origin : P.Witness
  entry : P.Entry origin
  member : P.Member origin entry
  ready : P.Ready origin entry
  realized : (canonicalInputs p s encoding J a sectors product coupled).V A.val
    (P.memberIndex origin entry member)
  realization : (canonicalInputs p s encoding J a sectors product coupled).alpha A.val
    (P.memberIndex origin entry member) (P.memberState origin entry member) realized
  retained : (canonicalInputs p s encoding J a sectors product coupled).retainedResponse A.val
    ⟨P.memberIndex origin entry member,P.memberState origin entry member,realized,realization⟩
  productRole : (canonicalInputs p s encoding J a sectors product coupled).ProductRole sectors product coupled
  productWitness : (canonicalInputs p s encoding J a sectors product coupled).productIncidence
    sectors product coupled A.val
      ⟨P.memberIndex origin entry member,P.memberState origin entry member,realized,realization⟩ productRole

/-- Fixed ORIGINAL AnAlgRef schema on the original affected-coordinate envelope.
The prior A5 probe/Query/Domain exist before the algebraic operation output.
LatticeSlot is the whole original lattice-related contribution incidence; other
original contributions/operations/statuses remain in OperationData/Remaining.
No six-tag formula grammar, all-record chart, numerical sum or trace is imposed.
The complete original source interpretation is a received upstream hypothesis,
not something arbitrary schema/evaluation Types prove by their field names. -/
structure AnAlgRefSchema where
  Query : Type
  Domain : Query → Type
  probe : (q : Query) → Domain q → OriginalProbe y
  LatticeSlot : (q : Query) → Domain q → Type
  OperationData : (q : Query) → (d : Domain q) → OriginalProbe y →
    (LatticeSlot q d → OriginalContribution (p := p) (s := s) (encoding := encoding)
      (P := P) (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (A := A)) → Type
  Coordinate : (q : Query) → Domain q → Type
  answerEq : (q : Query) → (d : Domain q) → Setoid (Coordinate q d)
  zero : (q : Query) → (d : Domain q) → Coordinate q d
  evaluate : (q : Query) → (d : Domain q) →
    (inputs : LatticeSlot q d → OriginalContribution (p := p) (s := s) (encoding := encoding)
      (P := P) (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (A := A)) →
    OperationData q d (probe q d) inputs → Coordinate q d
  Remaining : Type

variable {zSchema : AnAlgRefSchema (p := p) (s := s) (encoding := encoding)
  (P := P) (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (A := A)}

/-- WHOLE retained original source output, including its own operation payload,
actual contribution inputs and remaining coordinate/status/domain machinery. -/
structure AnAlgRefOutput (zSchema : AnAlgRefSchema (p := p) (s := s) (encoding := encoding)
    (P := P) (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (A := A)) where
  remaining : zSchema.Remaining
  contributions : (q : zSchema.Query) → (d : zSchema.Domain q) →
    zSchema.LatticeSlot q d → OriginalContribution (p := p) (s := s) (encoding := encoding)
      (P := P) (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (A := A)
  operation : (q : zSchema.Query) → (d : zSchema.Domain q) →
    zSchema.OperationData q d (zSchema.probe q d) (contributions q d)

def sourceZRead (z : AnAlgRefOutput zSchema) (r : zSchema.Query) (d : zSchema.Domain r) :=
  zSchema.evaluate r d (z.contributions r d) (z.operation r d)

/-- The actual original qualified PSM5 producer output, BEFORE V and q.
Keep the WHOLE original qualification and its Th14.1(11) source-neutrality
projection. The latter refers only to original source coordinates and the
prior A5 probe, not native/Q/NF/Klat neutrality. No old flag implies this law.
Native Z IS this whole output; no unrelated callback is merely tagged by z. -/
structure QualifiedSourceZ (originalQualification : AnAlgRefOutput zSchema → Prop) where
  output : AnAlgRefOutput zSchema
  original : originalQualification output
  sourceNeutrality : ∀ (r : zSchema.Query) (d : zSchema.Domain r),
    (zSchema.answerEq r d).r (sourceZRead output r d) (zSchema.zero r d) ↔
      originalStanding (y.boundaryFamily.answerEq y.target) (y.boundaryFamily.read y.target)
        (d0.assemble (zSchema.probe r d).test (zSchema.probe r d).left)
        (d0.assemble (zSchema.probe r d).test (zSchema.probe r d).right)

variable {originalQualification : AnAlgRefOutput zSchema → Prop}

theorem original_PSM5_output_guard_is_derived
    (z : QualifiedSourceZ originalQualification)
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble)
    (r : zSchema.Query) (d : zSchema.Domain r) :
    (zSchema.answerEq r d).r (sourceZRead z.output r d) (zSchema.zero r d) :=
  (z.sourceNeutrality r d).mpr
    ((source_obstruction_zero_iff_original_standing y d0.assemble (zSchema.probe r d)).mp
      (original_A5_derives_source_AnLed_zero y d0.assemble physicalAdmission (zSchema.probe r d)))

/-- Full original source profile; no native, coordinate or normalized answer. -/
def SourceResponseStanding
    (x z : Sigma (prepared p s encoding).responses.E) : Prop :=
  ∀ (r : LedgerRole) (probe : p.AD r), (p.answerEq r probe).r
    ((prepared p s encoding).responses.W_R x.1 x.2 r probe)
    ((prepared p s encoding).responses.W_R z.1 z.2 r probe)

def rawResult (u : RawApplication P) : Sigma (prepared p s encoding).responses.E :=
  ⟨rawOutputIndex (d := prepared p s encoding) (P := P) u,rawOutput (d := prepared p s encoding) (P := P) u⟩

def rawOperand (u : RawApplication P) (slot : Operand u.kind) :
    Sigma (prepared p s encoding).responses.E := ⟨rawIndices (d := prepared p s encoding) (P := P) u slot,rawStates (d := prepared p s encoding) (P := P) u slot⟩

/-- TWO actual applications of the SAME original P programme, with all their
original admission/domain data. Input incidence is the original lawful
comparison, not equal-head/equal-kind or saturation by every ambient E pair. -/
structure SourceClassPacket where
  left : RawApplication P
  right : RawApplication P
  inputMatch : Operand left.kind → Operand right.kind → Prop
  inputIdentification : ∀ l r, inputMatch l r →
    SourceResponseStanding (rawOperand left l) (rawOperand right r)

/-- Typed projection of the SAME whole original qualified PSM4 producer of P/Λ.
Request/Domain and original operation correspondence precede evaluation. The
entire actual family, its interpretation/completeness, and remaining producer
content are original source inputs. Arbitrary schema Types do not establish
that interpretation. No output equality defines Domain or Correspondence. -/
structure ClassSchema where
  Request : Type
  Domain : Request → Type
  Correspondence : (r : Request) → Domain r → Type
  packet : (r : Request) → (d : Domain r) → Correspondence r d →
    SourceClassPacket (p := p) (s := s) (encoding := encoding) (P := P)
  Remaining : Type

variable {classSchema : ClassSchema (p := p) (s := s) (encoding := encoding) (P := P)}

/-- Retained original PSM4 output on this EXACT programme P. The actual original
producer interpretation and whole qualification are preserved below, not
replaced by a selected list of successful native tests. -/
structure ClassSourceOutput (schema : ClassSchema (p := p) (s := s) (encoding := encoding) (P := P)) where
  remaining : schema.Remaining
  correspondence : (r : schema.Request) → (d : schema.Domain r) → schema.Correspondence r d

def classPacket (out : ClassSourceOutput classSchema)
    (r : classSchema.Request) (d : classSchema.Domain r) :=
  classSchema.packet r d (out.correspondence r d)

/-- Original PSM4 Def4.5/Def10.1(3)/Th10.3 source class-operation content,
received BEFORE native realization and qualification q. It applies to every
originally admitted comparison of this same P producer, under its original
whole qualification. It is NOT native/Q/NF equality or a Klat certificate.
There is no inference from an old opaque chargeQualified flag to this law. -/
structure QualifiedClassSource (originalClassQualification : ClassSourceOutput classSchema → Prop) where
  output : ClassSourceOutput classSchema
  original : originalClassQualification output
  sourceQuotientLaw : ∀ (r : classSchema.Request) (d : classSchema.Domain r),
    SourceResponseStanding (rawResult (classPacket output r d).left)
      (rawResult (classPacket output r d).right)

variable {originalClassQualification : ClassSourceOutput classSchema → Prop}

section CurrentPoint
variable {ratioP : OriginalProgramme (prepared p s encoding)}
  {S : OriginalRedChSignature (prepared p s encoding) ratioP}
  {L : SchemaFamily P}
  {other : OtherResidualCarriers (prepared p s encoding) (QualifiedSourceZ originalQualification)}
  {V : OriginalFullV (prepared p s encoding) (QualifiedSourceZ originalQualification)
    (sourceCarriers (extendedSignature S P L) other)}
  {baseline : a.DefBase}
  {dSchema : BaselineSchema p s encoding P J a.DefBase}
  {g : OriginalQualifications (modules V (canonicalInputs p s encoding J a sectors product coupled))}
  {n : NativeProgramme (V := V) (a := canonicalInputs p s encoding J a sectors product coupled)
    (c := canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)) P}
  {laws : RawClosure P}
  {rest : OriginalChargeRest (modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite}
  {ratio : SourceRatioProgramme (core V (canonicalInputs p s encoding J a sectors product coupled)
    (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)))}
  (q : OriginalSourceQualification (expandedQualifications p s encoding P J V a sectors product coupled dSchema g)
    (latticeRest (nativeSource n laws) rest) ratio)

variable (classSource : QualifiedClassSource originalClassQualification)


def contributionUse (r : zSchema.Query) (d : zSchema.Domain r) (i : zSchema.LatticeSlot r d) :
    LatticeUse (receivePoint q) :=
  let c := (receivePoint q).parent.val.Z.output.contributions r d i
  ⟨⟨⟨P.memberIndex c.origin c.entry c.member,P.memberState c.origin c.entry c.member,
      c.realized,c.realization⟩,c.retained,c.productRole,c.productWitness⟩,
    ⟨c.origin,c.entry⟩,⟨c.member,rfl⟩,c.ready⟩

theorem sourceZ_contribution_retains_entire_original_input
    (r : zSchema.Query) (d : zSchema.Domain r) (i : zSchema.LatticeSlot r d) :
    let c := (receivePoint q).parent.val.Z.output.contributions r d i
    (contributionUse q r d i).source.response =
      ⟨P.memberIndex c.origin c.entry c.member,P.memberState c.origin c.entry c.member,c.realized,c.realization⟩ ∧
    (contributionUse q r d i).source.productRole = c.productRole ∧
    (contributionUse q r d i).source.productWitness = c.productWitness := ⟨rfl,rfl,rfl⟩

def pointZRead (r : zSchema.Query) (d : zSchema.Domain r) := sourceZRead (receivePoint q).parent.val.Z.output r d

def PointZGuard (r : zSchema.Query) (d : zSchema.Domain r) : Prop :=
  (zSchema.answerEq r d).r (pointZRead q r d) (zSchema.zero r d)

theorem actual_current_Z_guard_is_derived
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble)
    (r : zSchema.Query) (d : zSchema.Domain r) : PointZGuard q r d :=
  original_PSM5_output_guard_is_derived (receivePoint q).parent.val.Z physicalAdmission r d

def anomalyReadout (r : zSchema.Query) (d : zSchema.Domain r) :=
  (r,d,(receivePoint q).parent.val.Z,(receivePoint q).parent.val.V,zSchema.probe r d,
    (receivePoint q).parent.val.Z.output.contributions r d,
    (receivePoint q).parent.val.Z.output.operation r d,
    (fun i : zSchema.LatticeSlot r d => contributionUse q r d i),pointZRead q r d)

theorem actual_Z_readout_retains_whole_source_and_probe
    (r : zSchema.Query) (d : zSchema.Domain r) :
    (anomalyReadout q r d).2.2.1 = (receivePoint q).parent.val.Z ∧
    (anomalyReadout q r d).2.2.2.1 = (receivePoint q).parent.val.V ∧
    (anomalyReadout q r d).2.2.2.2.1 = zSchema.probe r d := ⟨rfl,rfl,rfl⟩

/-- The COMPLETE same-point incidence family. Whole OUTER RepresentationUses
match the existing RatioUse; its actual/varied INNER joint applications remain
unchanged. No same-class representative is substituted into those operations. -/
structure RatioFiber where
  original : RatioUse (receivePoint q)
  left : LatticeUse (receivePoint q)
  right : LatticeUse (receivePoint q)
  leftOuter : left.source = original.left
  rightOuter : right.source = original.right

def ratioReadout (u : RatioFiber q) :=
  (u,AASC.SMAuthoritativeRatio.ratioReadout q u.original,(receivePoint q).parent.val.V,(receivePoint q).parent.val.Z)

def RatioCompatible : Prop :=
  ∀ u : RatioFiber q,
    (ratioReadout q u).1 = u ∧
    authoritativeCoordinateReply q u.original =
      Quotient.mk (((modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite).answerEq u.original.witnessed.val.role u.original.witnessed.val.query)
        (authoritativeNativeReply q u.original) ∧
    ∀ Q : ChargeCoordinate ((modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite),
      AASC.SMRelativePresentation.coordinateReply Q
        (receiveApplication q u.original.witnessed.val.actual)
          u.original.witnessed.val.role u.original.witnessed.val.query ≠
      AASC.SMRelativePresentation.coordinateReply Q
        (receiveApplication q u.original.witnessed.val.varied)
          u.original.witnessed.val.role u.original.witnessed.val.query

theorem complete_ratio_fiber_is_compatible : RatioCompatible q := by
  intro u
  exact ⟨rfl,authoritative_ratio_reader_is_computed_native q u.original,
    fun Q => authoritative_ratio_detection_survives_all_lawful_decoded_presentations q u.original Q⟩

theorem every_original_ratio_outer_incidence_is_consumed
    (u : RatioUse (receivePoint q)) (left right : LatticeUse (receivePoint q))
    (hl : left.source = u.left) (hr : right.source = u.right) :
    ∃ t : RatioFiber q, t.original = u ∧ t.left = left ∧ t.right = right :=
  ⟨⟨u,left,right,hl,hr⟩,rfl,rfl,rfl⟩

def WitnessBearing : Prop :=
  (modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeQualified (receivePoint q).parent.val.C.val ∧
  (projectCharge (receivePoint q)).Lat = sourceLambda (nativeSource n laws) ∧
  (∀ u : LatticeUse (receivePoint q),
    inputCharge (((nativeSource n laws).view (originalWitness (nativeSource n laws) q u)).memberInput
      (originalEntry (nativeSource n laws) q u) (originalMember (nativeSource n laws) q u)) = responseChargeClass (receivePoint q) u.source.response) ∧
  (∀ (w : (nativeSource n laws).Witness) (r : SourceRequest ((nativeSource n laws).view w)), Nonempty (NativeLift r)) ∧
  (∀ (op : ClaimedOperation (nativeSource n laws) q) (r : LedgerRole) (probe : ((modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite).Query r),
    ∃ lift : NativeLift (rawRequest (nativeSource n laws) q op),
      (latticeReply (nativeSource n laws) q (⟨op,lift,r,probe⟩ : LatticeQuestion (nativeSource n laws) q)).2.2.1 =
        nativeReply (rawRequest (nativeSource n laws) q op) lift r probe) ∧
  (∀ u : RawApplication P, forgetRequest n (receiveRequest n u) = u)

theorem original_source_is_witness_bearing : WitnessBearing q :=
  ⟨q.psm4,authoritative_lattice_is_entire_source_image (nativeSource n laws) q,
    actual_lattice_member_has_original_outer_charge (nativeSource n laws) q,
    fun _ r => every_original_lattice_request_has_native_lift r,
    every_actual_point_claimed_lattice_operation_query_is_consumed (nativeSource n laws) q,
    raw_application_receiving_retains_entire_domain n⟩

/-- A received original comparison with BOTH actual native executions.
The request, domain, correspondence, packet and all operands are retained. -/
structure ClassPerformance where
  request : classSchema.Request
  domain : classSchema.Domain request
  leftLift : NativeLift (receiveRequest n (classPacket classSource.output request domain).left)
  rightLift : NativeLift (receiveRequest n (classPacket classSource.output request domain).right)

theorem every_original_class_comparison_has_native_performance
    (request : classSchema.Request) (domain : classSchema.Domain request) :
    ∃ u : ClassPerformance (n := n) classSource,
      u.request = request ∧ HEq u.domain domain := by
  obtain ⟨l⟩ := every_original_lattice_request_has_native_lift
    (receiveRequest n (classPacket classSource.output request domain).left)
  obtain ⟨r⟩ := every_original_lattice_request_has_native_lift
    (receiveRequest n (classPacket classSource.output request domain).right)
  exact ⟨⟨request,domain,l,r⟩,rfl,HEq.rfl⟩

/-- Source profile equality transports through BOTH original action squares. -/
theorem lawful_class_comparison_preserves_native_quotient
    (u : ClassPerformance (n := n) classSource) (r : LedgerRole) (probe : p.AD r) :
    Quotient.mk (p.answerEq r probe)
      (nativeReply (receiveRequest n (classPacket classSource.output u.request u.domain).left) u.leftLift r probe) =
    Quotient.mk (p.answerEq r probe)
      (nativeReply (receiveRequest n (classPacket classSource.output u.request u.domain).right) u.rightLift r probe) := by
  have hl := lattice_operation_action_square
    (receiveRequest n (classPacket classSource.output u.request u.domain).left) u.leftLift r probe
  have hr := lattice_operation_action_square
    (receiveRequest n (classPacket classSource.output u.request u.domain).right) u.rightLift r probe
  have hs := classSource.sourceQuotientLaw u.request u.domain r probe
  exact (Quotient.sound hl).symm.trans ((Quotient.sound hs).trans (Quotient.sound hr))

/-- Actual original result MEMBERS, not merely detached output coordinates. -/
theorem lawful_class_comparison_preserves_actual_result_class
    (u : ClassPerformance (n := n) classSource) :
    responseChargeClass (receivePoint q)
      (sourceResultUse (nativeSource n laws) q (classPacket classSource.output u.request u.domain).left.origin
        (receiveRequest n (classPacket classSource.output u.request u.domain).left)).source.response =
    responseChargeClass (receivePoint q)
      (sourceResultUse (nativeSource n laws) q (classPacket classSource.output u.request u.domain).right.origin
        (receiveRequest n (classPacket classSource.output u.request u.domain).right)).source.response := by
  have hl := original_source_closure_gives_output_charge (nativeSource n laws)
    (classPacket classSource.output u.request u.domain).left.origin
    (receiveRequest n (classPacket classSource.output u.request u.domain).left)
  have hr := original_source_closure_gives_output_charge (nativeSource n laws)
    (classPacket classSource.output u.request u.domain).right.origin
    (receiveRequest n (classPacket classSource.output u.request u.domain).right)
  have hs := (source_charge_class_exact ((modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite) _ _).mpr
    (classSource.sourceQuotientLaw u.request u.domain)
  exact hl.trans (hs.trans hr.symm)

theorem lawful_class_comparison_preserves_actual_coordinate
    (u : ClassPerformance (n := n) classSource) (r : LedgerRole) (probe : p.AD r) :
    resultCoordinate p s encoding P J V a sectors product coupled dSchema g n laws q
      (classPacket classSource.output u.request u.domain).left r probe =
    resultCoordinate p s encoding P J V a sectors product coupled dSchema g n laws q
      (classPacket classSource.output u.request u.domain).right r probe := by
  rw [result_coordinate_is_actual_native_readout p s encoding P J V a sectors product coupled dSchema g n laws q
    _ u.leftLift, result_coordinate_is_actual_native_readout p s encoding P J V a sectors product coupled dSchema g n laws q
    _ u.rightLift]
  exact lawful_class_comparison_preserves_native_quotient classSource u r probe

def QuotientStable : Prop :=
  originalClassQualification classSource.output ∧
  (∀ (request : classSchema.Request) (domain : classSchema.Domain request),
    ∃ u : ClassPerformance (n := n) classSource,
    u.request = request ∧ HEq u.domain domain) ∧
  (∀ u : ClassPerformance (n := n) classSource,
    responseChargeClass (receivePoint q)
      (sourceResultUse (nativeSource n laws) q (classPacket classSource.output u.request u.domain).left.origin
        (receiveRequest n (classPacket classSource.output u.request u.domain).left)).source.response =
    responseChargeClass (receivePoint q)
      (sourceResultUse (nativeSource n laws) q (classPacket classSource.output u.request u.domain).right.origin
        (receiveRequest n (classPacket classSource.output u.request u.domain).right)).source.response ∧
    ∀ (r : LedgerRole) (probe : p.AD r),
      Quotient.mk (p.answerEq r probe)
        (nativeReply (receiveRequest n (classPacket classSource.output u.request u.domain).left) u.leftLift r probe) =
      Quotient.mk (p.answerEq r probe)
        (nativeReply (receiveRequest n (classPacket classSource.output u.request u.domain).right) u.rightLift r probe) ∧
      resultCoordinate p s encoding P J V a sectors product coupled dSchema g n laws q
        (classPacket classSource.output u.request u.domain).left r probe =
      resultCoordinate p s encoding P J V a sectors product coupled dSchema g n laws q
        (classPacket classSource.output u.request u.domain).right r probe) ∧
  (∀ x z : ((modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite).Raw, chargeClass ((modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite) x = chargeClass ((modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite) z ↔
    originalStanding ((modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite).answerEq ((modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite).rawRead x z) ∧
  (∀ (w : (nativeSource n laws).Witness) (r : SourceRequest ((nativeSource n laws).view w)) (l k : NativeLift r)
      (role : LedgerRole) (probe : ((modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite).Query role),
    Quotient.mk (((modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite).answerEq role probe) (nativeReply r l role probe) =
      Quotient.mk (((modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite).answerEq role probe) (nativeReply r k role probe)) ∧
  (∀ (u : LatticeUse (receivePoint q)) (r : LedgerRole) (probe : ((modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite).Query r),
    canonicalChargeReply (latticeRequest u r probe) = originalVReplyClass (latticeRequest u r probe))

theorem original_quotient_and_all_native_lifts_are_stable : QuotientStable q classSource :=
  ⟨classSource.original,every_original_class_comparison_has_native_performance classSource,
    fun u => ⟨lawful_class_comparison_preserves_actual_result_class q classSource u,
      fun r probe => ⟨lawful_class_comparison_preserves_native_quotient classSource u r probe,
        lawful_class_comparison_preserves_actual_coordinate q classSource u r probe⟩⟩,
    source_charge_class_exact ((modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite),
    every_native_lift_has_same_whole_quotient_readout (nativeSource n laws),
    all_original_lattice_use_input_queries_still_consumed (nativeSource n laws) q⟩

def RepresentationAttached : Prop :=
  AASC.SR4Ancestry.Krep (expandedQualifications p s encoding P J V a sectors product coupled dSchema g) (projectCharge (receivePoint q)) ∧
  AASC.SR4Ancestry.Kprod (expandedQualifications p s encoding P J V a sectors product coupled dSchema g) (projectCharge (receivePoint q)) ∧
  ∀ u : LatticeUse (receivePoint q),
    Nonempty (OriginalOccurrence p (constructedOutput p s encoding) J a sectors product coupled A.val u.source.response)

theorem actual_source_representation_and_product_are_attached : RepresentationAttached q :=
  ⟨AASC.SR4Ancestry.original_source_projection_satisfies_Krep (receivePoint q),
    AASC.SR4Ancestry.original_source_projection_satisfies_Kprod (receivePoint q),
    fun u => u.source.retained⟩

def AnomalyCompatible : Prop :=
  originalQualification (receivePoint q).parent.val.Z.output ∧
  (∀ w : OriginalA5Records p s encoding (qualifiedInventory n laws q),
    ∃ u : RecordQuestion p s encoding V J a sectors product coupled n laws q,
      u.original.test.val = w.1 ∧ RecordCompatible p s encoding V J a sectors product coupled n laws q u ∧
      sourceObstruction (sourceAnLed y d0.assemble (originalProbe p s encoding u.domain)) =
        obstructionZero (SourceStandingCarrier y)) ∧
  (∀ (r : zSchema.Query) (d : zSchema.Domain r), PointZGuard q r d) ∧
  (∀ w : RefinedAnomalyProbe (prepared p s encoding).reduction (prepared p s encoding).schema
      (prepared p s encoding).refinement,
    sourceObstruction (handoffReadout (prepared p s encoding).reduction
      (prepared p s encoding).schema (prepared p s encoding).refinement w).1 = obstructionZero (SourceStandingCarrier y) ∧
    retainedObstruction (handoffReadout (prepared p s encoding).reduction
      (prepared p s encoding).schema (prepared p s encoding).refinement w).2 =
        obstructionZero (RefinedNormalForm (prepared p s encoding).reduction
          (prepared p s encoding).schema (prepared p s encoding).refinement) ∧
    (prepared p s encoding).refinement.anomalyEq.r
      ((prepared p s encoding).refinement.anomalyCoordinate w.source w.coordinateDomain)
      (prepared p s encoding).refinement.zero)

theorem actual_source_Z_and_all_original_anomaly_domains_are_compatible
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble) : AnomalyCompatible q := by
  refine ⟨(receivePoint q).parent.val.Z.original,?_,actual_current_Z_guard_is_derived q physicalAdmission,?_⟩
  · intro w
    obtain ⟨u,hu,hc⟩ := every_original_A5_record_has_compatible_performance p s encoding V J a sectors product coupled n laws q physicalAdmission w
    exact ⟨u,hu,hc,original_A5_derives_source_AnLed_zero y d0.assemble physicalAdmission (originalProbe p s encoding u.domain)⟩
  · intro w
    exact original_SR5_PSM6_anomaly_handoff (prepared p s encoding).reduction
      (prepared p s encoding).schema (prepared p s encoding).admitted
      (prepared p s encoding).refinement physicalAdmission w

/-- The source's WHOLE original Type-valued paired comparison, unchanged by
exact application reindexing. It is not replaced by an answer-equality flag. -/
def OriginalComparisonOf (t : ActualPair n laws q) : Type :=
  (L (prepared p s encoding).refinement (candidate (prepared p s encoding)).val
    (candidate (prepared p s encoding)).property).OriginalComparison
      (forgetRequest n t.left) (forgetRequest n t.right)

def ResidualCompatible : Prop :=
  (receivePoint q).parent.val.V = V ∧
  (∀ w : Active (qualifiedInventory n laws q),
    (receiveOriginalPair n laws q w).test.val = w) ∧
  (∀ t : ActualPair n laws q,
    Nonempty (OriginalComparisonOf q t) ∧
    normalizedLeft (receivePoint q).parent.val.V t.test.val = rawLeft (qualifiedInventory n laws q) t.test.val ∧
    normalizedRight (receivePoint q).parent.val.V t.test.val = rawRight (qualifiedInventory n laws q) t.test.val) ∧
  forgetFullV (receivePoint q).parent.val.V = forgetFullV V

theorem actual_whole_RedCh_and_lawful_residual_readers_are_compatible : ResidualCompatible q :=
  ⟨rfl,every_original_active_comparison_is_consumed n laws q,
    fun t => ⟨⟨actualPairOriginalComparison n laws q t⟩,
      actual_pair_normalized_left_is_same_source_reply n laws q t,
      actual_pair_normalized_right_is_same_source_reply n laws q t⟩,
    same_point_retains_full_original_RedCh n laws q⟩

def DeformationPersistent : Prop :=
  (receivePoint q).parent.val.DefBase = baseline ∧
  (∀ (request : dSchema.Request baseline) (domain : dSchema.Domain baseline request),
    ∃ u : NativePerformance p s encoding P J V a sectors product coupled dSchema n,
      u.request = request ∧ HEq u.domain domain) ∧
  ∀ u : NativePerformance p s encoding P J V a sectors product coupled dSchema n,
    (beforeNative p s encoding P J V a sectors product coupled dSchema n u ↔
      afterNative p s encoding P J V a sectors product coupled dSchema n u) ∧
    ((¬ beforeNative p s encoding P J V a sectors product coupled dSchema n u) ↔
      ¬ afterNative p s encoding P J V a sectors product coupled dSchema n u) ∧
    (beforeCoordinate p s encoding P J V a sectors product coupled dSchema g n laws q u ↔
      afterCoordinate p s encoding P J V a sectors product coupled dSchema g n laws q u) ∧
    ((¬ beforeCoordinate p s encoding P J V a sectors product coupled dSchema g n laws q u) ↔
      ¬ afterCoordinate p s encoding P J V a sectors product coupled dSchema g n laws q u)

theorem actual_original_baseline_comparisons_and_distinctions_persist : DeformationPersistent q :=
  ⟨source_qualified_parent_keeps_same_whole_baseline p s encoding P J V a sectors product coupled dSchema g n laws q,
    every_original_admitted_continuation_has_native_performance p s encoding P J V a sectors product coupled dSchema n,
    fun u => ⟨actual_native_continuation_preserves_original_comparison p s encoding P J V a sectors product coupled dSchema g n laws q u,
      actual_native_continuation_preserves_original_distinction p s encoding P J V a sectors product coupled dSchema g n laws q u,
      actual_coordinate_continuation_preserves_original_comparison p s encoding P J V a sectors product coupled dSchema g n laws q u,
      actual_coordinate_continuation_preserves_original_distinction p s encoding P J V a sectors product coupled dSchema g n laws q u⟩⟩

/-- ORIGINAL seven-clause point-consumer predicate under its original
qualified source hypotheses. It does not classify arbitrary candidate moduli,
derive unconditional source existence or assert full SR4/root admission. -/
def Klat : Prop := WitnessBearing q ∧ QuotientStable q classSource ∧ RepresentationAttached q ∧
  RatioCompatible q ∧ AnomalyCompatible q ∧ ResidualCompatible q ∧ DeformationPersistent q

theorem all_seven_original_Klat_consumer_clauses
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble) : Klat q classSource :=
  ⟨original_source_is_witness_bearing q,original_quotient_and_all_native_lifts_are_stable q classSource,
    actual_source_representation_and_product_are_attached q,complete_ratio_fiber_is_compatible q,
    actual_source_Z_and_all_original_anomaly_domains_are_compatible q physicalAdmission,
    actual_whole_RedCh_and_lawful_residual_readers_are_compatible q,
    actual_original_baseline_comparisons_and_distinctions_persist q⟩

end CurrentPoint
end AASC.SMOriginalKlat
