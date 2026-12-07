import SSMPhysicalOperativeRawFieldOccupation
import SSMOriginalReceivingRawResponseHistory
import OSRNetworkLicensing
import OSRNetworkTransport
import SSMOriginalWholeDiagramProducer

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingRawResponseGrammar

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]
variable (z : GenerationPacket.EdgePhases I) (F : GenerationPacket.OriginalFamilyBasis I)
variable (μ : {r : ℝ // 0 < r}) (j : Fin (n+1)) (t : Set.Icc (0 : ℝ) 1)

/-- Read the original marked site at the supplied site ordinal and apparatus time. -/
def markedPoint : CoordinatePoint :=
  srEventCoordinates (networkOriginalObserve a s Ω n
    (preparedNeutralSource a s Ω n I z F μ).old (.siteEvent j t.val))

variable (hp : markedPoint a s Ω n I z F μ j t ∈ Ω)

/-- Form the actual occupied potential at the marked point, before executing the comparison. -/
def atMarkedSite : RawFormedFieldSource a s Ω n I :=
  occupiedOriginalFunctionSource a s Ω n I z F μ (markedPoint a s Ω n I z F μ j t) hp

local notation "X" => atMarkedSite a s Ω n I z F μ j t hp

/-- Actual clock license for the same ordinal in the original network of the field input. -/
def markedLicense : LicensedJointSRReceiver a s Ω :=
  licensedNetworkSite a s Ω n (X).base.old
    (actual_occupied_function_source_gate a s Ω n I z F μ _ hp).2 j

theorem marked_license_reads_original :
    licensedJointSRSource a s Ω (markedLicense a s Ω n I z F μ j t hp) =
      networkRawJoint a s Ω n (X).base.old j := rfl

theorem marked_input_reads_clock_event :
    let d := (X).base.old.data
    srEventCoordinates (srMarkedClockEvent a.mass (networkBaseJoint a s Ω n d j).clock.record
      (srPassiveMarkedTime a.mass d.frame d.origin (siteRecord a.mass d.sites j) t.val)) =
      (X).point := by
  exact congrArg (fun e => srEventCoordinates e)
    (raw_network_clock_actual_same_event a s Ω n (X).base.old.data
      (actual_occupied_function_source_gate a s Ω n I z F μ _ hp).2 j t.val)

/-- The complete endpoint obtained by the original successful old-extend branch. -/
def extendedEndpoint (x : RawFormedFieldSource a s Ω n I) : RawFormedFieldSource a s Ω n I :=
  {x with base := {x.base with old := {x.base.old with
    data := {x.base.old.data with hi := x.base.old.data.hi + (1/2 : ℝ)}}}}

local notation "Y" => extendedEndpoint a s Ω n I X

theorem marked_comparison_step :
    rawFieldExecute a s Ω n I (.compare fieldEntryProbe (1/2)) X = some Y := by
  have increment : (fieldEntryProbe
      (physicalResponse (formedConnectionJet (X).point (X).potential))).re - 1/2 = (1/2 : ℝ) := by
    change (fieldEntryProbe (physicalResponse (formedConnectionJet
      (markedPoint a s Ω n I z F μ j t)
      (occupiedConnectionAt (markedPoint a s Ω n I z F μ j t))))).re - 1/2 = (1/2 : ℝ)
    rw [actual_occupied_field_entry]
    norm_num
  have nonneg : (0 : ℝ) ≤ 1/2 := by norm_num
  simp only [rawFieldExecute]
  rewrite [increment]
  simp only [baseStep, networkOperation, networkDataOperation]
  rewrite [if_pos nonneg]
  rfl

/-- Issue the physical receiving history using the comparison's own labelled code. -/
def comparisonHistory :
    SSMOriginalReceivingRawResponseHistory.History a s Ω n PhysicalFieldResponse
      (NeutralSource a s Ω n I) :=
  ⟨fieldProjection a s Ω n I X,
    fieldReceiverCode Ω n (X).point (.compare fieldEntryProbe (1/2))⟩

theorem marked_comparison_history_qualified :
    SSMOriginalReceivingRawResponseHistory.historyGate a s Ω n PhysicalFieldResponse
      (NeutralSource a s Ω n I) (comparisonHistory a s Ω n I z F μ j t hp) := by
  constructor
  · exact actual_occupied_function_source_gate a s Ω n I z F μ _ hp
  · apply (SSMOriginalReceivingRawResponseHistory.actual_no_failure_iff_endpoint
      a s Ω n PhysicalFieldResponse (NeutralSource a s Ω n I) _ _).mpr
    refine ⟨fieldProjection a s Ω n I Y, ?_⟩
    change run a s Ω n PhysicalFieldResponse (NeutralSource a s Ω n I)
      (fieldReceiverCode Ω n (X).point (.compare fieldEntryProbe (1/2)))
      (fieldProjection a s Ω n I X) = some (fieldProjection a s Ω n I Y)
    rw [← actual_raw_field_primitive_square, marked_comparison_step, Option.map_some]

/-- The original network's continuation warrant includes both execution and soundness
of the extended network. -/
theorem marked_continuation_warrant :
    (networkTask a s Ω n).contOriginalWarrant (X).base.old (.extend (1/2)) (Y).base.old := by
  have nonneg : (0 : ℝ) ≤ 1/2 := by norm_num
  have step : networkOperation a s Ω n (.extend (1/2)) (X).base.old = some (Y).base.old := by
    simp only [networkOperation, networkDataOperation]
    rewrite [if_pos nonneg]
    rfl
  exact ⟨step, network_operation_preserves_actual_sound_region a s Ω n _ _ _
    (actual_occupied_function_source_gate a s Ω n I z F μ _ hp).2 step⟩

/-- Same retained ordinal and time. Restricting the actual source and its extended
network to that singleton gives the very same full old network. -/
theorem marked_restriction_and_site_readback :
    (networkOperation a s Ω n (.restrict t.val t.val) (X).base.old).isSome = true ∧
    networkOperation a s Ω n (.restrict t.val t.val) (Y).base.old =
      networkOperation a s Ω n (.restrict t.val t.val) (X).base.old ∧
    srEventCoordinates (networkOriginalObserve a s Ω n (Y).base.old (.siteEvent j t.val)) =
      (X).point := by
  have before : (X).base.old.data.lo ≤ t.val ∧ t.val ≤ t.val ∧ t.val ≤ (X).base.old.data.hi :=
    ⟨t.property.1, le_rfl, t.property.2⟩
  have after : (Y).base.old.data.lo ≤ t.val ∧ t.val ≤ t.val ∧ t.val ≤ (Y).base.old.data.hi := by
    refine ⟨t.property.1, le_rfl, ?_⟩
    change t.val ≤ (1 : ℝ) + 1/2
    linarith [t.property.2]
  refine ⟨?_, ?_, rfl⟩
  · simp only [networkOperation, networkDataOperation]
    rewrite [if_pos before]
    rfl
  · simp only [networkOperation, networkDataOperation]
    rewrite [if_pos before, if_pos after]
    rfl

/-- The prepared network has no registered exchange in its actual schedule. -/
theorem marked_source_has_no_scheduled_exchange (index : ℕ) (correction : ℝ) :
    ¬ requestDomain a s Ω n (X).base.old.data index correction := by
  rintro ⟨r, registered, _⟩
  change ([] : List (ExchangeRequest n))[index]? = some r at registered
  cases index <;> simp at registered

end AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136

namespace AASC.SMOriginalOwnerIntroduction136

open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMA4Origin AASC.SMA4Retention
open AASC.SMWholeSourceReader AASC.SMOriginalProbeFactory
open AASC.SMOriginalContextAttachment AASC.SMOriginalNeutralRequest
open AASC.SMOriginalNeutralQueryInventory AASC.SMSourceReaderCall104
open AASC.SMOriginalNativeSourceBinding

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {f : Formation y} {R : ResponseGraphs k}
  (p : Programme R f) (J : OriginalSourceRelations p)
  {role : LedgerRole} {reader : p.AD role}

/-- The classified index, input value and both authorities come from the original admitted entry. -/
def readerFromEntry {i : ParticleIndex k f} {e : NativeE R i}
    (entry : ApplicationEntry p i e role reader) (admission : SourceAdmission p J entry) :
    ReaderCall p J reader :=
  fromProbe p J (AASC.SMSourceAdmittedLocalObservers103.probeFromAdmission p J admission)

def applicationFromEntry {i : ParticleIndex k f} {e : NativeE R i}
    (entry : ApplicationEntry p i e role reader) (admission : SourceAdmission p J entry) :
    AASC.SMSourceAdmittedLocalObservers103.AdmittedApplication p J
      (toProbe p J (readerFromEntry p J entry admission)) :=
  AASC.SMSourceAdmittedLocalObservers103.applicationFromAdmission p J entry admission

/-- The operation uses the same classified operands and source domain as the reader. -/
def operationDomain104 (call : ReaderCall p J reader) :
    OperationDomain (sourceOwner p J) (sourceOperation p J call) (input p J call) :=
  ⟨call.value,AASC.SMSourceAdmittedLocalObservers103.actualDomain p J (toProbe p J call),rfl⟩

def operationAuthority104 (call : ReaderCall p J reader) :
    (sourceOwner p J).operations.authority (sourceOperation p J call).address
      (sourceOperation p J call).effect (sourceOperation p J call).use
      (operationDomain104 p J call).value (operationDomain104 p J call).original :=
  call.authority

/-- Each execution field comes from this call's own admitted application. -/
def operationExecution104 {call : ReaderCall p J reader}
    (app : AASC.SMSourceAdmittedLocalObservers103.AdmittedApplication p J (toProbe p J call)) :
    OperationExecution (sourceOwner p J) (operationDomain104 p J call) where
  authority := operationAuthority104 p J call
  result := (sourceExecution p J app).result
  action := (sourceExecution p J app).action
  persistence := (sourceExecution p J app).persistence

def occurrenceFromEntry {i : ParticleIndex k f} {e : NativeE R i}
    (entry : ApplicationEntry p i e role reader) (admission : SourceAdmission p J entry) :
    OperationOccurrence (sourceOwner p J) where
  input := input p J (readerFromEntry p J entry admission)
  operation := sourceOperation p J (readerFromEntry p J entry admission)
  domain := operationDomain104 p J (readerFromEntry p J entry admission)
  execution := operationExecution104 p J (call := readerFromEntry p J entry admission)
    (applicationFromEntry p J entry admission)

theorem occurrence_input_from_entry {i : ParticleIndex k f} {e : NativeE R i}
    (entry : ApplicationEntry p i e role reader) (admission : SourceAdmission p J entry) :
    (occurrenceFromEntry p J entry admission).input = inputFrame R i e := rfl

theorem occurrence_output_from_entry {i : ParticleIndex k f} {e : NativeE R i}
    (entry : ApplicationEntry p i e role reader) (admission : SourceAdmission p J entry) :
    operationOutput (sourceOwner p J) (occurrenceFromEntry p J entry admission).execution =
      resultFrame p entry :=
  application_result_keeps_whole_classified_frame p J (call := readerFromEntry p J entry admission)
    (applicationFromEntry p J entry admission)

variable (c : OriginalComposition (sourceOwner p J))

/-- Compute every pre-execution position of the actual source104 declaration. -/
theorem declared_position_is_original_observation
    (par : Parameter (originalDeclarations p J c))
    (pos : Invocation (sourceOwner p J) c (parameterRequest (originalDeclarations p J c) par).formed) :
    requestedAt (parameterRequest (originalDeclarations p J c) par).formed pos =
      .observation (sourceAtom p J par.declaration.2.2) := rfl

theorem declared_position_cannot_be_operation
    (par : Parameter (originalDeclarations p J c))
    (pos : Invocation (sourceOwner p J) c (parameterRequest (originalDeclarations p J c) par).formed)
    (op : Operation (sourceOwner p J)) :
    requestedAt (parameterRequest (originalDeclarations p J c) par).formed pos ≠ .operation op := by
  rw [declared_position_is_original_observation p J c par pos]
  intro h
  cases h

/-- All 711 plugs over the actual source104 declaration family preserve its atomic head. -/
theorem inventory_image_cannot_request_operation {L : PSM1Operand y}
    {src : OriginalSource L (sourceOwner p J) (sourcePorts p J)}
    (point : SourceInstance (originalDeclarations p J c) src)
    (pos : Invocation (sourceOwner p J) c point.image) (op : Operation (sourceOwner p J)) :
    requestedAt point.image pos ≠ .operation op := by
  let isAtom : Code (sourceOwner p J) → Bool
    | .atom _ => true
    | .output _ _ => false
  have preserves : ∀ {l r : Code (sourceOwner p J)} {lf : Formed (sourceOwner p J) c l}
      {rf : Formed (sourceOwner p J) c r}, ContextApplication lf rf → isAtom l = isAtom r := by
    intro l r lf rf app
    cases app <;> rfl
  have atomic : isAtom point.imageCode = true :=
    (preserves (AASC.SMOriginalNeutralQueryInventory.application point.plug)).symm
  have exclude : ∀ {code : Code (sourceOwner p J)} (formed : Formed (sourceOwner p J) c code)
      (j : Invocation (sourceOwner p J) c formed), isAtom code = true →
      requestedAt formed j ≠ .operation op := by
    intro code formed j h
    cases formed with
    | atom =>
      intro same
      cases same
    | output => cases h
  exact exclude point.image pos atomic

/-- The exact additional formation datum for an operation followed by this original atom. -/
theorem head_formation_iff_original_declaration (call : ReaderCall p J reader)
    (tail : Declared p J) :
    Nonempty (Formed (sourceOwner p J) c
      (.output (sourceOperation p J call) (.atom (sourceAtom p J tail.2.2)))) ↔
    Nonempty (c.Declaration (sourceOperation p J call) (.atom (sourceAtom p J tail.2.2))) := by
  constructor
  · rintro ⟨formed⟩
    cases formed
    exact ⟨by assumption⟩
  · rintro ⟨decl⟩
    exact ⟨.output (sourceOperation p J call) (.atom (sourceAtom p J tail.2.2))
      (.atom (sourceAtom p J tail.2.2)) decl⟩

/-- The declaration supplies the ordering. The pre-effect operation port comes from the same call. -/
def markedOperationHead (call : ReaderCall p J reader) (tail : Declared p J)
    (decl : c.Declaration (sourceOperation p J call) (.atom (sourceAtom p J tail.2.2))) :
    Marked (sourcePorts p J) (Formed.output (c := c) (sourceOperation p J call)
      (.atom (sourceAtom p J tail.2.2)) (.atom (sourceAtom p J tail.2.2)) decl) :=
  AASC.SMOriginalNeutralQueryInventory.Marked.outputHole
    (ports := sourcePorts p J) (c := c) (sourceOperation p J call)
    (show (sourcePorts p J).OperationPort (sourceOperation p J call) from
      Sigma.mk (⟨role,reader,call⟩ : Declared p J) (PLift.up rfl))
    (.atom (sourceAtom p J tail.2.2)) decl (.atomFixed (sourceAtom p J tail.2.2))

theorem marked_head_is_requested_operation (call : ReaderCall p J reader) (tail : Declared p J)
    (decl : c.Declaration (sourceOperation p J call) (.atom (sourceAtom p J tail.2.2))) :
    markedPositions (markedOperationHead p J c call tail decl) (Sum.inl ()) ∧
      requestedAt (Formed.output (c := c) (sourceOperation p J call)
        (.atom (sourceAtom p J tail.2.2)) (.atom (sourceAtom p J tail.2.2)) decl) (Sum.inl ()) =
        .operation (sourceOperation p J call) := ⟨True.intro,rfl⟩

end AASC.SMOriginalOwnerIntroduction136

namespace AASC.SMOriginalPreDispatch136.BaselineBoundary

open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource
open AASC.SMLatticeContinuation AASC.SMAuthoritativeRatio
open AASC.SMOriginalQualifiedPhaseInterpreter072

variable {I : Type} {D : I} {y : OriginalYD I D}
  {d : OriginalPreparation y}
  {o : AASC.SMCharacterOperation.OriginalOperations d.particles}

/-- Interface test. Keep the original request, original domain evidence and
    full packet, adding one independent factor to the admission fibre. -/
def guardedSchema (w : CurrentOwner d o) (G : Type) :
    BaselineSchema (programme w.base) (state w.base) (encoding w.base)
      (latticeProgramme w.base) w.J w.a.DefBase where
  Request := w.dSchema.Request
  Domain := fun b r => w.dSchema.Domain b r × G
  ProbeCorrespondence := fun b r h => w.dSchema.ProbeCorrespondence b r h.1
  probes := fun b r h => w.dSchema.probes b r h.1
  packet := fun b r h correspondence => w.dSchema.packet b r h.1 correspondence

theorem whole_packet_readback (w : CurrentOwner d o) (G : Type)
    (b : w.a.DefBase) (r : w.dSchema.Request b) (h : w.dSchema.Domain b r × G) :
    baselinePacket (programme w.base) (state w.base) (encoding w.base)
        (latticeProgramme w.base) w.J (guardedSchema w G) b r h =
      baselinePacket (programme w.base) (state w.base) (encoding w.base)
        (latticeProgramme w.base) w.J w.dSchema b r h.1 := rfl

/-- The only affected expanded qualification clause concerns deformation.
    Its comparison on the restricted fibre is the original comparison at h.1. -/
def guardedCurrent (w : CurrentOwner d o) (G : Type) : CurrentOwner d o :=
  { w with
    dSchema := guardedSchema w G
    qualification := {
      psm4 := w.qualification.psm4
      sr2 := w.qualification.sr2
      sr3 := by
        intro clause
        have original := expanded_clause_retains_original
          (programme w.base) (state w.base) (encoding w.base) (latticeProgramme w.base)
          w.J w.value w.a w.sectors w.product w.coupled w.dSchema w.qualifications
          clause _ (w.qualification.sr3 clause)
        cases clause
        case deformation =>
          exact ⟨original, fun r h => (w.qualification.sr3 .deformation).2 r h.1⟩
        all_goals exact original
    } }

/-- The full point in the original, unexpanded qualification, including SR3. -/
def originalQualifiedPoint (w : CurrentOwner d o) :=
  forgetExpandedPoint (programme w.base) (state w.base) (encoding w.base)
    (latticeProgramme w.base) w.J w.value w.a w.sectors w.product w.coupled
    w.dSchema w.qualifications (receivePoint w.qualification)

theorem full_original_point_readback (w : CurrentOwner d o) (G : Type) :
    originalQualifiedPoint (guardedCurrent w G) = originalQualifiedPoint w := rfl

theorem original_owner_readback (w : CurrentOwner d o) (G : Type)
    (ops : AASC.SMOriginalContextAttachment.OriginalOperations
      (AASC.SMCharacterOperation.graphs o)) :
    AASC.SMOriginalSourceInvocation073.computedOwner (guardedCurrent w G) ops =
      AASC.SMOriginalSourceInvocation073.computedOwner w ops := rfl

def admittedAtBaseline (w : CurrentOwner d o) : Type :=
  Σ r : w.dSchema.Request w.baseline, w.dSchema.Domain w.baseline r

/-- The entire admission fibre factors, including the dependent original receipt. -/
def admittedFactor (w : CurrentOwner d o) (G : Type) :
    admittedAtBaseline (guardedCurrent w G) ≃ (admittedAtBaseline w × G) where
  toFun a := (⟨a.1, a.2.1⟩, a.2.2)
  invFun a := ⟨a.1.1, a.1.2, a.2⟩
  left_inv := by rintro ⟨r, h, g⟩; rfl
  right_inv := by rintro ⟨⟨r, h⟩, g⟩; rfl

/-- Interface counterexample only. It changes the admission fibre in the
    test presentation; it asserts no rejection by the actual physical source. -/
theorem no_issuance_from_backend_alone (w : CurrentOwner d o)
    (ops : AASC.SMOriginalContextAttachment.OriginalOperations
      (AASC.SMCharacterOperation.graphs o)) :
    ¬ (∀ v : CurrentOwner d o,
      AASC.SMOriginalSourceInvocation073.computedOwner v ops =
        AASC.SMOriginalSourceInvocation073.computedOwner w ops →
      Nonempty (admittedAtBaseline v)) := by
  intro issue
  obtain ⟨a⟩ := issue (guardedCurrent w Empty) (original_owner_readback w Empty ops)
  exact (admittedFactor w Empty a).2.elim

open AASC.SMOriginalSourceInvocation073 AASC.SMA4Retention

/-- Every native-facing component is copied at its original dependent type.
    The changed full CurrentOwner lives at the separate pre-answer baseline. -/
def guardedInvocationOwner (v : Owner d o) (G : Type) : Owner d o where
  current := guardedCurrent v.current G
  operations := v.operations
  composition := v.composition
  ports := v.ports
  declarations := v.declarations
  lie := v.lie
  candidate := v.candidate
  graphs := v.graphs
  domainTests := v.domainTests

theorem native_inventory_readback (v : Owner d o) (G : Type) :
    (guardedInvocationOwner v G).backend = v.backend ∧
    (guardedInvocationOwner v G).composition = v.composition ∧
    (guardedInvocationOwner v G).ports = v.ports ∧
    (guardedInvocationOwner v G).declarations = v.declarations ∧
    (guardedInvocationOwner v G).lie = v.lie ∧
    (guardedInvocationOwner v G).candidate = v.candidate ∧
    (guardedInvocationOwner v G).graphs = v.graphs ∧
    (guardedInvocationOwner v G).domainTests = v.domainTests :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def guardedInvocation (v : Owner d o) (G : Type) (i : v.Invocation) :
    (guardedInvocationOwner v G).Invocation := ⟨i.point, i.position⟩

theorem pointed_native_request_readback (v : Owner d o) (G : Type) (i : v.Invocation) :
    (guardedInvocation v G i).point = i.point ∧
    (guardedInvocation v G i).position = i.position ∧
    (guardedInvocation v G i).request = i.request := ⟨rfl, rfl, rfl⟩

theorem active_fibre_readback (v : Owner d o) (G : Type) (i : v.Invocation)
    (input : SourceFrame v.backend.native) :
    (guardedInvocationOwner v G).Active (guardedInvocation v G i) input =
      v.Active i input := rfl

/-- A supplied 073 active receipt survives at its exact point, position and
    input, even in the comparison presentation with an empty 585 admission. -/
theorem active_without_baseline_at_same_native_occurrence
    (v : Owner d o) (i : v.Invocation) (input : SourceFrame v.backend.native)
    (active : v.Active i input) :
    Nonempty ((guardedInvocationOwner v Empty).Active (guardedInvocation v Empty i) input) ∧
      ¬ Nonempty (admittedAtBaseline (guardedInvocationOwner v Empty).current) := by
  refine ⟨⟨active⟩, ?_⟩
  rintro ⟨a⟩
  exact (admittedFactor v.current Empty a).2.elim

end AASC.SMOriginalPreDispatch136.BaselineBoundary


#check AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.markedPoint
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.markedPoint
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.atMarkedSite
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.atMarkedSite
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.markedLicense
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.markedLicense
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.marked_license_reads_original
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.marked_license_reads_original
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.marked_input_reads_clock_event
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.marked_input_reads_clock_event
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.extendedEndpoint
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.extendedEndpoint
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.marked_comparison_step
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.marked_comparison_step
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.comparisonHistory
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.comparisonHistory
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.marked_comparison_history_qualified
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.marked_comparison_history_qualified
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.marked_continuation_warrant
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.marked_continuation_warrant
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.marked_restriction_and_site_readback
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.marked_restriction_and_site_readback
#check AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.marked_source_has_no_scheduled_exchange
#print axioms AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136.marked_source_has_no_scheduled_exchange
#check AASC.SMOriginalOwnerIntroduction136.readerFromEntry
#print axioms AASC.SMOriginalOwnerIntroduction136.readerFromEntry
#check AASC.SMOriginalOwnerIntroduction136.applicationFromEntry
#print axioms AASC.SMOriginalOwnerIntroduction136.applicationFromEntry
#check AASC.SMOriginalOwnerIntroduction136.operationDomain104
#print axioms AASC.SMOriginalOwnerIntroduction136.operationDomain104
#check AASC.SMOriginalOwnerIntroduction136.operationAuthority104
#print axioms AASC.SMOriginalOwnerIntroduction136.operationAuthority104
#check AASC.SMOriginalOwnerIntroduction136.operationExecution104
#print axioms AASC.SMOriginalOwnerIntroduction136.operationExecution104
#check AASC.SMOriginalOwnerIntroduction136.occurrenceFromEntry
#print axioms AASC.SMOriginalOwnerIntroduction136.occurrenceFromEntry
#check AASC.SMOriginalOwnerIntroduction136.occurrence_input_from_entry
#print axioms AASC.SMOriginalOwnerIntroduction136.occurrence_input_from_entry
#check AASC.SMOriginalOwnerIntroduction136.occurrence_output_from_entry
#print axioms AASC.SMOriginalOwnerIntroduction136.occurrence_output_from_entry
#check AASC.SMOriginalOwnerIntroduction136.declared_position_is_original_observation
#print axioms AASC.SMOriginalOwnerIntroduction136.declared_position_is_original_observation
#check AASC.SMOriginalOwnerIntroduction136.declared_position_cannot_be_operation
#print axioms AASC.SMOriginalOwnerIntroduction136.declared_position_cannot_be_operation
#check AASC.SMOriginalOwnerIntroduction136.inventory_image_cannot_request_operation
#print axioms AASC.SMOriginalOwnerIntroduction136.inventory_image_cannot_request_operation
#check AASC.SMOriginalOwnerIntroduction136.head_formation_iff_original_declaration
#print axioms AASC.SMOriginalOwnerIntroduction136.head_formation_iff_original_declaration
#check AASC.SMOriginalOwnerIntroduction136.markedOperationHead
#print axioms AASC.SMOriginalOwnerIntroduction136.markedOperationHead
#check AASC.SMOriginalOwnerIntroduction136.marked_head_is_requested_operation
#print axioms AASC.SMOriginalOwnerIntroduction136.marked_head_is_requested_operation
#check AASC.SMOriginalPreDispatch136.BaselineBoundary.guardedSchema
#print axioms AASC.SMOriginalPreDispatch136.BaselineBoundary.guardedSchema
#check AASC.SMOriginalPreDispatch136.BaselineBoundary.whole_packet_readback
#print axioms AASC.SMOriginalPreDispatch136.BaselineBoundary.whole_packet_readback
#check AASC.SMOriginalPreDispatch136.BaselineBoundary.guardedCurrent
#print axioms AASC.SMOriginalPreDispatch136.BaselineBoundary.guardedCurrent
#check AASC.SMOriginalPreDispatch136.BaselineBoundary.originalQualifiedPoint
#print axioms AASC.SMOriginalPreDispatch136.BaselineBoundary.originalQualifiedPoint
#check AASC.SMOriginalPreDispatch136.BaselineBoundary.full_original_point_readback
#print axioms AASC.SMOriginalPreDispatch136.BaselineBoundary.full_original_point_readback
#check AASC.SMOriginalPreDispatch136.BaselineBoundary.original_owner_readback
#print axioms AASC.SMOriginalPreDispatch136.BaselineBoundary.original_owner_readback
#check AASC.SMOriginalPreDispatch136.BaselineBoundary.admittedAtBaseline
#print axioms AASC.SMOriginalPreDispatch136.BaselineBoundary.admittedAtBaseline
#check AASC.SMOriginalPreDispatch136.BaselineBoundary.admittedFactor
#print axioms AASC.SMOriginalPreDispatch136.BaselineBoundary.admittedFactor
#check AASC.SMOriginalPreDispatch136.BaselineBoundary.no_issuance_from_backend_alone
#print axioms AASC.SMOriginalPreDispatch136.BaselineBoundary.no_issuance_from_backend_alone
#check AASC.SMOriginalPreDispatch136.BaselineBoundary.guardedInvocationOwner
#print axioms AASC.SMOriginalPreDispatch136.BaselineBoundary.guardedInvocationOwner
#check AASC.SMOriginalPreDispatch136.BaselineBoundary.native_inventory_readback
#print axioms AASC.SMOriginalPreDispatch136.BaselineBoundary.native_inventory_readback
#check AASC.SMOriginalPreDispatch136.BaselineBoundary.guardedInvocation
#print axioms AASC.SMOriginalPreDispatch136.BaselineBoundary.guardedInvocation
#check AASC.SMOriginalPreDispatch136.BaselineBoundary.pointed_native_request_readback
#print axioms AASC.SMOriginalPreDispatch136.BaselineBoundary.pointed_native_request_readback
#check AASC.SMOriginalPreDispatch136.BaselineBoundary.active_fibre_readback
#print axioms AASC.SMOriginalPreDispatch136.BaselineBoundary.active_fibre_readback
#check AASC.SMOriginalPreDispatch136.BaselineBoundary.active_without_baseline_at_same_native_occurrence
#print axioms AASC.SMOriginalPreDispatch136.BaselineBoundary.active_without_baseline_at_same_native_occurrence
