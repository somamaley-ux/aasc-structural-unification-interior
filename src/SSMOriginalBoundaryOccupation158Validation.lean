import SSMOriginalFermionRestriction157Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalBoundaryOccupation158

open AASC.SMA5 AASC.SMOriginalContinuationSite
open AASC.SMOriginalQualifiedNativeSourceIndependent731b
open AASC.SMOriginalInvariantFunctionSource111 (Packet)
open AASC.SMOriginalInterpretedSourceContext111

section OriginalFibre
variable {c : TargetContext} (p : Packet c) (N : NativeData (baseSource p))

/-- Reconstruct the pointed evaluation from its original expression tree, including
    both evaluations at a composite node. -/
theorem evaluation_section {i j : (source p N).Label} {e : Expr (source p N) i j}
    {a : A1Reading ((source p N).nativeValues i)} {b : A1Reading ((source p N).nativeValues j)}
    (actual : Evaluation (source p N) e a b) :
    liftEvaluation p N (projectEvaluation p N actual) = actual := by
  induction actual with
  | identity r => rfl
  | primitive code occurrence => rfl
  | comp first second ihFirst ihSecond =>
      simp only [liftEvaluation,projectEvaluation,ihFirst,ihSecond]

theorem occurrence_section {U : c.Domain} {x : Presentation (baseSource p) U}
    {j : p.header.Label}
    {e : AASC.SMOriginalNativeQuerySourceIndependent731b.Expr p.header.Code (p.header.localType U) j}
    (actual : QueryOccurrence (source p N) x e) :
    liftQueryOccurrence p N (projectQueryOccurrence p N actual) = actual := by
  cases actual
  simp only [liftQueryOccurrence,projectQueryOccurrence,evaluation_section]

variable {U V : c.Domain} {x : Presentation (baseSource p) U} {y : Presentation (baseSource p) V}

theorem original_code_injective :
    Function.Injective (originalContinuation p N (x := x) (y := y)) := by
  intro first second equal
  have inner := eq_of_heq (Sigma.mk.inj equal).2
  have code : Code.original first = (Code.original second : Code p N x y) :=
    eq_of_heq (Sigma.mk.inj inner).2
  exact Code.original.inj code

theorem admission_constructor_injective (raw : RawArrow (baseSource p) N x y) :
    Function.Injective (fun a : Admission (baseSource p) N raw =>
      (⟨raw,a⟩ : Arrow (baseSource p) N x y)) := by
  intro first second equal
  exact eq_of_heq (Arrow.mk.inj equal).2

/-- On this literal original descriptor the old admission can be computed from
    any independently admitted pointed arrow at the stored continuation. The
    return equation includes its native raw map, Omega and both occurrences. -/
def recoverAtDescriptor (raw : RawArrow (baseSource p) N x y)
    (g : Arrow (source p N) (identityNativeData p N) x y)
    (same : g.raw.continuation = originalContinuation p N raw) :
    {a : Admission (baseSource p) N raw // retainOriginalArrow p N ⟨raw,a⟩ = g} := by
  rcases g with ⟨⟨i,k,operation⟩,admitted⟩
  cases operation with
  | original base =>
    cases base with
    | original stored =>
      have key : stored = raw := original_code_injective p N same
      subst raw
      rcases admitted with ⟨omega,supported,src,tgt,preserves⟩
      refine ⟨⟨omega,supported.2,projectQueryOccurrence p N src,
        projectQueryOccurrence p N tgt,preserves⟩,?_⟩
      simp only [retainOriginalArrow,embedBaseArrow,embedOriginalArrow,occurrence_section]
  | noChange a =>
    have impossible := congrArg (Continuation.nativeFunction? p N) same
    change some id = (none : Option (_ → _)) at impossible
    cases impossible

/-- The equivalence is on one stored old descriptor at its two presentations.
    Distinct admissions may have distinct Omega or native query receipts. -/
def admissionFibreEquiv (raw : RawArrow (baseSource p) N x y) :
    Admission (baseSource p) N raw ≃
      {g : Arrow (source p N) (identityNativeData p N) x y //
        g.raw.continuation = originalContinuation p N raw} where
  toFun a := ⟨retainOriginalArrow p N ⟨raw,a⟩,rfl⟩
  invFun g := (recoverAtDescriptor p N raw g.1 g.2).1
  left_inv a := admission_constructor_injective p N raw
    (retained_original_arrows_injective p N
      (recoverAtDescriptor p N raw (retainOriginalArrow p N ⟨raw,a⟩) rfl).2)
  right_inv g := Subtype.ext (recoverAtDescriptor p N raw g.1 g.2).2

theorem admission_data_iff (raw : RawArrow (baseSource p) N x y)
    (a b : Admission (baseSource p) N raw) :
    a = b ↔ a.omega = b.omega ∧ a.source = b.source ∧ a.target = b.target := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩
  · rcases a with ⟨wa,sa,xa,ya,pa⟩
    rcases b with ⟨wb,sb,xb,yb,pb⟩
    rintro ⟨hw,hx,hy⟩
    change wa = wb at hw
    change xa = xb at hx
    change ya = yb at hy
    cases hw
    cases hx
    cases hy
    rfl

end OriginalFibre

section AtOwner
open AASC.SMOriginalAddressJoint114 (originalSource originalYD)
open AASC.SMOriginalUnitReceiving113
open AASC.SMOriginalAssemblyEndpoint112 (recoverNative)
open AASC.SMOriginalNativeGaugeJoin153 (restrictedPointed)
open AASC.SMOriginalGeneratedRestriction116 (originalRestriction)
open AASC.SMPreparedSource AASC.SMA4Origin AASC.SMCharacterOperation

variable {c : TargetContext} (b : AASC.SMOriginalOwnerFactory113.Body c)
  (N : NativeData (originalSource b)) (oldA4 : NativeLocalA4 (originalSource b) N)
  {Interior : Type} {D : Interior}
  (receiving : (coreData (originalSource b) N).ReceivingData
    (BoundaryDomain (originalSource b) N oldA4) Interior D)
  (owner : b.Representative b.value receiving.target)
  {U V : c.Domain} {x : Presentation (originalSource b) U} {y : Presentation (originalSource b) V}

def nativeOfPointed (g : A1SourceArrow (priorSite b N oldA4 receiving owner) U V x y) :
    Arrow (priorSource b N oldA4 receiving owner) (priorNative b N oldA4 receiving owner) x y where
  raw := ⟨g.interface,g.continuation,g.omega.receipt.rawMap⟩
  admitted := g.omega.receipt.admission

theorem nativeOfPointed_roundtrip (g : A1SourceArrow (priorSite b N oldA4 receiving owner) U V x y) :
    (nativeOfPointed b N oldA4 receiving owner g).sourceArrow (priorSource b N oldA4 receiving owner)
      (priorNative b N oldA4 receiving owner) (priorA4 b N oldA4 receiving owner) = g := by
  rcases g with ⟨i,k,supported,application,preserved⟩
  rcases application with ⟨comparison,licensed,receipt⟩
  rcases receipt with ⟨raw,admission,sameComparison⟩
  cases sameComparison
  rfl

def pointedOfAdmission (raw : RawArrow (originalSource b) N x y)
    (a : Admission (originalSource b) N raw) :
    A1SourceArrow (priorSite b N oldA4 receiving owner) U V x y :=
  (retainOriginalArrow (sourcePacket b N oldA4 receiving owner) N ⟨raw,a⟩).sourceArrow
    (priorSource b N oldA4 receiving owner) (priorNative b N oldA4 receiving owner)
    (priorA4 b N oldA4 receiving owner)

theorem pointedOfAdmission_injective (raw : RawArrow (originalSource b) N x y) :
    Function.Injective (pointedOfAdmission b N oldA4 receiving owner raw) := by
  intro first second same
  have native := congrArg (nativeOfPointed b N oldA4 receiving owner) same
  let p := sourcePacket b N oldA4 receiving owner
  apply admission_constructor_injective p N raw
  apply retained_original_arrows_injective p N
  exact native

variable {preparation : OriginalPreparation (originalYD b N oldA4 receiving)}
  {operations : AASC.SMCharacterOperation.OriginalOperations preparation.particles}
  {formation : AASC.SMOriginal687NativeOccurrence065.SourceOwner preparation operations}
  (use : AASC.SMOriginalSourceAssemblyNative066.GeneratedUse formation)
  (licence : AASC.SMOriginalMemberFramePath067.RestrictionLicence use)

/-- At the actual restricted output, test an independently supplied prior-site
    arrow on the same full original descriptor. Raw arrow equality is exactly
    equality of its three data-valued admission fields. Class comparison uses
    the owner's actual boundary setoid on the reconstructed original operand. -/
theorem licensed_boundary_test (q : OriginalArrowQuotient b N oldA4 receiving owner) :
    let p := sourcePacket b N oldA4 receiving owner
    let n := recoverNative (originalSource b) N oldA4 receiving
      (originalRestriction (originalSource b) N oldA4 receiving use licence)
    let lhs := restrictedPointed b N oldA4 receiving owner use licence
    ∀ (rhs : A1SourceArrow (priorSite b N oldA4 receiving owner)
        (use.test.region (use.test.start licence.output)) (use.test.region (use.test.finish licence.output))
        (use.assembly.presentation (use.test.start licence.output))
        (use.assembly.presentation (use.test.finish licence.output)))
      (key : rhs.continuation = originalContinuation p N n.raw),
      let recovered := recoverAtDescriptor p N n.raw (nativeOfPointed b N oldA4 receiving owner rhs) key
      (lhs = rhs ↔ n.admitted.omega = recovered.1.omega ∧
        n.admitted.source = recovered.1.source ∧ n.admitted.target = recovered.1.target) ∧
      (arrowClass b N oldA4 receiving owner q lhs = arrowClass b N oldA4 receiving owner q rhs ↔
        (q.boundaryEq _ _).r lhs (pointedOfAdmission b N oldA4 receiving owner n.raw recovered.1)) := by
  intro p n lhs rhs key recovered
  let includeArrow := pointedOfAdmission b N oldA4 receiving owner n.raw
  let cls := arrowClass b N oldA4 receiving owner q (x := use.assembly.presentation
    (use.test.start licence.output)) (y := use.assembly.presentation (use.test.finish licence.output))
  have returned : includeArrow recovered.1 = rhs :=
    (congrArg (fun g : Arrow (priorSource b N oldA4 receiving owner) (priorNative b N oldA4 receiving owner)
        (use.assembly.presentation (use.test.start licence.output))
        (use.assembly.presentation (use.test.finish licence.output)) =>
      g.sourceArrow (priorSource b N oldA4 receiving owner) (priorNative b N oldA4 receiving owner)
        (priorA4 b N oldA4 receiving owner)) recovered.2).trans
      (nativeOfPointed_roundtrip b N oldA4 receiving owner rhs)
  have data := admission_data_iff p N n.raw n.admitted recovered.1
  constructor
  · constructor
    · intro same
      exact data.mp (pointedOfAdmission_injective b N oldA4 receiving owner n.raw (same.trans returned.symm))
    · intro equal
      exact (congrArg includeArrow (data.mpr equal)).trans returned
  · constructor
    · intro same
      exact (arrow_class_kernel b N oldA4 receiving owner q lhs (includeArrow recovered.1)).mp
        (same.trans (congrArg cls returned.symm))
    · intro related
      exact ((arrow_class_kernel b N oldA4 receiving owner q lhs (includeArrow recovered.1)).mpr related).trans
        (congrArg cls returned)

end AtOwner
end AASC.SMOriginalBoundaryOccupation158

namespace AASC.SMOriginalBoundaryOccupation158

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.PhysicalConnection AASCKleinGordon.OperationalSR
open SSMOriginalReceivingRawResponseGrammar AASC.SMOriginalSpatial145

private def protocolSites (i : Fin 2) : SRSpace := if i = 0 then 0 else srFirstSpatialUnit

def protocolRequest : ExchangeRequest 1 := ⟨0, 1, 0, 2, 1⟩

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]
  (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})

/-- Instantiate the original populated raw source and retain its network in the
    neutral cargo and original pointed potential before applying any cut. -/
def instrumentSource : RawFormedFieldSource a s ⊤ 1 I :=
  let raw := populatedRawSource a s ⊤ 1 I (srCommonFlatOperand ⊤) protocolSites
    (fun _ => 0) 0 4 [protocolRequest] (chargedParameters z)
  let cargo : NeutralSource a s ⊤ 1 I := ⟨raw.native, raw.old, z, F, μ⟩
  originalFunctionSource a s ⊤ 1 I cargo 0 (by trivial) (occupiedConnectionAt 0)

local notation "S" => instrumentSource a s I z F μ

theorem instrument_source_admitted : baseGate a s ⊤ 1 (S).base ∧ (S).base.old = (S).neutralCargo.old ∧
    (S).potential = occupiedConnectionAt (S).point :=
  ⟨populated_raw_source_gate a s ⊤ 1 I (srCommonFlatOperand ⊤) protocolSites
    (fun _ => 0) 0 4 (by norm_num) [protocolRequest] (chargedParameters z), rfl, rfl⟩

private def firstSpatial (b : ℝ) : Opens CoordinatePoint :=
  ⟨{p | p 1 < b}, isOpen_lt (continuous_apply (1 : Fin 4)) continuous_const⟩

private theorem finite_segment_bound (edges : List (SREvent × SREvent)) :
    ∃ B : ℝ, 0 < B ∧ ∀ e ∈ edges,
      srEventCoordinates e.1 1 < B ∧ srEventCoordinates e.2 1 < B := by
  induction edges with
  | nil => exact ⟨1, by norm_num, by simp⟩
  | cons h t ih =>
    obtain ⟨b, hb, ht⟩ := ih
    let B := max b (max (srEventCoordinates h.1 1) (srEventCoordinates h.2 1) + 1)
    have hbB : b ≤ B := le_max_left _ _
    have hm : max (srEventCoordinates h.1 1) (srEventCoordinates h.2 1) + 1 ≤ B := le_max_right _ _
    refine ⟨B, lt_of_lt_of_le hb hbB, ?_⟩
    intro e member
    rcases List.mem_cons.mp member with eq | tail
    · subst e
      constructor
      · linarith [le_max_left (srEventCoordinates h.1 1) (srEventCoordinates h.2 1)]
      · linarith [le_max_right (srEventCoordinates h.1 1) (srEventCoordinates h.2 1)]
    · exact ⟨lt_of_lt_of_le (ht e tail).1 hbB, lt_of_lt_of_le (ht e tail).2 hbB⟩

private theorem covered_in_cut {B : ℝ} {u v : SREvent}
    (hu : srEventCoordinates u 1 < B) (hv : srEventCoordinates v 1 < B) :
    segmentCovered (Set.univ ∩ srEventCoordinates ⁻¹' (firstSpatial B : Set CoordinatePoint)) u v := by
  intro t ht
  refine ⟨Set.mem_univ _, ?_⟩
  change srEventCoordinates ((1-t) • u + t • v) 1 < B
  rw [map_add, map_smul, map_smul]
  change (1-t) * (srEventCoordinates u 1) + t * (srEventCoordinates v 1) < B
  let m := max (srEventCoordinates u 1) (srEventCoordinates v 1)
  have left := mul_le_mul_of_nonneg_left (le_max_left (srEventCoordinates u 1) (srEventCoordinates v 1))
    (sub_nonneg.mpr ht.2)
  have right := mul_le_mul_of_nonneg_left (le_max_right (srEventCoordinates u 1) (srEventCoordinates v 1)) ht.1
  calc
    _ ≤ (1-t)*m+t*m := add_le_add left right
    _ = m := by ring
    _ < B := max_lt hu hv

/-- The same proper spatial cut of this original two-site source retains every
    leg of its scheduled delayed relay, its operating window, and both ruler clocks. -/
theorem instruments_on_one_spatial_cut :
    ∃ (J : Opens CoordinatePoint) (q : CoordinatePoint),
      (S).point ∈ J ∧ q 0 = (S).point 0 ∧ srEventCoordinates.symm q ∈ (S).base.old.data.region ∧
      srEventCoordinates.symm q ∉ (cutSource J S).base.old.data.region ∧
      baseGate a s ⊤ 1 (cutSource J S).base ∧
      (cutSource J S).potential = (S).potential ∧
      requestDomain a s ⊤ 1 (cutSource J S).base.old.data 0 2 ∧
      rulerDomain a s ⊤ 1 (cutSource J S).base.old.data 0 1 2 := by
  classical
  let d := (S).base.old.data
  let R := requestRelay a s ⊤ 1 d protocolRequest
  let clock (X : SRSpace) : SREvent × SREvent := ((0,X),(4,X))
  let edges := clock (protocolSites 0) :: clock (protocolSites 1) :: clock (relayZ R) :: relaySegments R
  obtain ⟨B,hB,bound⟩ := finite_segment_bound edges
  let J := firstSpatial B
  let D := (cutSource J S).base.old.data
  let q : CoordinatePoint := fun i => if i=1 then B else 0
  have outside : srEventCoordinates.symm q ∉ D.region := by
    intro h
    have mem : srEventCoordinates (srEventCoordinates.symm q) ∈ J := h.2
    rw [srEventCoordinates.apply_symm_apply] at mem
    change q 1 < B at mem
    simp [q] at mem
  have covered : ∀ e ∈ edges, segmentCovered D.region e.1 e.2 := by
    intro e he
    exact covered_in_cut (bound e he).1 (bound e he).2
  have clocks : ∀ i : Fin 2, segmentCovered D.region (clock (protocolSites i)).1 (clock (protocolSites i)).2 := by
    intro i
    fin_cases i <;> apply covered <;> simp [edges]
  have len : ‖protocolSites 1 - protocolSites 0‖ = 1 := by simp [protocolSites,sr_first_spatial_unit_norm]
  have distinct : protocolSites 1 ≠ protocolSites 0 := by
    intro eq
    rw [eq, sub_self, norm_zero] at len
    norm_num at len
  have frame : ∀ u : SREvent, frameEvent 1 0 u = u := by intro u; simp [frameEvent,sr_event_frame_one]
  have inverse : frameInverse (1 : SRMatrixFrame) (0 : SREvent) = id := by
    funext u; simp [frameInverse,sr_event_frame_one]
  have compClock : segmentCovered D.region (frameEvent D.frame D.origin (D.lo,relayZ R))
      (frameEvent D.frame D.origin (D.hi,relayZ R)) := by
    change segmentCovered D.region (frameEvent 1 0 _) (frameEvent 1 0 _)
    rw [frame,frame]
    exact covered (clock (relayZ R)) (by simp [edges])
  have siteClocks : ∀ i, segmentCovered D.region (frameEvent D.frame D.origin (D.lo,D.sites.position i))
      (frameEvent D.frame D.origin (D.hi,D.sites.position i)) := by
    intro i
    change segmentCovered D.region (frameEvent 1 0 _) (frameEvent 1 0 _)
    rw [frame,frame]
    exact clocks i
  have relay : relayCovered (frameInverse D.frame D.origin '' D.region) R := by
    change relayCovered (frameInverse 1 0 '' D.region) R
    rw [inverse,Set.image_id]
    intro e he
    exact covered e (by simp [edges,he])
  have domain : requestDomain a s ⊤ 1 D 0 2 := by
    refine ⟨protocolRequest,rfl,rfl,rfl,rfl,Or.inr rfl,distinct,?_,?_,rfl,Or.inr compClock,?_,?_,relay,siteClocks⟩
    · norm_num [protocolRequest]
    · norm_num [protocolRequest]
    · exact le_refl (0:ℝ)
    · change 0 + 2 * ‖protocolSites 1-protocolSites 0‖ + 2 ≤ (4:ℝ)
      rw [len]
      norm_num
  have times (X : SRSpace) : measuringSiteTime ⟨1,0,2⟩ X = 2 :=
    ((measuring_frame_selected_events_actual_and_unique 1 srNativeFrameComparisons.one_mem 0 2 X).2 2
      (by rw [frame])).symm
  have ruler : rulerDomain a s ⊤ 1 D 0 1 2 := by
    refine ⟨srNativeFrameComparisons.one_mem,rfl,rfl,distinct,?_,?_,?_,?_,siteClocks 0,siteClocks 1⟩
    all_goals first
      | change 0 ≤ measuringSiteTime ⟨1,0,2⟩ _; rw [times]; norm_num
      | change measuringSiteTime ⟨1,0,2⟩ _ ≤ 4; rw [times]; norm_num
  exact ⟨J,q,hB,by change (if (0 : Fin 4) = 1 then B else 0) = 0; simp,Set.mem_univ _,outside,
    (instrument_source_admitted a s I z F μ).1,rfl,domain,ruler⟩

/-- Both original certification calls have native continuation warrants and both
    answer functions return data on that very same restricted physical source. -/
theorem joint_instrument_warrants_and_answers :
    ∃ (J : Opens CoordinatePoint) (q : CoordinatePoint), (S).point ∈ J ∧
      srEventCoordinates.symm q ∈ (S).base.old.data.region ∧
      srEventCoordinates.symm q ∉ (cutSource J S).base.old.data.region ∧
      let x := (cutSource J S).base.old
      (networkTask a s ⊤ 1).contOriginalWarrant x (.certifyRadar 0 2) x ∧
      (networkTask a s ⊤ 1).contOriginalWarrant x (.certifyRuler 0 1 2) x ∧
      (networkTask a s ⊤ 1).contOriginalWarrant x (.certifyMeasuring ⟨x.data.frame,x.data.origin,2⟩ 0 1) x ∧
      radarRead a s ⊤ 1 x.data 0 2 = some (actualRadarAnswer a s ⊤ 1 x.data 0 protocolRequest) ∧
      measuringRead a s ⊤ 1 x.data ⟨x.data.frame,x.data.origin,2⟩ 0 1 =
        some (actualMeasuringAnswer a s ⊤ 1 x.data ⟨x.data.frame,x.data.origin,2⟩ 0 1) ∧
      (actualRadarAnswer a s ⊤ 1 x.data 0 protocolRequest).length = 1 ∧
      (rulerRead a s ⊤ 1 x.data 0 1 2).isSome := by
  classical
  obtain ⟨J,q,hp,_,hq,cut,gate,_,radar,ruler⟩ := instruments_on_one_spatial_cut a s I z F μ
  let x := (cutSource J S).base.old
  have meaning : measuringDomain a s ⊤ 1 x.data ⟨x.data.frame,x.data.origin,2⟩ 0 1 := ruler
  refine ⟨J,q,hp,hq,cut,⟨?_,gate.2⟩,⟨?_,gate.2⟩,⟨?_,gate.2⟩,?_,?_,?_,?_⟩
  · simp only [networkOperation,networkDataOperation,if_pos radar,Option.map_some]
  · simp only [networkOperation,networkDataOperation,if_pos ruler,Option.map_some]
  · have selected : (if measuringDomain a s ⊤ 1 x.data ⟨x.data.frame,x.data.origin,2⟩ 0 1
          then some x.data else none) = some x.data := if_pos meaning
    exact congrArg (Option.map (fun d => {x with data := d})) selected
  · rw [radarRead,if_pos radar]
    rfl
  · exact if_pos meaning
  · calc
      _ = ‖x.data.sites.position protocolRequest.toSite - x.data.sites.position protocolRequest.fromSite‖ :=
        (occupied_network_radar_answer a s ⊤ 1 x.data gate.2 0 protocolRequest).2
      _ = 1 := by change ‖protocolSites 1 - protocolSites 0‖ = 1; simp [protocolSites,sr_first_spatial_unit_norm]
  · simp only [rulerRead,if_pos ruler,Option.isSome_some]

end AASC.SMOriginalBoundaryOccupation158

#check AASC.SMOriginalBoundaryOccupation158.evaluation_section
#print axioms AASC.SMOriginalBoundaryOccupation158.evaluation_section
#check AASC.SMOriginalBoundaryOccupation158.occurrence_section
#print axioms AASC.SMOriginalBoundaryOccupation158.occurrence_section
#check AASC.SMOriginalBoundaryOccupation158.original_code_injective
#print axioms AASC.SMOriginalBoundaryOccupation158.original_code_injective
#check AASC.SMOriginalBoundaryOccupation158.admission_constructor_injective
#print axioms AASC.SMOriginalBoundaryOccupation158.admission_constructor_injective
#check AASC.SMOriginalBoundaryOccupation158.recoverAtDescriptor
#print axioms AASC.SMOriginalBoundaryOccupation158.recoverAtDescriptor
#check AASC.SMOriginalBoundaryOccupation158.admissionFibreEquiv
#print axioms AASC.SMOriginalBoundaryOccupation158.admissionFibreEquiv
#check AASC.SMOriginalBoundaryOccupation158.admission_data_iff
#print axioms AASC.SMOriginalBoundaryOccupation158.admission_data_iff
#check AASC.SMOriginalBoundaryOccupation158.nativeOfPointed
#print axioms AASC.SMOriginalBoundaryOccupation158.nativeOfPointed
#check AASC.SMOriginalBoundaryOccupation158.nativeOfPointed_roundtrip
#print axioms AASC.SMOriginalBoundaryOccupation158.nativeOfPointed_roundtrip
#check AASC.SMOriginalBoundaryOccupation158.pointedOfAdmission
#print axioms AASC.SMOriginalBoundaryOccupation158.pointedOfAdmission
#check AASC.SMOriginalBoundaryOccupation158.pointedOfAdmission_injective
#print axioms AASC.SMOriginalBoundaryOccupation158.pointedOfAdmission_injective
#check AASC.SMOriginalBoundaryOccupation158.licensed_boundary_test
#print axioms AASC.SMOriginalBoundaryOccupation158.licensed_boundary_test
#check AASC.SMOriginalBoundaryOccupation158.protocolRequest
#print axioms AASC.SMOriginalBoundaryOccupation158.protocolRequest
#check AASC.SMOriginalBoundaryOccupation158.instrumentSource
#print axioms AASC.SMOriginalBoundaryOccupation158.instrumentSource
#check AASC.SMOriginalBoundaryOccupation158.instrument_source_admitted
#print axioms AASC.SMOriginalBoundaryOccupation158.instrument_source_admitted
#check AASC.SMOriginalBoundaryOccupation158.instruments_on_one_spatial_cut
#print axioms AASC.SMOriginalBoundaryOccupation158.instruments_on_one_spatial_cut
#check AASC.SMOriginalBoundaryOccupation158.joint_instrument_warrants_and_answers
#print axioms AASC.SMOriginalBoundaryOccupation158.joint_instrument_warrants_and_answers
