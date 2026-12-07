import SSMOriginalOwnerAttachment148Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalQueryGovernance149

open AASC.SMA5
open AASC.SMOriginalPartialNativeQueriesIndependent731b
open AASC.SMOriginalDirectQueryNativeSourceIndependent731b

/-- Pull one common displayed class back through both original getter graphs.
    Each graph supplies its own representative and receipt. -/
theorem common_class_iff {A B Y : Type} {r : Setoid Y}
    (g : NativeGetter A Y r) (h : NativeGetter B Y r) (p : A) (q : B) :
    (classObservation g p ∩ classObservation h q).Nonempty ↔
      ∃ u v, Nonempty (g.graph p u) ∧ Nonempty (h.graph q v) ∧ r.r u v := by
  constructor
  · rintro ⟨c,⟨u,hitU,hu⟩,v,hitV,hv⟩
    exact ⟨u,v,hitU,hitV,Quotient.exact (hu.trans hv.symm)⟩
  · rintro ⟨u,v,hitU,hitV,same⟩
    exact ⟨Quotient.mk r u,⟨u,hitU,rfl⟩,v,hitV,(Quotient.sound same).symm⟩

def commonReadings {A B : Type} {v : A1RoleValues}
    (g : NativeGetters A v) (h : NativeGetters B v) (p : A) (q : B) : Prop :=
  (classObservation g.field p ∩ classObservation h.field q).Nonempty ∧
  (classObservation g.particle p ∩ classObservation h.particle q).Nonempty ∧
  (classObservation g.quotient p ∩ classObservation h.quotient q).Nonempty ∧
  (classObservation g.transport p ∩ classObservation h.transport q).Nonempty ∧
  (classObservation g.boundary p ∩ classObservation h.boundary q).Nonempty ∧
  (strictObservation g.classification p ∩ strictObservation h.classification q).Nonempty ∧
  (strictObservation g.standing p ∩ strictObservation h.standing q).Nonempty

/-- The original getter images, support and Ω characterize inhabited
    admission at this exact raw map. The criterion takes values in Prop. -/
theorem raw_admission_iff (X : Model) {U V : X.base.Region}
    {p : Point X.base U} {q : Point X.base V} (g : RawArrow X p q) :
    Nonempty (Admission X g) ↔
      Nonempty (X.maps.Omega g.ctx g.rawMap) ∧
      X.base.support g.ctx.view.scope g.ctx.view.interface g.ctx.continuation ∧
      commonReadings (X.readouts.getters U g.ctx.view.scope g.ctx.view.sourceQuery)
        (X.readouts.getters V g.ctx.view.scope g.ctx.view.targetQuery) p q := by
  let l := X.readouts.getters U g.ctx.view.scope g.ctx.view.sourceQuery
  let r := X.readouts.getters V g.ctx.view.scope g.ctx.view.targetQuery
  constructor
  · rintro ⟨a⟩
    obtain ⟨hf,hp,hq,ht,hb,hc,hs⟩ := a.preserves
    let x := a.source
    let y := a.target
    refine ⟨⟨a.omega⟩,a.supported,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (common_class_iff l.field r.field p q).2
        ⟨_,_,⟨x.receipt.field⟩,⟨y.receipt.field⟩,hf⟩
    · exact (common_class_iff l.particle r.particle p q).2
        ⟨_,_,⟨x.receipt.particle⟩,⟨y.receipt.particle⟩,hp⟩
    · exact (common_class_iff l.quotient r.quotient p q).2
        ⟨_,_,⟨x.receipt.quotient⟩,⟨y.receipt.quotient⟩,hq⟩
    · exact (common_class_iff l.transport r.transport p q).2
        ⟨_,_,⟨x.receipt.transport⟩,⟨y.receipt.transport⟩,ht⟩
    · exact (common_class_iff l.boundary r.boundary p q).2
        ⟨_,_,⟨x.receipt.boundary⟩,⟨y.receipt.boundary⟩,hb⟩
    · refine ⟨a.source.result.classification,⟨x.receipt.classification⟩,?_⟩
      rw [hc]
      exact ⟨y.receipt.classification⟩
    · refine ⟨a.source.result.standing,⟨x.receipt.standing⟩,?_⟩
      rw [hs]
      exact ⟨y.receipt.standing⟩
  · rintro ⟨⟨omega⟩,support,hf,hp,hq,ht,hb,hc,hs⟩
    obtain ⟨lf,rf,⟨f⟩,⟨f'⟩,ef⟩ := (common_class_iff l.field r.field p q).1 hf
    obtain ⟨lp,rp,⟨u⟩,⟨u'⟩,ep⟩ := (common_class_iff l.particle r.particle p q).1 hp
    obtain ⟨lq,rq,⟨v⟩,⟨v'⟩,eqv⟩ := (common_class_iff l.quotient r.quotient p q).1 hq
    obtain ⟨lt,rt,⟨t⟩,⟨t'⟩,et⟩ := (common_class_iff l.transport r.transport p q).1 ht
    obtain ⟨lb,rb,⟨b⟩,⟨b'⟩,eb⟩ := (common_class_iff l.boundary r.boundary p q).1 hb
    obtain ⟨c,⟨s⟩,⟨s'⟩⟩ := hc
    obtain ⟨standing,⟨d⟩,⟨d'⟩⟩ := hs
    let left : Occurrence X p g.ctx.view.sourceQuery :=
      ⟨⟨lf,lp,lq,lt,lb,c,standing⟩,⟨f,u,v,t,b,s,d⟩⟩
    let right : Occurrence X q g.ctx.view.targetQuery :=
      ⟨⟨rf,rp,rq,rt,rb,c,standing⟩,⟨f',u',v',t',b',s',d'⟩⟩
    exact ⟨⟨omega,support,left,right,ef,ep,eqv,et,eb,rfl,rfl⟩⟩

section FiniteEdge

open AASC.SMOriginalDirectQueryInputBinding
open AASC.SMOriginalOwnedSourceInputsIndependent731b
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.ActualLawReception

variable {Interior : Type} {D : Interior} {I : Type} [Fintype I] [DecidableEq I]
  {z : EdgePhases I} {params : OriginalFamilyParameters}
  (s : Stage Interior D I z params) (t : OriginalFiniteTest (Stage.core s).yd)
  (e : Fin t.edgeCount)

/-- The endpoint queries come from the original edge comparison before its
    native admission is tested. This constructor uses neither an assembly nor
    a restriction receipt. -/
def edgeRaw : RawArrow s.source (t.comparison e).1 (t.comparison e).2.1 :=
  ⟨(t.comparison e).2.2.1,(t.comparison e).2.2.2⟩

theorem edge_comparison_readback :
    decode s.source (RawArrow.image s.source (edgeRaw s t e)) = t.comparison e := rfl

theorem edge_admission_iff :
    let g := edgeRaw s t e
    Nonempty (Admission s.source g) ↔
      Nonempty (s.source.maps.Omega g.ctx g.rawMap) ∧
      s.source.base.support g.ctx.view.scope g.ctx.view.interface g.ctx.continuation ∧
      commonReadings
        (s.source.readouts.getters _ g.ctx.view.scope g.ctx.view.sourceQuery)
        (s.source.readouts.getters _ g.ctx.view.scope g.ctx.view.targetQuery)
        (t.comparison e).1 (t.comparison e).2.1 :=
  raw_admission_iff s.source (edgeRaw s t e)

/-- A supplied receipt retains its own Ω, continuation and both readings.
    Its interface is the comparison's internal view. The test's external
    supported interface and continuation have separate original indices. -/
theorem edge_arrow_readback (a : Admission s.source (edgeRaw s t e)) :
    let g : Arrow s.source (t.comparison e).1 (t.comparison e).2.1 := ⟨edgeRaw s t e,a⟩
    let out := Arrow.sourceArrow s.source s.nativeA4 g
    out.interface = (t.comparison e).2.2.1.view ∧
    out.continuation = (t.comparison e).2.2.1.continuation ∧
    out.omega.receipt.rawMap = (t.comparison e).2.2.2 ∧
    out.omega.receipt.admitted.omega = a.omega ∧
    out.omega.receipt.admitted.source = a.source ∧ out.omega.receipt.admitted.target = a.target :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end FiniteEdge

/-- Applying the original regional restriction retains each endpoint's own
    whole value and new representative. The seven intersections are forced
    at its own two output queries by the original restriction action. -/
theorem regional_output_overlap (X : Model) (P : Operations X)
    {U V : X.base.Region} {p : Point X.base U} {q : Point X.base V}
    (g : Arrow X p q) (use : P.RestrictionDomain g) :
    let data := P.restrict g use
    commonReadings
      (X.readouts.getters data.sourceRegion data.ctx.view.scope data.ctx.view.sourceQuery)
      (X.readouts.getters data.targetRegion data.ctx.view.scope data.ctx.view.targetQuery)
      (⟨p.1,data.sourcePres⟩ : Point X.base data.sourceRegion)
      (⟨q.1,data.targetPres⟩ : Point X.base data.targetRegion) := by
  let out := restrict X P g use
  exact ((raw_admission_iff X out.raw).mp ⟨out.admitted⟩).2.2

section BoundaryTest

open AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment AASC.SMA4Origin
open AASC.SMA4Retention AASC.SMWholeSourceReader
open AASC.SMOriginalNativeSourceBinding AASC.SMOriginalProbeFactory AASC.SMOriginalContextAttachment
open AASC.SMOriginalNeutralRequest AASC.SMOriginalNeutralQueryInventory

variable {I : Type} {D : I} {y : OriginalYD I D} {k : OriginalParticleInputs y}
  {o : OriginalOwner (k := k)} {c : OriginalComposition o} {L : PSM1Operand y}

/-- Full-address incidence at the literal invocation before its result.
    Preserve the native particle and classified context, as well as the region. -/
theorem native_domain_address (pos : RequestedOccurrence o) (x : SourceFrame o.native)
    (a : requestedDomain pos x) :
    requestedAddress pos = (⟨x.region,x.particle,x.context⟩ : Address k) := by
  let address := fun (frame : SourceFrame o.native) =>
    (⟨frame.region,frame.particle,frame.context⟩ : Address k)
  cases pos with
  | observation atom => exact congrArg address a.incidence
  | operation op => exact congrArg address a.incidence

/-- At a declared boundary-class question, mismatch of the entire requested
    address with the test's own input excludes this original test's RawUse and
    its 710 domain support. Classification concerns the original terminal
    observer. Raw availability is not inferred from a matching native address. -/
theorem boundary_test_governance {d : OriginalPreparation y}
    {ops : AASC.SMCharacterOperation.OriginalOperations d.particles}
    (w : AASC.SMOriginalSourceInvocation073.Owner d ops)
    (dq : DomainQuestion (decls := w.declarations) w.domainTests)
    (boundary : dq.question.interface = .boundary) :
    let p := requestedAt dq.question.point.image dq.position
    let x := w.domainTests.input dq.test
    InterfaceReceipt (parameterRequest w.declarations dq.question.point.parameter) .boundary ∧
    (domainSupport w.inventory dq ↔ Nonempty (w.domainTests.RawUse dq.test)) ∧
    (requestedAddress p ≠ (⟨x.region,x.particle,x.context⟩ : Address d.particles) →
      ¬ Nonempty (w.domainTests.RawUse dq.test) ∧ ¬ domainSupport w.inventory dq) := by
  have exactDomain := original_domain_inventory_exact w.declarations w.candidate w.graphs w.domainTests dq
  refine ⟨boundary ▸ dq.question.classReceipt,exactDomain,?_⟩
  intro mismatch
  have rejected : ¬ Nonempty (w.domainTests.RawUse dq.test) := by
    rintro ⟨use⟩
    exact mismatch (native_domain_address _ _ (w.domainTests.nativeDomain use))
  exact ⟨rejected,fun returned => rejected (exactDomain.mp returned)⟩

end BoundaryTest

section Physical

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136
open AASC.SMOriginalSpatial145

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]
  (z : GenerationPacket.EdgePhases I) (F : GenerationPacket.OriginalFamilyBasis I)
  (μ : {r : ℝ // 0 < r}) (j : Fin (n+1)) (t : Set.Icc (0 : ℝ) 1)
  (hp : markedPoint a s Ω n I z F μ j t ∈ Ω)

local notation "X" => atMarkedSite a s Ω n I z F μ j t hp
local notation "Y" => extendedEndpoint a s Ω n I X

/-- At the marked cut the original physical comparison has the same exact
    threshold test, and the existing labelled half-entry reaches its full cut
    successor. This execution is on the physical receiver. -/
theorem marked_physical_readback (J : Opens CoordinatePoint)
    (form : PhysicalFieldResponse →ₗ[ℂ] ℂ) (threshold : ℝ) :
    ((rawFieldExecute a s Ω n I (.compare form threshold) (cutSource J X)).isSome = true ↔
      threshold ≤ (form (physicalResponse (formedConnectionJet (X).point (X).potential))).re) ∧
    rawFieldExecute a s Ω n I (.compare fieldEntryProbe (1/2)) (cutSource J X) =
      some (cutSource J Y) ∧
    (cutSource J Y).point = (X).point ∧ (cutSource J Y).potential = (X).potential := by
  refine ⟨actual_raw_field_probe_domain a s Ω n I form threshold (cutSource J X),?_,rfl,rfl⟩
  simp only [cut_compare, marked_comparison_step a s Ω n I z F μ j t hp, Option.map_some]

end Physical
end AASC.SMOriginalQueryGovernance149

#check AASC.SMOriginalQueryGovernance149.common_class_iff
#print axioms AASC.SMOriginalQueryGovernance149.common_class_iff
#check AASC.SMOriginalQueryGovernance149.commonReadings
#print axioms AASC.SMOriginalQueryGovernance149.commonReadings
#check AASC.SMOriginalQueryGovernance149.raw_admission_iff
#print axioms AASC.SMOriginalQueryGovernance149.raw_admission_iff
#check AASC.SMOriginalQueryGovernance149.edgeRaw
#print axioms AASC.SMOriginalQueryGovernance149.edgeRaw
#check AASC.SMOriginalQueryGovernance149.edge_comparison_readback
#print axioms AASC.SMOriginalQueryGovernance149.edge_comparison_readback
#check AASC.SMOriginalQueryGovernance149.edge_admission_iff
#print axioms AASC.SMOriginalQueryGovernance149.edge_admission_iff
#check AASC.SMOriginalQueryGovernance149.edge_arrow_readback
#print axioms AASC.SMOriginalQueryGovernance149.edge_arrow_readback
#check AASC.SMOriginalQueryGovernance149.regional_output_overlap
#print axioms AASC.SMOriginalQueryGovernance149.regional_output_overlap
#check AASC.SMOriginalQueryGovernance149.native_domain_address
#print axioms AASC.SMOriginalQueryGovernance149.native_domain_address
#check AASC.SMOriginalQueryGovernance149.boundary_test_governance
#print axioms AASC.SMOriginalQueryGovernance149.boundary_test_governance
#check AASC.SMOriginalQueryGovernance149.marked_physical_readback
#print axioms AASC.SMOriginalQueryGovernance149.marked_physical_readback
