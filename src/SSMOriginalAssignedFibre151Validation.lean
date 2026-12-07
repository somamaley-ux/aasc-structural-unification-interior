import SSMOriginalSpatialLaw150Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalAssignedFibre151

open AASC.SMA5 AASC.SMOriginalContinuationSite

section Regional
open AASC.SMOriginalWholeDiagramProducer
open AASC.SMOriginalDirectQueryNativeSourceIndependent731b

/-- At the original restricted descriptor and its actual Ω, choosing the two
    native query occurrences is exactly the freedom left in full admission. -/
def regionalAdmissionFibre (X : Model) (P : Operations X)
    {U V : X.base.Region} {p : Point X.base U} {q : Point X.base V}
    (g : Arrow X p q) (use : P.RestrictionDomain g) :
    let o := P.restrict g use
    {a : Admission X (RawArrow.mk o.ctx o.rawMap) // a.omega = o.omega} ≃
      Occurrence X (⟨p.1,o.sourcePres⟩ : Point X.base o.sourceRegion) o.ctx.view.sourceQuery ×
      Occurrence X (⟨q.1,o.targetPres⟩ : Point X.base o.targetRegion) o.ctx.view.targetQuery := by
  let o := P.restrict g use
  let trans := original_invariants_are_transitive (X.invariants.values o.ctx.view.scope)
  refine { toFun := fun a => (a.val.source,a.val.target)
           invFun := fun hits => ⟨⟨o.omega,o.supported,hits.1,hits.2,?_⟩,rfl⟩
           left_inv := ?_
           right_inv := ?_ }
  · exact trans _ _ _ (Occurrence.agreement X hits.1 o.source)
      (trans _ _ _ (restrict X P g use).admitted.preserves (Occurrence.agreement X o.target hits.2))
  · rintro ⟨⟨omega,supported,s,t,preserves⟩,same⟩
    apply Subtype.ext
    change omega = o.omega at same
    subst omega
    rfl
  · rintro ⟨left,right⟩
    rfl

end Regional

section Interpreted
open AASC.SMOriginalQualifiedNativeSourceIndependent731b
open AASC.SMOriginalInvariantFunctionSource111 (Functions Packet)
open AASC.SMOriginalInterpretedSourceContext111

/-- Literal evaluation of all seven original functions determines their joint
    reading together with the Type-valued graph receipts. -/
theorem functionExtraction_unique {X : Type} {v : A1RoleValues} (f : Functions X v)
    (x : X) (s : (r : A1Reading v) × f.getters.Occurrence x r) :
    s = ⟨f.reading x,f.occurrence x⟩ := by
  rcases s with ⟨⟨fld,pt,quot,tr,bd,cl,st⟩,
    ⟨⟨hf⟩,⟨hp⟩,⟨hq⟩,⟨ht⟩,⟨hb⟩,⟨hc⟩,⟨hs⟩⟩⟩
  change f.field x = fld at hf
  change f.particle x = pt at hp
  change f.quotient x = quot at hq
  change f.transport x = tr at ht
  change f.boundary x = bd at hb
  change f.classification x = cl at hc
  change f.standing x = st at hs
  subst fld
  subst pt
  subst quot
  subst tr
  subst bd
  subst cl
  subst st
  rfl

variable {c : TargetContext} (p : Packet c) (N : NativeData (baseSource p))

/-- For this pointed source operation the freedom in Ω is precisely a token
    in the original header's fixation class, including its original relation. -/
def noChangeFixFibre {U : c.Domain} (a : p.header.Representative p.header.value U) :
    NoChangeWitness p N a ≃
      {t : p.header.FixBoundary U // (p.header.fixationEq U).r t
        (p.header.fixationOf U (⟨p.header.value,a⟩ : p.header.Point U))} where
  toFun w := ⟨w.fixationToken,w.sameOriginalFix⟩
  invFun t := ⟨(p.functions U).reading ⟨p.header.value,a⟩,
    (p.functions U).occurrence ⟨p.header.value,a⟩,t.val,t.property⟩
  left_inv := by
    rintro ⟨r,e,t,h⟩
    let x : p.header.Point U := ⟨p.header.value,a⟩
    let pack := fun s : (r' : A1Reading ((source p N).nativeValues ((source p N).localType U))) ×
        (p.functions U).getters.Occurrence x r' =>
      (⟨s.1,s.2,t,h⟩ : NoChangeWitness p N a)
    exact (congrArg pack (functionExtraction_unique (p.functions U) x ⟨r,e⟩)).symm
  right_inv t := by cases t; rfl

/-- Both endpoint queries of the original no-change descriptor have identity
    syntax. Inverting its evaluation retains the canonical original extraction. -/
theorem identityQuery_unique {U : c.Domain} (x : Presentation (source p N) U)
    (actual : QueryOccurrence (source p N) x (.identity ((source p N).localType U))) :
    actual = ⟨(p.functions U).reading x,(p.functions U).occurrence x,
      (p.functions U).reading x,Evaluation.identity (M := source p N) (i := (source p N).localType U) ((p.functions U).reading x)⟩ := by
  rcases actual with ⟨initial,extraction,result,evaluation⟩
  have normal {i : (source p N).Label} (r : A1Reading ((source p N).nativeValues i))
      (s : (z : A1Reading ((source p N).nativeValues i)) × Evaluation (source p N) (.identity i) r z) :
      s = ⟨r,Evaluation.identity (M := source p N) (i := i) r⟩ := by
    rcases s with ⟨z,e⟩
    cases e
    rfl
  let fromEval := fun s : (z : A1Reading ((source p N).nativeValues ((source p N).localType U))) ×
      Evaluation (source p N) (.identity ((source p N).localType U)) initial z =>
    (⟨initial,extraction,s.1,s.2⟩ :
      QueryOccurrence (source p N) x (.identity ((source p N).localType U)))
  let fromExtract := fun s : (r : A1Reading ((source p N).nativeValues ((source p N).localType U))) ×
      (p.functions U).getters.Occurrence x r =>
    (⟨s.1,s.2,s.1,Evaluation.identity (M := source p N) (i := (source p N).localType U) s.1⟩ :
      QueryOccurrence (source p N) x (.identity ((source p N).localType U)))
  exact (congrArg fromEval (normal initial ⟨result,evaluation⟩)).trans
    (congrArg fromExtract (functionExtraction_unique (p.functions U) x ⟨initial,extraction⟩))

/-- The raw descriptor uses the source constructor before an admission or
    quotient class is supplied. -/
abbrev noChangeRaw {U : c.Domain} (a : p.header.Representative p.header.value U) :
    RawArrow (source p N) (identityNativeData p N)
      (⟨p.header.value,a⟩ : Presentation (source p N) U)
      (⟨p.header.value,a⟩ : Presentation (source p N) U) :=
  ⟨selfInterface p N a,noChangeContinuation p N a,.noChange a⟩

theorem noChange_admission_exact {U : c.Domain} (a : p.header.Representative p.header.value U)
    (actual : Admission (source p N) (identityNativeData p N) (noChangeRaw p N a)) :
    actual = (identityArrow p N a).admitted ↔
      actual.omega.fixationToken = p.header.fixationOf U (⟨p.header.value,a⟩ : p.header.Point U) := by
  constructor
  · intro eq
    exact congrArg (fun h : Admission (source p N) (identityNativeData p N) (noChangeRaw p N a) =>
      h.omega.fixationToken) eq
  · rcases actual with ⟨omega,supported,left,right,preserves⟩
    intro token
    have ho : omega = noChangeWitness p N a :=
      (noChangeFixFibre p N a).injective (Subtype.ext token)
    have hl := identityQuery_unique p N (⟨p.header.value,a⟩ : Presentation (source p N) U) left
    have hr := identityQuery_unique p N (⟨p.header.value,a⟩ : Presentation (source p N) U) right
    subst omega
    subst left
    subst right
    rfl

end Interpreted

section OriginalUnit
open AASC.SMOriginalQualifiedNativeSourceIndependent731b
open AASC.SMOriginalUnitReceiving113

/-- A separately supplied admission of the native no-change descriptor at
    the actual receiving token has the full identity arrow and its assigned
    original boundary-fixed class. -/
theorem original_unit_assignment {c : TargetContext} (b : AASC.SMOriginalOwnerFactory113.Body c)
    (N : NativeData (AASC.SMOriginalOwnerFactory113.source b))
    (oldA4 : NativeLocalA4 (AASC.SMOriginalOwnerFactory113.source b) N)
    {Interior : Type} {D : Interior}
    (receiving : (coreData (AASC.SMOriginalOwnerFactory113.source b) N).ReceivingData
      (BoundaryDomain (AASC.SMOriginalOwnerFactory113.source b) N oldA4) Interior D)
    (owner : b.Representative b.value receiving.target)
    (q : OriginalArrowQuotient b N oldA4 receiving owner)
    {U : c.Domain} (a : b.Representative b.value U)
    (actual : Admission (priorSource b N oldA4 receiving owner) (priorNative b N oldA4 receiving owner)
      (noChangeRaw (sourcePacket b N oldA4 receiving owner) N a))
    (token : actual.omega.fixationToken = receiving.fixationOf U ⟨b.value,a⟩) :
    let g : Arrow (priorSource b N oldA4 receiving owner) (priorNative b N oldA4 receiving owner)
        (⟨b.value,a⟩ : Presentation (priorSource b N oldA4 receiving owner) U)
        (⟨b.value,a⟩ : Presentation (priorSource b N oldA4 receiving owner) U) :=
      ⟨noChangeRaw (sourcePacket b N oldA4 receiving owner) N a,actual⟩
    g = (unitData b N oldA4 receiving owner a).native ∧
      arrowClass b N oldA4 receiving owner q
        (g.sourceArrow (priorSource b N oldA4 receiving owner) (priorNative b N oldA4 receiving owner)
          (priorA4 b N oldA4 receiving owner)) =
      (unitClass b N oldA4 receiving owner q (unitData b N oldA4 receiving owner a)).value := by
  have same := (noChange_admission_exact (sourcePacket b N oldA4 receiving owner) N a actual).mpr token
  subst actual
  exact ⟨rfl,rfl⟩

end OriginalUnit
end AASC.SMOriginalAssignedFibre151

#check AASC.SMOriginalAssignedFibre151.regionalAdmissionFibre
#print axioms AASC.SMOriginalAssignedFibre151.regionalAdmissionFibre
#check AASC.SMOriginalAssignedFibre151.functionExtraction_unique
#print axioms AASC.SMOriginalAssignedFibre151.functionExtraction_unique
#check AASC.SMOriginalAssignedFibre151.noChangeFixFibre
#print axioms AASC.SMOriginalAssignedFibre151.noChangeFixFibre
#check AASC.SMOriginalAssignedFibre151.identityQuery_unique
#print axioms AASC.SMOriginalAssignedFibre151.identityQuery_unique
#check AASC.SMOriginalAssignedFibre151.noChangeRaw
#print axioms AASC.SMOriginalAssignedFibre151.noChangeRaw
#check AASC.SMOriginalAssignedFibre151.noChange_admission_exact
#print axioms AASC.SMOriginalAssignedFibre151.noChange_admission_exact
#check AASC.SMOriginalAssignedFibre151.original_unit_assignment
#print axioms AASC.SMOriginalAssignedFibre151.original_unit_assignment
