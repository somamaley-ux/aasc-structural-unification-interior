import SSMOriginalQueryGovernance149Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalSpatialLaw150

open AASC.SMA5
open AASC.SMOriginalPartialNativeQueriesIndependent731b
open AASC.SMOriginalDirectQueryNativeSourceIndependent731b

/-- Restricting each displayed endpoint reading along the original partial graphs
    agrees with evaluating all seven getters directly at its new presentation.
    The endpoint whole values and both the input and output query indices are
    those of this one native restriction. -/
theorem restricted_readout_square (X : Model) (P : Operations X)
    {U V : X.base.Region} {p : Point X.base U} {q : Point X.base V}
    (g : Arrow X p q) (use : P.RestrictionDomain g) :
    let o := P.restrict g use
    (displayMap o.components).read ((coreData X).sourceReading g.raw.ctx.view p) =
        (coreData X).sourceReading o.ctx.view (⟨p.1, o.sourcePres⟩ : Point X.base o.sourceRegion) ∧
    (displayMap o.components).read ((coreData X).targetReading g.raw.ctx.view q) =
        (coreData X).targetReading o.ctx.view (⟨q.1, o.targetPres⟩ : Point X.base o.targetRegion) := by
  let o := P.restrict g use
  constructor
  · exact (congrArg (displayMap o.components).read (Occurrence.singleton X g.admitted.source)).trans
      ((map_actual_singleton o.components o.sourceOccurrence).trans (Occurrence.singleton X o.source).symm)
  · exact (congrArg (displayMap o.components).read (Occurrence.singleton X g.admitted.target)).trans
      ((map_actual_singleton o.components o.targetOccurrence).trans (Occurrence.singleton X o.target).symm)

/-- Literal equality of the restricted site's full extracted boundary pair.
    Its first component is the native set of attained boundary classes. Its
    second gives the original ledger signature at any endpoint-domain equality,
    and makes no identification between distinct domains. -/
theorem restricted_extracted_boundary (X : Model) (P : Operations X) (localA4 : NativeLocalA4 X)
    {U V : X.base.Region} {p : Point X.base U} {q : Point X.base V}
    (g : Arrow X p q) (use : P.RestrictionDomain g) :
    let o := P.restrict g use
    ((coreData X).sourceAt o.ctx.view (⟨p.1, o.sourcePres⟩ : Point X.base o.sourceRegion)).boundary =
      ((coreData X).targetAt o.ctx.view (⟨q.1, o.targetPres⟩ : Point X.base o.targetRegion)).boundary := by
  let out := restrict X P g use
  have fixed := (Arrow.sourceArrow X localA4 out).preserves.2.2.2.2.1
  exact Prod.ext fixed.1 fixed.2

/-- An independently admitted map at the restricted context has the same
    canonical comparison of endpoint readings as the result of restriction.
    This comparison is computed from those presentations and a preservation
    proof. Each full source arrow continues to carry its own raw map and Ω. -/
theorem restricted_comparison_view (X : Model) (P : Operations X) (localA4 : NativeLocalA4 X)
    {U V : X.base.Region} {p : Point X.base U} {q : Point X.base V}
    (g : Arrow X p q) (use : P.RestrictionDomain g) :
    let o := P.restrict g use
    ∀ (raw : X.maps.Comparison o.ctx) (direct : Admission X (RawArrow.mk o.ctx raw)),
      Admission.comparison X localA4 (restrict X P g use).admitted =
        Admission.comparison X localA4 direct := by
  intro o raw direct
  rfl

end AASC.SMOriginalSpatialLaw150

namespace AASC.SMOriginalSpatialLaw150

open AASC.SMA5
open AASC.SMOriginalDirectQueryNativeSourceIndependent731b

variable (X : Model) (a4 : NativeLocalA4 X)
  {U V : X.base.Region} {p : Point X.base U} {q : Point X.base V}

/-- Recover the two original query selectors, raw map and full admission at
    the comparison's own endpoints from the original A1 boundary application. -/
def nativeOfFull
    (g : A1SourceArrow ((coreData X).site (BoundaryDomain X a4)) U V p q) : Arrow X p q where
  raw := ⟨⟨g.interface,g.continuation⟩,g.omega.receipt.rawMap⟩
  admitted := g.omega.receipt.admitted

/-- Only the proof of the recovered comparison's defining equation and the
    Prop fields are erased. The map, Omega and native occurrences survive. -/
def fullArrowEquiv :
    Arrow X p q ≃ A1SourceArrow ((coreData X).site (BoundaryDomain X a4)) U V p q where
  toFun := Arrow.sourceArrow X a4
  invFun := nativeOfFull X a4
  left_inv := by
    rintro ⟨⟨ctx,raw⟩,a⟩
    cases ctx
    rfl
  right_inv := by
    rintro ⟨i,k,supported,application,preserved⟩
    rcases application with ⟨comparison,licensed,receipt⟩
    rcases receipt with ⟨raw,admission,sameComparison⟩
    cases sameComparison
    rfl

variable (P : Operations X)
  (g : A1SourceArrow ((coreData X).site (BoundaryDomain X a4)) U V p q)
  (use : P.RestrictionDomain (nativeOfFull X a4 g))

/-- The regional call supplies its own target regions, representatives,
    internal queries, original raw map and Omega. -/
def restrictFull :
    let out := P.restrict (nativeOfFull X a4 g) use
    A1SourceArrow ((coreData X).site (BoundaryDomain X a4)) out.sourceRegion out.targetRegion
      (⟨p.1,out.sourcePres⟩ : Point X.base out.sourceRegion)
      (⟨q.1,out.targetPres⟩ : Point X.base out.targetRegion) :=
  (fullArrowEquiv X a4) (restrict X P (nativeOfFull X a4 g) use)

theorem restricted_native_readback :
    let input := nativeOfFull X a4 g
    let out := P.restrict input use
    let z := restrictFull X a4 P g use
    nativeOfFull X a4 z = restrict X P input use ∧
    decode X (RawArrow.image X (nativeOfFull X a4 z).raw) =
      ⟨(⟨p.1,out.sourcePres⟩ : Point X.base out.sourceRegion),
        (⟨q.1,out.targetPres⟩ : Point X.base out.targetRegion),out.ctx,out.rawMap⟩ ∧
    z.omega.receipt.admitted.omega = out.omega ∧
    z.omega.receipt.admitted.source = out.source ∧
    z.omega.receipt.admitted.target = out.target :=
  ⟨(fullArrowEquiv X a4).left_inv _,rfl,rfl,rfl,rfl⟩

end AASC.SMOriginalSpatialLaw150

#check AASC.SMOriginalSpatialLaw150.restricted_readout_square
#print axioms AASC.SMOriginalSpatialLaw150.restricted_readout_square
#check AASC.SMOriginalSpatialLaw150.restricted_extracted_boundary
#print axioms AASC.SMOriginalSpatialLaw150.restricted_extracted_boundary
#check AASC.SMOriginalSpatialLaw150.restricted_comparison_view
#print axioms AASC.SMOriginalSpatialLaw150.restricted_comparison_view
#check AASC.SMOriginalSpatialLaw150.nativeOfFull
#print axioms AASC.SMOriginalSpatialLaw150.nativeOfFull
#check AASC.SMOriginalSpatialLaw150.fullArrowEquiv
#print axioms AASC.SMOriginalSpatialLaw150.fullArrowEquiv
#check AASC.SMOriginalSpatialLaw150.restrictFull
#print axioms AASC.SMOriginalSpatialLaw150.restrictFull
#check AASC.SMOriginalSpatialLaw150.restricted_native_readback
#print axioms AASC.SMOriginalSpatialLaw150.restricted_native_readback
