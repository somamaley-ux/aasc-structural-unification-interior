import SSMOriginalAdmittedReader
import SSMOriginalContinuationSite

/-! Original A4 Prop10.1 transition-representative slice. Requests and call
views are computed from actual original domain receipts. Probe exposure and
same-probe authority are ORIGINAL partial source graphs, not inferred from
call equality. Their covariance is an explicit original per-invocation law.
The canonical J and its admission receiver are constructed below; no arbitrary
old J is populated, no outcome chosen, and no whole K1/full-AD comparison is
claimed. Other AD queries and the whole StatusGraph remain in p unchanged. -/
namespace AASC.SMOriginalProbeRequest
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMWholeSourceReader
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R)

/-- Actual original request BEFORE any result or status is evaluated. -/
structure NativeRequest where
  input : SourceFrame R
  role : LedgerRole
  query : p.AD role
  domain : p.Domain input role query

def nativeFrame (f : Formation y) (a : NativeRequest p) : ProbeFrame (programme p f) where
  input := a.input
  role := a.role
  probe := a.query
  target := p.target a.input a.role a.query a.domain
  targetParticle := p.targetParticle a.input a.role a.query a.domain
  call := p.call a.input a.role a.query a.domain

/-- Syntactic native incidence is computed, and carries no new authority. -/
inductive CallView (a : NativeRequest p) :
    (V : y.roles.Domain) → (pj : k.ParticleClass V) →
    Call R.OriginalTest a.input.region a.input.particle a.input.context V pj → Type where
  | transition {V : y.roles.Domain} {pj : k.ParticleClass V}
      (left : y.a1.Presentation a.input.region) (right : y.a1.Presentation V)
      (arrow : A1SourceArrow y.a1 _ _ left right) : CallView a V pj (.transition left right arrow)
  | transport (call : TransportCall y a.input.region)
      (particle : k.ParticleClass call.target) : CallView a call.target particle (.transport call particle)
  | loop (residue : A3StandingResidue y a.input.region) :
      CallView a a.input.region a.input.particle (.loop residue)
  | sourceTest {V : y.roles.Domain} {pj : k.ParticleClass V}
      (test : R.OriginalTest a.input.region a.input.particle a.input.context V pj) :
      CallView a V pj (.sourceTest test)

def viewCall (a : NativeRequest p) {V : y.roles.Domain} {pj : k.ParticleClass V}
    (call : Call R.OriginalTest a.input.region a.input.particle a.input.context V pj) :
    CallView p a V pj call :=
  match call with
  | .transition left right arrow => .transition left right arrow
  | .transport call particle => .transport call particle
  | .loop residue => .loop residue
  | .sourceTest test => .sourceTest test

def callView (a : NativeRequest p) := viewCall p a (p.call a.input a.role a.query a.domain)

/-- Actual original arrow packet. Equality is only call incidence, not probe meaning. -/
structure TransitionAt (a : NativeRequest p) where
  left : y.a1.Presentation a.input.region
  right : y.a1.Presentation (p.target a.input a.role a.query a.domain)
  arrow : A1SourceArrow y.a1 _ _ left right
  incidence : p.call a.input a.role a.query a.domain = .transition left right arrow

/-- Original common-interface comparison: TWO actual native restriction
receipts and original SOURCE agreement. TARGET agreement is not a field. -/
structure RepresentativeComparison
    (o : AASC.SMOriginalContinuationSite.NativeOperations
      (AASC.SMOriginalContinuationSite.originalSiteInput y.a1))
    (a b : NativeRequest p) (ta : TransitionAt p a) (tb : TransitionAt p b) where
  commonSource : y.roles.Domain
  commonTarget : y.roles.Domain
  interface : y.a1.Interface commonSource commonTarget
  continuation : y.roles.continuation commonSource commonTarget
  sourceLeft : y.a1.Presentation commonSource
  sourceRight : y.a1.Presentation commonSource
  targetLeft : y.a1.Presentation commonTarget
  targetRight : y.a1.Presentation commonTarget
  leftRestriction : o.ResD ta.arrow.interface ta.arrow.continuation ta.left ta.right
    interface continuation sourceLeft targetLeft
  rightRestriction : o.ResD tb.arrow.interface tb.arrow.continuation tb.left tb.right
    interface continuation sourceRight targetRight
  sourceAgreement : A1Preserves (y.a1.values interface)
    (y.a1.sourceReading interface sourceLeft) (y.a1.sourceReading interface sourceRight)

def TargetAgreement
    {o : AASC.SMOriginalContinuationSite.NativeOperations
      (AASC.SMOriginalContinuationSite.originalSiteInput y.a1)}
    {a b : NativeRequest p} {ta : TransitionAt p a} {tb : TransitionAt p b}
    (c : RepresentativeComparison p o a b ta tb) : Prop :=
  A1Preserves (y.a1.values c.interface)
    (y.a1.targetReading c.interface c.targetLeft) (y.a1.targetReading c.interface c.targetRight)

theorem original_invariants_are_symmetric (v : A1RoleValues) {a b : A1Reading v}
    (h : A1Preserves v a b) : A1Preserves v b a :=
  ⟨v.fieldEq.symm h.1,v.particleEq.symm h.2.1,v.quotientEq.symm h.2.2.1,
   v.transportEq.symm h.2.2.2.1,v.boundaryEq.symm h.2.2.2.2.1,
   h.2.2.2.2.2.1.symm,h.2.2.2.2.2.2.symm⟩

/-- A1 common-interface witness equivalence is derived from qualified native
restrictions and source agreement, before using the original A4 law. -/
theorem representative_targets_agree
    {o : AASC.SMOriginalContinuationSite.NativeOperations
      (AASC.SMOriginalContinuationSite.originalSiteInput y.a1)}
    {a b : NativeRequest p} {ta : TransitionAt p a} {tb : TransitionAt p b}
    (c : RepresentativeComparison p o a b ta tb) : TargetAgreement p c := by
  have left := (AASC.SMOriginalContinuationSite.restrictArrow o
    (AASC.SMOriginalContinuationSite.receiveOriginalArrow y.a1 ta.arrow) c.leftRestriction).preserves
  have right := (AASC.SMOriginalContinuationSite.restrictArrow o
    (AASC.SMOriginalContinuationSite.receiveOriginalArrow y.a1 tb.arrow) c.rightRestriction).preserves
  exact AASC.SMOriginalContinuationSite.original_invariants_are_transitive _ _ _ _
    (original_invariants_are_symmetric _ left)
    (AASC.SMOriginalContinuationSite.original_invariants_are_transitive _ _ _ _ c.sourceAgreement right)

/-- Original partial source operations on queries/extraction codomains. These
are source-qualified primitive data; this declaration does not create their
physical interpretation. Different queries using one call remain distinct.
No J witness, admission-compatible field, native read equation or SM output
is received. Equivalent is the ORIGINAL qualified comparison, not interfaceEq
alone; exposure/sameProbe retain its source boundary and particle scope. -/
structure OriginalTransitionProbes where
  operations : AASC.SMOriginalContinuationSite.NativeOperations
    (AASC.SMOriginalContinuationSite.originalSiteInput y.a1)
  Family : Type
  Authority : NativeRequest p → Type
  exposure : (a : NativeRequest p) → TransitionAt p a → Family → Type
  sameProbe : (a b : NativeRequest p) → (ta : TransitionAt p a) →
    (tb : TransitionAt p b) → (family : Family) →
    exposure a ta family → exposure b tb family → RepresentativeComparison p operations a b ta tb → Type
  witnessComparison : (a b : NativeRequest p) → (ta : TransitionAt p a) →
    (tb : TransitionAt p b) → (family : Family) →
    (ea : exposure a ta family) → (eb : exposure b tb family) →
    (eqv : RepresentativeComparison p operations a b ta tb) → sameProbe a b ta tb family ea eb eqv →
    p.BoundaryAnswer a.role a.query → p.BoundaryAnswer b.role b.query → Prop
  Persistence : (a b : SourceFrame R) → SourceStep a b → Type

variable (s : OriginalTransitionProbes p)

/-- Pre-result matched original occurrences. No output-agreement field. -/
structure MatchedRequests (a b : NativeRequest p) where
  left : TransitionAt p a
  right : TransitionAt p b
  family : s.Family
  leftExposure : s.exposure a left family
  rightExposure : s.exposure b right family
  equivalent : RepresentativeComparison p s.operations a b left right

/-- Same actual original application/extraction/authority, with no selector. -/
structure NativeObservation (a : NativeRequest p) where
  authority : s.Authority a
  result : ClassifiedResult R (p.target a.input a.role a.query a.domain)
    (p.targetParticle a.input a.role a.query a.domain)
  action : actionGraph R (p.call a.input a.role a.query a.domain) a.input.response result.response
  boundary : p.BoundaryAnswer a.role a.query
  extraction : p.extraction a.input a.role a.query a.domain result boundary
  persistence : s.Persistence a.input
    ⟨p.target a.input a.role a.query a.domain,
      p.targetParticle a.input a.role a.query a.domain,result.context,result.response⟩
    ⟨p.call a.input a.role a.query a.domain,action⟩

/-- Original Prop10.1/AdmRep law, on original operations BEFORE canonical J.
This law is received conditionally, not newly proved physical covariance. -/
structure OriginalTransitionAdmissible : Prop where
  covariance : ∀ {a b : NativeRequest p} (matched : MatchedRequests p s a b)
    (_targets : TargetAgreement p matched.equivalent)
    (probes : s.sameProbe a b matched.left matched.right matched.family
      matched.leftExposure matched.rightExposure matched.equivalent)
    (left : NativeObservation p s a) (right : NativeObservation p s b),
    s.witnessComparison a b matched.left matched.right matched.family
      matched.leftExposure matched.rightExposure matched.equivalent probes left.boundary right.boundary

/-- Domain receipt and literal pre-result incidence. No total frame realizer. -/
structure FrameDomain (f : Formation y) (frame : ProbeFrame (programme p f)) where
  request : NativeRequest p
  incidence : nativeFrame p f request = frame

def comparison {f : Formation y} (kind : ComparisonKind)
    {a b : ProbeFrame (programme p f)} (da : FrameDomain p f a) (db : FrameDomain p f b) : Type :=
  match kind with
  | .transition => MatchedRequests p s da.request db.request
  | .redescription | .transport | .loop => Empty

def probeComparison {f : Formation y} (kind : ComparisonKind)
    {a b : ProbeFrame (programme p f)} (da : FrameDomain p f a) (db : FrameDomain p f b)
    (matched : comparison p s kind da db) : Type :=
  match kind with
  | .transition => s.sameProbe da.request db.request matched.left matched.right matched.family
      matched.leftExposure matched.rightExposure matched.equivalent
  | .redescription | .transport | .loop => Empty.elim matched

def canonicalRelations (f : Formation y) : OriginalSourceRelations (programme p f) where
  Domain := FrameDomain p f
  probeAdmission := fun _ d => s.Authority d.request
  boundaryExtraction := by
    intro frame dom result _action _fixation boundary
    rcases dom with ⟨a,h⟩
    cases h
    exact p.extraction a.input a.role a.query a.domain result boundary
  particleCorrespondence := s.Persistence
  inputComparison := fun kind _ _ da db => comparison p s kind da db
  probeCorrespondence := fun kind _ _ da db matched => probeComparison p s kind da db matched
  boundaryComparison := by
    intro kind a b da db matched probes left right
    rcases da with ⟨ra,ha⟩
    rcases db with ⟨rb,hb⟩
    cases ha
    cases hb
    cases kind with
    | transition =>
      exact s.witnessComparison ra rb matched.left matched.right matched.family
        matched.leftExposure matched.rightExposure matched.equivalent probes left right
    | redescription => exact Empty.elim matched
    | transport => exact Empty.elim matched
    | loop => exact Empty.elim matched

def originalObservation (f : Formation y) {a : NativeRequest p} (v : NativeObservation p s a) :
    AASC.SMA4Retention.OriginalObservation (programme p f) (canonicalRelations p s f) where
  frame := nativeFrame p f a
  domain := ⟨a,rfl⟩
  probeAuthority := v.authority
  result := v.result
  action := v.action
  boundary := v.boundary
  extraction := v.extraction
  persistence := v.persistence

section Local
variable {f : Formation y} {i : ParticleIndex k f} {e : NativeE R i}
  {r : LedgerRole} {q : p.AD r} (entry : ApplicationEntry (programme p f) i e r q)

def localRequest : NativeRequest p := ⟨inputFrame R i e,r,q,entry.domain⟩

theorem local_request_is_original_frame :
    nativeFrame p f (localRequest p entry) = localProbeFrame (programme p f) entry := rfl

/-- Original local authority/persistence remain source inputs, as at576. -/
def localObservation (authority : s.Authority (localRequest p entry))
    (persistence : s.Persistence (inputFrame R i e) (resultFrame (programme p f) entry)
      (actualStep (programme p f) entry)) : NativeObservation p s (localRequest p entry) :=
  ⟨authority,entry.result,entry.action,entry.boundary,entry.extraction,persistence⟩

/-- Construct compatible from the original law; do not receive compatible. -/
def canonicalAdmission (law : OriginalTransitionAdmissible p s)
    (authority : s.Authority (localRequest p entry))
    (persistence : s.Persistence (inputFrame R i e) (resultFrame (programme p f) entry)
      (actualStep (programme p f) entry)) :
    SourceAdmission (programme p f) (canonicalRelations p s f) entry where
  originalDomain := ⟨localRequest p entry,rfl⟩
  probeAuthority := authority
  boundaryAuthority := entry.extraction
  persistence := persistence
  compatible := by
    intro kind other matched probes
    rcases other with ⟨frame,⟨a,h⟩,auth,result,action,boundary,extraction,standing⟩
    cases h
    cases kind with
    | transition =>
      exact law.covariance matched (representative_targets_agree p matched.equivalent) probes
        (localObservation p s entry authority persistence)
        ⟨auth,result,action,boundary,extraction,standing⟩
    | redescription => exact Empty.elim matched
    | transport => exact Empty.elim matched
    | loop => exact Empty.elim matched

/-- Actual683 reader receiving specialized to the CONSTRUCTED native J and
admission. Its type retains every supplied original query and counterpart;
only the qualified transition comparison slice is inhabited by this component. -/
theorem computed_counterpart_covariance
    (law : OriginalTransitionAdmissible p s)
    (authority : s.Authority (localRequest p entry))
    (persistence : s.Persistence (inputFrame R i e) (resultFrame (programme p f) entry)
      (actualStep (programme p f) entry)) :
    let J := canonicalRelations p s f
    let admission := canonicalAdmission p s entry law authority persistence
    ∀ (kind : ComparisonKind) {input : SourceFrame R} {role : LedgerRole} {query : p.AD role}
      (other : Application (AASC.SMOriginalAdmittedReader.received p f J) input role query),
      let observed := AASC.SMOriginalAdmittedReader.originalObservationAt p f J
        (AASC.SMOriginalAdmittedReader.fromApplication p f J other)
      ∀ (matched : J.inputComparison kind (localProbeFrame (programme p f) entry)
          observed.frame admission.originalDomain observed.domain)
        (probes : J.probeCorrespondence kind (localProbeFrame (programme p f) entry)
          observed.frame admission.originalDomain observed.domain matched),
        J.boundaryComparison kind (localProbeFrame (programme p f) entry) observed.frame
          admission.originalDomain observed.domain matched probes entry.boundary other.boundary :=
  AASC.SMOriginalAdmittedReader.original_admission_covers_every_computed_counterpart
    p f (canonicalRelations p s f) (canonicalAdmission p s entry law authority persistence)

end Local
end AASC.SMOriginalProbeRequest
