import SSMOriginalMarkedRoleIncidence

/-! Frozen N2, V3 S1.3--5; CSP-S6.1--6.3, FCGS-I5.1.
Four actual current SOURCE restrictions, computed from the same accepted native
source and bridge. No four complete profiles, rho, or theta are input fields.
The source package below is OUTPUT; its native datum/authority are computed.
Every current record retains the entire original source; all observed current
coordinates are functions of that source, root, kind and one whole-source mark.
The fixed all-left polynomial convention remains explicit: no physical adjoint
or invariant one-component SU(2) subrepresentation is inferred.
The richer same-kind display has no separately inserted coupling matrix/scalar,
history or failure-provenance fields. It retains the ENTIRE original structural
status protocol under its existing source interpretation; no type alone proves
that an arbitrary supplied protocol is free of numerical payloads.
This constructs current restriction records/object maps, not the entire original
If presentation groupoid, its component classification or the ancestral Eq6.
Original chart/status/source authority remains an explicit conditional input.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASC.SMOriginalRootedRestrictions
open AASC.SMOriginalMarkedRoleIncidence
open AASC.SMOriginalCouplingQuotient
open AASC.SMOriginalCouplingBinding
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
  AASC.SMOriginalBridgeWitnessReduction AASC.SMOriginalNativeSourceBinding
  AASC.SMOriginalJointSourceBridge AASC.SMOriginalNeutralSourceInputs
  AASC.SMOriginalNeutralInventory AASC.SMOriginalNeutralCanonicalCore
  AASC.SMOriginalNeutralContextTransport AASC.SMOriginalNeutralReceipt
  AASC.SMOriginalNeutralField
  AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.ActualGauge
  AASCKleinGordon.StructuralSM.GradedGauge AASCKleinGordon.StructuralSM.GenerationPacket
  AASCKleinGordon.StructuralSM.InvariantTrilinears

variable {U : Type} {D : U} {y : OriginalYD U D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  {m : SourceModules y} {red : ReductionData y b vs v assemble} {rs : ResidualSchema red}
  {src : SourceCandidate m red rs} {d : DeformationInput src}
  {o : OriginalOrderInput d} {a : OriginalBridgeInput o}
  {owner : y.a1.Presentation y.target} {entry : SourceEntry y owner}
  {I : Type} [Fintype I] [DecidableEq I]
  {z : EdgePhases I} {p : OriginalFamilyParameters}



open AASCKleinGordon.StructuralSM.ActualLawReception
open AASCKleinGordon.StructuralSM.LocalLaw

variable {formed : entry.CopyDomain I z p}

/-- Output containing the complete SAME source, not an input array of profiles. -/
structure CompleteSource where
  coupling : OriginalCouplingInput a entry z p formed
  roles : OriginalRoleInput coupling
  queryRestrictions : OriginalQueryRestrictions a
  mediationLaw : SourceOperationUniqueness a

/-- The native datum is COMPUTED from the fixed source context, so an
arbitrary package cannot replace it with unrelated native data. -/
def CompleteSource.native (_s : CompleteSource (a := a) (entry := entry)
    (z := z) (p := p) (formed := formed)) : TypeRoleDatum I :=
  typeRoleDatum z p (permissions entry.inherited z p)
    (primitiveLicence entry.inherited z p) (entry.chargedRequest I z p)
    (entry.extraRequest I z p)

def CompleteSource.nativeAuthority (s : CompleteSource (a := a) (entry := entry)
    (z := z) (p := p) (formed := formed)) : actualRoleLicence entry.inherited s.native :=
  receivedRoleLicence entry z p formed

/-- Literal source constructor. The native datum and its original authority
are the accepted computations of674/693, not newly supplied result fields. -/
def completeSource (c : OriginalCouplingInput a entry z p formed)
    (s : OriginalRoleInput c) (r : OriginalQueryRestrictions a)
    (u : SourceOperationUniqueness a) : CompleteSource (a := a) (entry := entry)
      (z := z) (p := p) (formed := formed) where
  coupling := c
  roles := s
  queryRestrictions := r
  mediationLaw := u

variable (c : OriginalCouplingInput a entry z p formed) (s : OriginalRoleInput c)
  (r : OriginalQueryRestrictions a) (u : SourceOperationUniqueness a)
  {T : Type}

/-- Actual rooted current record retains its ENTIRE source and mark. -/
structure CurrentRecord (T : Type) where
  source : CompleteSource (a := a) (entry := entry) (z := z) (p := p) (formed := formed)
  marking : T ≃ I
  root : T
  kind : MatterKind

abbrev Positioned (T : Type) (f : MatterKind) := T × {k : MatterKind // k = f}

def rho (m : T ≃ I) (f : MatterKind) (x : Positioned T f) :
    CurrentRecord (a := a) (entry := entry) (z := z) (p := p) (formed := formed) T :=
  ⟨completeSource c s r u,m,x.1,x.2.val⟩

def neutralRestriction (m : T ≃ I) (i : T) := rho c s r u m .neutralWeak (i,⟨_,rfl⟩)
def leptonRestriction (m : T ≃ I) (i : T) := rho c s r u m .colorlessCharged (i,⟨_,rfl⟩)
def upRestriction (m : T ≃ I) (i : T) := rho c s r u m .coloredUp (i,⟨_,rfl⟩)
def downRestriction (m : T ≃ I) (i : T) := rho c s r u m .coloredDown (i,⟨_,rfl⟩)

variable (q : CurrentRecord (a := a) (entry := entry) (z := z) (p := p) (formed := formed) T)

def nativeFamily := q.marking q.root
def leftSpecies := CurrentMatter.leftSpecies q.kind
def rightSpecies := CurrentMatter.rightSpecies q.kind
def weakMember := CurrentMatter.weakComponent q.kind
def leftAction := CurrentMatter.leftActionPort q.kind
def rightAction := CurrentMatter.rightActionPort q.kind
abbrev leftColor := CurrentMatter.LeftColor q.kind
abbrev rightColor := CurrentMatter.RightColor q.kind

def leftFields (color : leftColor q) (spin : Fin 2) (conjugate : Bool) :=
  CurrentMatter.leftField I q.kind (nativeFamily q) color spin conjugate

def rightFields (color : rightColor q) (spin : Fin 2) (conjugate : Bool) :=
  CurrentMatter.rightField I q.kind (nativeFamily q) color spin conjugate

/-- The complete graph, and its selected incidence, remain present. -/
abbrev Incidence := RoleFibre q.source.coupling q.source.roles q.marking q.kind q.root

def slotLaw : SourceProtocol (Incidence q) :=
  slotProtocol q.source.coupling q.source.roles q.marking q.kind q.root

def statusLaw : SourceProtocol Unit :=
  pullbackProtocol q.source.roles.operatorStatus (fun _ => (q.kind,nativeFamily q))

def allMarkedLegs (g : q.source.roles.G) :=
  markedLegs q.source.coupling q.source.roles q.marking g

abbrev OriginalApplications (g : q.source.roles.G) :=
  GraphApplication q.source.coupling q.source.roles g

def originalEvent (g : q.source.roles.G) (app : OriginalApplications q g) :=
  actualEvent q.source.coupling q.source.roles g app

/-- Full carrier and actual partial mediation, not a manufactured positive
coupling or a choice of bridge point at every root. -/
def bridgeLaw :=
  (bridgeSignature a,orderProjection a q.source.queryRestrictions,
   deformationProjection a q.source.queryRestrictions,ReducedRelation a,
   reducedMediation a q.source.mediationLaw)

abbrev boundaryQueries := originalBoundaryQueries (y := y)
abbrev boundaryAnswers (x : boundaryQueries (y := y)) := originalBoundaryAnswers x
abbrev continuationType := originalContinuationType (y := y)

/-- The actual four operand sorts. The duals retain the original all-left
source convention; neutral has no invented right singlet. -/
def Operand : MatterKind → Type
  | .neutralWeak => ℂ
  | .colorlessCharged => ℂ × ℂ
  | .coloredUp | .coloredDown => Color × ColorDual

def selectOperand : (f : MatterKind) → AASC.SMOriginalPolynomialRoles.CellPorts → Operand f
  | .neutralWeak,x => x.1
  | .colorlessCharged,x => x.2.1
  | .coloredUp,x => x.2.2.1
  | .coloredDown,x => x.2.2.2

def operand (x : ActualFieldTuple I) (spin : Fin 2) : Operand q.kind :=
  selectOperand q.kind (AASC.SMOriginalPolynomialRoles.ports x (nativeFamily q,spin))

/-- Act on the complete field FIRST; a weak component is display data. -/
def operatedOperand (g : SMGroup) (x : ActualFieldTuple I) (spin : Fin 2) : Operand q.kind :=
  operand q (q.source.native.representation g x) spin

/-- Rich same-kind coordinate display. No separately inserted coupling matrix,
scalar, history or failure provenance. The full original status protocol is kept
at its existing physical interpretation; its abstract Reply sort is not censored. -/
structure CountFreeRecord (T : Type) where
  root : T
  kind : MatterKind
  leftSpecies : ChiralSpecies
  rightSpecies : Option ChiralSpecies
  weakMember : Fin 2
  leftColor : Type
  rightColor : Type
  leftAction : CurrentMatter.LeftActionPort
  rightAction : CurrentMatter.RightActionPort
  status : SourceProtocol Unit
  bridge : (BridgeClass a → ProtocolSignature (bridgeProtocol a)) ×
    (BridgeClass a → OrderClass o) × (BridgeClass a → SourceDeformationClass d) ×
    (OrderClass o → SourceDeformationClass d → Prop) × (SupportedOrder a → SourceDeformationClass d)
  BoundaryQuery : Type
  BoundaryAnswer : BoundaryQuery → Type
  Continuation : Type

/-- Restrict the original displayed fields; do not equate complete targets. -/
def commonReduct : CountFreeRecord (a := a) T where
  root := q.root
  kind := q.kind
  leftSpecies := leftSpecies q
  rightSpecies := rightSpecies q
  weakMember := weakMember q
  leftColor := leftColor q
  rightColor := rightColor q
  leftAction := leftAction q
  rightAction := rightAction q
  status := statusLaw q
  bridge := bridgeLaw q
  BoundaryQuery := boundaryQueries (y := y)
  BoundaryAnswer := boundaryAnswers
  Continuation := continuationType (y := y)

theorem rho_source_root_kind (m : T ≃ I) (f : MatterKind) (x : Positioned T f) :
    (rho c s r u m f x).source = completeSource c s r u ∧
    (rho c s r u m f x).root = x.1 ∧ (rho c s r u m f x).kind = f :=
  ⟨rfl,rfl,x.2.property⟩

theorem current_native_family (m : T ≃ I) (f : MatterKind) (x : Positioned T f) :
    nativeFamily (rho c s r u m f x) = m x.1 := rfl

theorem four_current_sources (m : T ≃ I) (i : T) :
    (neutralRestriction c s r u m i).source = completeSource c s r u ∧
    (leptonRestriction c s r u m i).source = completeSource c s r u ∧
    (upRestriction c s r u m i).source = completeSource c s r u ∧
    (downRestriction c s r u m i).source = completeSource c s r u := ⟨rfl,rfl,rfl,rfl⟩

theorem native_datum_computed : (completeSource c s r u).native =
    typeRoleDatum z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p)
      (entry.chargedRequest I z p) (entry.extraRequest I z p) := rfl

theorem native_authority_retained : (completeSource c s r u).nativeAuthority =
    receivedRoleLicence entry z p formed := rfl

theorem four_operand_readbacks (m : T ≃ I) (i : T) (x : ActualFieldTuple I) (spin : Fin 2) :
    operand (neutralRestriction c s r u m i) x spin = (x.2.1 (m i,spin)) 0 ∧
    operand (leptonRestriction c s r u m i) x spin = ((x.2.1 (m i,spin)) 1,x.2.2.2.2 (m i,spin)) ∧
    operand (upRestriction c s r u m i) x spin =
      ((fun color => quarkCoordinates (x.1 (m i,spin)) (color,0)),x.2.2.1 (m i,spin)) ∧
    operand (downRestriction c s r u m i) x spin =
      ((fun color => quarkCoordinates (x.1 (m i,spin)) (color,1)),x.2.2.2.1 (m i,spin)) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem original_whole_action_before_restriction (m : T ≃ I) (f : MatterKind)
    (x : Positioned T f) (g : SMGroup) (v : ActualFieldTuple I) (spin : Fin 2) :
    operatedOperand (rho c s r u m f x) g v spin =
      operand (rho c s r u m f x) (actualFieldRepresentation I g v) spin := rfl

theorem full_status_domain_retained (m : T ≃ I) (f : MatterKind) (x : Positioned T f)
    (ask : s.operatorStatus.Request) :
    (statusLaw (rho c s r u m f x)).Domain () ask =
      s.operatorStatus.Domain (f,m x.1) ask := by
  rcases x with ⟨i,k,hk⟩
  subst k
  rfl

theorem all_original_graph_generators_retained (m : T ≃ I) (f : MatterKind)
    (x : Positioned T f) (g : s.G) (n : Fin (s.legs g).length) :
    CurrentMatter.alphabetFieldEquiv m
      (endpointGenerator (allMarkedLegs (rho c s r u m f x) g n)) =
      endpointGenerator (originalLeg c s g n) := whole_graph_generator_readback c s m g n

theorem common_reduct_root_kind : (commonReduct q).root = q.root ∧
    (commonReduct q).kind = q.kind := ⟨rfl,rfl⟩

theorem common_reduct_original_status : (commonReduct q).status = statusLaw q := rfl

theorem common_reduct_original_bridge : (commonReduct q).bridge =
    (bridgeSignature a,orderProjection a q.source.queryRestrictions,
      deformationProjection a q.source.queryRestrictions,ReducedRelation a,
      reducedMediation a q.source.mediationLaw) := rfl

theorem common_reduct_original_interfaces :
    (commonReduct q).BoundaryQuery = originalBoundaryQueries (y := y) ∧
    (commonReduct q).Continuation = originalContinuationType (y := y) := ⟨rfl,rfl⟩


/-- The actual693 neutral-root receipt remains attached to the current record.
This does not activate a new full FCGS target or choose a global marking. -/
structure OccupiedRecord (E : ℝ) where
  receipt : Receipt entry z p formed E
  current : CurrentRecord (a := a) (entry := entry) (z := z) (p := p)
    (formed := formed) (OccN entry z p formed E)

def rootedRho {E : ℝ} (receipt : Receipt entry z p formed E)
    (m : OriginalMarking (entry := entry) (z := z) (p := p) (formed := formed) (E := E))
    (f : MatterKind) (x : Positioned (OccN entry z p formed E) f) :
    OccupiedRecord (a := a) (entry := entry) (z := z) (p := p) (formed := formed) E :=
  ⟨receipt,rho c s r u m f x⟩

theorem actual_root_markings_nonempty {E : ℝ} (receipt : Receipt entry z p formed E) :
    Nonempty (OriginalMarking (entry := entry) (z := z) (p := p) (formed := formed) (E := E)) :=
  original_marking_torsor_nonempty receipt

theorem rooted_receipt_and_source_retained {E : ℝ} (receipt : Receipt entry z p formed E)
    (m : OriginalMarking (entry := entry) (z := z) (p := p) (formed := formed) (E := E))
    (f : MatterKind) (x : Positioned (OccN entry z p formed E) f) :
    (rootedRho c s r u receipt m f x).receipt = receipt ∧
    (rootedRho c s r u receipt m f x).current.source = completeSource c s r u := ⟨rfl,rfl⟩

theorem rooted_common_root_and_kind {E : ℝ} (receipt : Receipt entry z p formed E)
    (m : OriginalMarking (entry := entry) (z := z) (p := p) (formed := formed) (E := E))
    (f : MatterKind) (x : Positioned (OccN entry z p formed E) f) :
    (commonReduct (rootedRho c s r u receipt m f x).current).root = x.1 ∧
    (commonReduct (rootedRho c s r u receipt m f x).current).kind = f :=
  ⟨rfl,x.2.property⟩

/-- The inherited relative-charge content is the ACTUAL weighted whole action;
no new numerical charge table or assumed final matching equation is an input. -/
theorem current_left_charge_action (m : T ≃ I) (f : MatterKind) (x : Positioned T f) :
    leftAction (rho c s r u m f x) = match f with
      | .neutralWeak | .colorlessCharged => .inl
          ((weighted weakRepresentation (hyperchargeCharacter (hypercharge (CurrentMatter.leftSpecies f)))).comp ambientInclusion)
      | .coloredUp | .coloredDown => .inr
          ((weighted unweightedQuark (hyperchargeCharacter (hypercharge (CurrentMatter.leftSpecies f)))).comp ambientInclusion) := by
  rcases x with ⟨i,k,hk⟩
  subst k
  cases f <;> exact CurrentMatter.actual_left_action_charge_port _

theorem current_right_charge_action (m : T ≃ I) (f : MatterKind) (x : Positioned T f) :
    rightAction (rho c s r u m f x) = match f with
      | .neutralWeak => none
      | .colorlessCharged => some (.inl
          ((weighted (trivialRepresentation (G:=Gauge) (V:=ℂ))
            (hyperchargeCharacter (hypercharge .chargedConjugate))).comp ambientInclusion))
      | .coloredUp => some (.inr
          ((weighted (contragredient.comp colorRepresentation)
            (hyperchargeCharacter (hypercharge .upConjugate))).comp ambientInclusion))
      | .coloredDown => some (.inr
          ((weighted (contragredient.comp colorRepresentation)
            (hyperchargeCharacter (hypercharge .downConjugate))).comp ambientInclusion)) := by
  rcases x with ⟨i,k,hk⟩
  subst k
  cases f <;> exact CurrentMatter.actual_right_action_charge_port _

end AASC.SMOriginalRootedRestrictions
