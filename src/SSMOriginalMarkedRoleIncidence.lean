import SSMOriginalCouplingQuotient
import SSMCurrentMatterAlphabet
import SSMCurrentMatterRepresentationPorts

/-! Frozen N2, V3 S1.3--5; CSP-S Def5.5/5.7, Def6.1, sections6.2--6.3.
The original finite-arity native chart supplies a pre-result slot/endpoint graph,
independent original operator-status declarations, and ONE original source
chart licence. Its endpoints are existing native odd indices, not four supplied
cell profiles. Their kinds/families are computed by the accepted component
maps. All marks act on ALL legs; the original graph, shared even/Higgs source,
full slot/status protocols, source owner and partial application receipts remain.
The input licence is conditional original authority, not certified by a Type.
This constructs a bounded source-native incidence/marking receiver, not full
RSM/OY identification, ancestry/Eq6, physical component admission or wholeN2.
No fixed weak-component invariance, positive neutral Dirac slot, total app,
source representative selector, fullC2 or SigY-completeness gate is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASC.SMOriginalMarkedRoleIncidence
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
section Endpoints
variable {J T : Type}

def endpointKind (k : GradedGauge.OddIndex J) : MatterKind :=
  match CurrentMatter.oddIndexEquiv J k with
  | .inl (x,_) => x.1
  | .inr (x,_) => x.1

def endpointFamily (k : GradedGauge.OddIndex J) : J :=
  match CurrentMatter.oddIndexEquiv J k with
  | .inl (x,_) => x.2.1
  | .inr (x,_) => x.2.1

/-- Literal represented source field endpointGenerator, including independent conjugate
indices. It is fixed before any outcome or physical licence is requested. -/
def endpointGenerator (k : GradedGauge.OddIndex J) : ChargedSM.LawAlgebra J :=
  ChargedPolynomial.odd ChargedSM.EvenPolynomial k

def markEndpoint (m : T ≃ J) (k : GradedGauge.OddIndex J) : GradedGauge.OddIndex T :=
  (CurrentMatter.nativeOddAlphabetEquiv m).symm k

theorem endpoint_kind_mark (m : T ≃ J) (k : GradedGauge.OddIndex J) :
    endpointKind (markEndpoint m k) = endpointKind k := by
  rcases k with ⟨k,b⟩ | ⟨k,b⟩
  · rcases k with ⟨i,c,a,s⟩ | ⟨i,a,s⟩ <;> fin_cases a <;> rfl
  · rcases k with ⟨i,c,s⟩ | k
    · rfl
    · rcases k with ⟨i,c,s⟩ | ⟨i,s⟩ <;> rfl

theorem endpoint_family_mark (m : T ≃ J) (k : GradedGauge.OddIndex J) :
    endpointFamily (markEndpoint m k) = m.symm (endpointFamily k) := by
  rcases k with ⟨k,b⟩ | ⟨k,b⟩
  · rcases k with ⟨i,c,a,s⟩ | ⟨i,a,s⟩ <;> fin_cases a <;> rfl
  · rcases k with ⟨i,c,s⟩ | k
    · rfl
    · rcases k with ⟨i,c,s⟩ | ⟨i,s⟩ <;> rfl

theorem endpoint_original_index_readback (m : T ≃ J) (k : GradedGauge.OddIndex J) :
    CurrentMatter.nativeOddAlphabetEquiv m (markEndpoint m k) = k :=
  (CurrentMatter.nativeOddAlphabetEquiv m).apply_symm_apply k

theorem endpoint_original_generator_readback (m : T ≃ J) (k : GradedGauge.OddIndex J) :
    CurrentMatter.alphabetFieldEquiv m (endpointGenerator (markEndpoint m k)) = endpointGenerator k := by
  simp only [endpointGenerator,CurrentMatter.actual_alphabet_generator,endpoint_original_index_readback]

end Endpoints

variable {formed : entry.CopyDomain I z p}
  (c : OriginalCouplingInput a entry z p formed)

/-- ORIGINAL source declarations precede evaluation/qualification. G retains
its entire original payload; legs lists only its native odd endpoints. Other
source data, shared Higgs/even inputs and full bridge remain in g/c. Status is
an independent original declaration on every kind/family, not inferred from G
or from WY. SourceLicence is the original interpretation/admission hypothesis,
indexed by the literal native operations and exact same source data below.
No field supplies four answers, a final comparison, or an unconditional app. -/
structure OriginalRoleInput where
  G : Type
  slot : G → c.Slot
  legs : G → List (GradedGauge.OddIndex I)
  operatorStatus : SourceProtocol (MatterKind × I)
  SourceLicence : (G → c.Slot) → (G → List (GradedGauge.OddIndex I)) →
    (GradedGauge.OddIndex I → ChargedSM.LawAlgebra I) →
    (SourceArgs z p .contraction → Except FamilyFailure ℂ) →
    (native : TypeRoleDatum I) → actualRoleLicence entry.inherited native →
    (BridgeClass a → ProtocolSignature (bridgeProtocol a)) →
    SourceProtocol (MatterKind × I) → Type
  licence : SourceLicence slot legs endpointGenerator (nativeOperation z p)
    (typeRoleDatum z p (permissions entry.inherited z p)
      (primitiveLicence entry.inherited z p) (entry.chargedRequest I z p)
      (entry.extraRequest I z p))
    (receivedRoleLicence entry z p formed) (bridgeSignature a) operatorStatus
  Application : (g : G) → (w : c.WY (slot g)) →
    ApplicationReceipt c ⟨slot g,w⟩ → Type

variable (s : OriginalRoleInput c) {T : Type}

def originalLeg (g : s.G) (n : Fin (s.legs g).length) : GradedGauge.OddIndex I :=
  (s.legs g).get n

/-- Every original leg is pulled back; no sibling or cross-family leg is cut. -/
def markedLegs (m : T ≃ I) (g : s.G) :
    Fin (s.legs g).length → GradedGauge.OddIndex T :=
  fun n => markEndpoint m (originalLeg c s g n)

theorem whole_graph_leg_readback (m : T ≃ I) (g : s.G) (n : Fin (s.legs g).length) :
    CurrentMatter.nativeOddAlphabetEquiv m (markedLegs c s m g n) =
      originalLeg c s g n := endpoint_original_index_readback m _

theorem whole_graph_generator_readback (m : T ≃ I) (g : s.G)
    (n : Fin (s.legs g).length) :
    CurrentMatter.alphabetFieldEquiv m (endpointGenerator (markedLegs c s m g n)) =
      endpointGenerator (originalLeg c s g n) := endpoint_original_generator_readback m _

/- The shared even coefficient ring, hence all its Higgs coordinates, is the
same one at every incident operation. No independent Higgs copy is chosen. -/
omit [Fintype I] [DecidableEq I] in
theorem shared_coefficient_readback (m : T ≃ I) (r : ChargedSM.EvenPolynomial) :
    CurrentMatter.alphabetFieldEquiv m
      (algebraMap ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra T) r) =
        algebraMap ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra I) r :=
  CurrentMatter.actual_alphabet_coefficient m r

/-- The complete original graph and actual leg occurrence remain, not just a
Boolean membership or selected scalar. Empty fibres do not classify status. -/
abbrev RoleFibre (m : T ≃ I) (f : MatterKind) (i : T) :=
  (g : s.G) × {n : Fin (s.legs g).length //
    endpointKind (originalLeg c s g n) = f ∧ endpointFamily (originalLeg c s g n) = m i}

theorem restricted_endpoint_is_marked_role (m : T ≃ I) (f : MatterKind) (i : T)
    (r : RoleFibre c s m f i) :
    endpointKind (markedLegs c s m r.1 r.2.val) = f ∧
    endpointFamily (markedLegs c s m r.1 r.2.val) = i := by
  constructor
  · exact (endpoint_kind_mark m _).trans r.2.property.1
  · exact (endpoint_family_mark m _).trans
      ((congrArg m.symm r.2.property.2).trans (m.symm_apply_apply i))

def slotProtocol (m : T ≃ I) (f : MatterKind) (i : T) :
    SourceProtocol (RoleFibre c s m f i) :=
  pullbackProtocol c.slotProtocol (fun r => s.slot r.1)

theorem complete_incident_slot_readback (m : T ≃ I) (f : MatterKind) (i : T)
    (r : RoleFibre c s m f i) :
    protocolSignature (slotProtocol c s m f i) r =
      protocolSignature c.slotProtocol (s.slot r.1) := rfl

/-- Original status declarations cover their original raw kind/family addresses
independently of positive coupling/graph/application occupancy. The complete
protocol, with Type-valued domains and all replies, is pulled back. -/
def markedStatus (m : T ≃ I) : SourceProtocol (T × MatterKind) :=
  pullbackProtocol s.operatorStatus (fun cell => (cell.2,m cell.1))

theorem original_status_domain_retained (m : T ≃ I) (i : T) (f : MatterKind)
    (q : s.operatorStatus.Request) :
    (markedStatus c s m).Domain (i,f) q = s.operatorStatus.Domain (f,m i) q := rfl

theorem complete_original_status_readback (m : T ≃ I) (i : T) (f : MatterKind) :
    protocolSignature (markedStatus c s m) (i,f) =
      protocolSignature s.operatorStatus (f,m i) := rfl

/-- Every mark is retained; a mark is not a preferred numbering or a new count. -/
abbrev OriginalMarking {E : ℝ} := OccN entry z p formed E ≃ I

theorem original_marking_torsor_nonempty {E : ℝ} (receipt : Receipt entry z p formed E) :
    Nonempty (OriginalMarking (entry := entry) (z := z) (p := p) (formed := formed) (E := E)) :=
  ⟨(occupationEquiv entry z p receipt).symm⟩

/-- Four CURRENT native generator restrictions, computed from the full existing
index equivalence; neutral has no invented right/conjugate singlet index. -/
def leftGenerator (m : T ≃ I) (f : MatterKind) (i : T)
    (color : CurrentMatter.LeftColor f) (spin : Fin 2) (conjugate : Bool) :=
  CurrentMatter.leftField I f (m i) color spin conjugate

def rightGenerator (m : T ≃ I) (f : MatterKind) (i : T)
    (color : CurrentMatter.RightColor f) (spin : Fin 2) (conjugate : Bool) :=
  CurrentMatter.rightField I f (m i) color spin conjugate

omit [Fintype I] [DecidableEq I] in
theorem original_left_generator_binding (m : T ≃ I) (f : MatterKind) (i : T)
    (color : CurrentMatter.LeftColor f) (spin : Fin 2) (conjugate : Bool) :
    CurrentMatter.alphabetFieldEquiv m (CurrentMatter.leftField T f i color spin conjugate) =
      leftGenerator m f i color spin conjugate :=
  CurrentMatter.actual_alphabet_left_cell_generator m f i color spin conjugate

omit [Fintype I] [DecidableEq I] in
theorem original_right_generator_binding (m : T ≃ I) (f : MatterKind) (i : T)
    (color : CurrentMatter.RightColor f) (spin : Fin 2) (conjugate : Bool) :
    CurrentMatter.alphabetFieldEquiv m (CurrentMatter.rightField T f i color spin conjugate) =
      rightGenerator m f i color spin conjugate :=
  CurrentMatter.actual_alphabet_right_cell_generator m f i color spin conjugate

/-- Genuine source boundary/continuation TYPES of this fixed original target,
not invented Type-valued substitutes or assertions of successful histories. -/
abbrev originalBoundaryQueries := (r : LedgerRole) × y.boundaryFamily.Query y.target r

abbrev originalBoundaryAnswers (q : originalBoundaryQueries (y := y)) :=
  y.boundaryFamily.RawAnswer y.target q.1 q.2
abbrev originalContinuationType := y.roles.continuation y.target y.target

/-- Whole-field operands, not independent four-field answer callbacks. -/
def markedPorts (m : T ≃ I) (x : ActualFieldTuple I) : T × Fin 2 → AASC.SMOriginalPolynomialRoles.CellPorts :=
  fun cell => AASC.SMOriginalPolynomialRoles.ports x (m cell.1,cell.2)

def sourcePorts (m : T ≃ I) (v : T × Fin 2 → AASC.SMOriginalPolynomialRoles.CellPorts) :
    I × Fin 2 → AASC.SMOriginalPolynomialRoles.CellPorts :=
  fun cell => v (m.symm cell.1,cell.2)

omit [Fintype I] [DecidableEq I] in
theorem all_native_operands_reconstruct (m : T ≃ I) (x : ActualFieldTuple I) :
    AASC.SMOriginalPolynomialRoles.assemble (sourcePorts m (markedPorts m x)) = x := by
  have h : sourcePorts m (markedPorts m x) = AASC.SMOriginalPolynomialRoles.ports x := by
    funext cell
    simp only [sourcePorts,markedPorts,Equiv.apply_symm_apply]
  rw [h,AASC.SMOriginalPolynomialRoles.assemble_ports]

/-- Optional ORIGINAL graph/application incidence. Source, shared input,
actual native request and both original receipts all remain available. -/
abbrev GraphApplication (g : s.G) :=
  (w : c.WY (s.slot g)) × (q : ApplicationReceipt c ⟨s.slot g,w⟩) × s.Application g w q

def actualEvent (g : s.G) (q : GraphApplication c s g) :=
  (evaluated c ⟨s.slot g,q.1⟩ q.2.1,q.2.2,s.licence)

theorem original_application_receipts_retained (g : s.G) (q : GraphApplication c s g) :
    (actualEvent c s g q).1.2.1 = q.2.1.2 ∧
    (actualEvent c s g q).1.2.2 = c.incidence (s.slot g) q.1 ∧
    (actualEvent c s g q).2.1 = q.2.2 ∧
    (actualEvent c s g q).2.2 = s.licence := ⟨rfl,rfl,rfl,rfl⟩

theorem application_all_operands_reconstruct (m : T ≃ I) (g : s.G)
    (q : GraphApplication c s g) :
    AASC.SMOriginalPolynomialRoles.assemble (sourcePorts m
      (markedPorts m (fieldCoordinates z p (invocation c ⟨s.slot g,q.1⟩ q.2.1).left))) =
      fieldCoordinates z p (invocation c ⟨s.slot g,q.1⟩ q.2.1).left ∧
    AASC.SMOriginalPolynomialRoles.assemble (sourcePorts m
      (markedPorts m (fieldCoordinates z p (invocation c ⟨s.slot g,q.1⟩ q.2.1).right))) =
      fieldCoordinates z p (invocation c ⟨s.slot g,q.1⟩ q.2.1).right :=
  ⟨all_native_operands_reconstruct m _,all_native_operands_reconstruct m _⟩

theorem application_uses_original_native_operation (g : s.G) (q : GraphApplication c s g) :
    nativeOperation z p (arguments c ⟨s.slot g,q.1⟩ q.2.1) =
      .ok (contractionValue z p (invocation c ⟨s.slot g,q.1⟩ q.2.1)) :=
  literal_operation_application c _ _

def actualBridge (laws : OriginalComparisonLaws c) (g : s.G) (q : GraphApplication c s g) :=
  bridgeOnClass c laws (couplingClass c laws ⟨s.slot g,q.1⟩)

theorem application_bridge_is_same_source (laws : OriginalComparisonLaws c)
    (g : s.G) (q : GraphApplication c s g) :
    actualBridge c s laws g q = c.bridge (s.slot g) q.1 := rfl

end AASC.SMOriginalMarkedRoleIncidence
