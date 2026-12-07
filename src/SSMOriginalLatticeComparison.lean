import SSMOriginalLatticeResidual

/-! Whole original A5 finite-test observation receiving.
Original state restriction/formation operations and actual per-query frame
data are received before V/Core/q under their ORIGINAL source hypotheses.
No assembly is required for every test: Supports is the original partial
relation. Original graph fidelity retains failed/inactive operations.
The whole raw reader is computed from its actual source frame; an independent
reader plus a desired matching equation is not supplied. The comparison
retains FIXED actual assembled observations, possibly different local probes
and encoders, and the entire source call/extraction entries. There is no
shared-operation or universal transport requirement, decoder, selector or
existential choice of observations manufacturing a weaker comparison.
-/
namespace AASC.SMLatticeComparison
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment AASC.SMPreparedSource
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMAbelianAction
  AASC.SMAuthoritativeRatio AASC.SMResidualRatio AASC.SMLatticeSource
  AASC.SMLatticeResidual
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {d0 : OriginalPreparation y} {R : ResponseGraphs d0.particles}

/-- Fixed original partial state-formation/restriction schema on the SAME raw
source E. These must be the original source operations, not arbitrary Types
certified by these field names. No universal support inhabitant is an input. -/
structure OriginalStateFormation (R : ResponseGraphs d0.particles) where
  Supports : (i : ParticleIndex d0.particles d0.formation) → NativeE R i → OriginalFiniteTest y → Type
  assemble : (i : ParticleIndex d0.particles d0.formation) → (e : NativeE R i) →
    (t : OriginalFiniteTest y) → Supports i e t → OriginalAssembly t

variable (p : Programme R d0.formation) (s : OriginalStateFormation (d0 := d0) R)

structure FrameCode (i : ParticleIndex d0.particles d0.formation) (e : NativeE R i)
    (r : LedgerRole) (q : p.AD r) where
  test : OriginalFiniteTest y
  support : s.Supports i e test
  beta : y.boundaryFamily.Query y.target r
  encode : y.boundaryFamily.RawAnswer y.target r beta → p.RawAnswer r q
  respects : ∀ x z, (y.boundaryFamily.answerEq y.target r beta).r x z →
    (p.answerEq r q).r (encode x) (encode z)

def frameAssembly {i : ParticleIndex d0.particles d0.formation} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} (f : FrameCode p s i e r q) :=
  s.assemble i e f.test f.support

def frameObservation {i : ParticleIndex d0.particles d0.formation} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} (f : FrameCode p s i e r q) :=
  y.boundaryFamily.read y.target (d0.assemble f.test (frameAssembly p s f)) r f.beta

def observe {i : ParticleIndex d0.particles d0.formation} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} (f : FrameCode p s i e r q) := f.encode (frameObservation p s f)

/-- Original operation-level encoding/fidelity data, fixed before native
operations and qualification. No native/NF/zero/guard equality is a field. -/
structure OriginalEncoding where
  frame : ∀ (i : ParticleIndex d0.particles d0.formation) (e : NativeE R i) r q, FrameCode p s i e r q
  boundaryFidelity : ∀ i e r q b, p.supportsBoundary r q (observe p s (frame i e r q)) b ↔
    Nonempty (Σ w : ApplicationEntry p i e r q, PLift ((p.boundaryEq r q).r w.boundary b))
  statusFidelity : ∀ i e r q b, p.supportsStatus r q (observe p s (frame i e r q)) b ↔
    Nonempty (Σ w : StatusEntry p i e r q, PLift ((p.statusEq r q).r w.status b))

variable (encoding : OriginalEncoding p s)

def constructedOutput : OriginalOutput p where
  wholeReply := fun i e r q =>
    ⟨observe p s (encoding.frame i e r q),encoding.boundaryFidelity i e r q,encoding.statusFidelity i e r q⟩

abbrev prepared := sourcePreparation d0 p (constructedOutput p s encoding)

theorem whole_reader_is_computed_from_actual_frame
    (i : ParticleIndex d0.particles d0.formation) (e : NativeE R i) (r : LedgerRole) (q : p.AD r) :
    (source (prepared p s encoding)).W_R i e r q = observe p s (encoding.frame i e r q) := rfl

variable (P : RawProgramme (prepared p s encoding))

/-- EXACT original per-test A5 domain on two computed source outputs.
The finite test may vary by record. Common target observation correspondence
does not identify local queries/encoders or operation heads. Full actual calls
and their same-result extraction remain; no universal transport is assumed. -/
structure OriginalComparison (left right : RawApplication P) where
  role : LedgerRole
  leftQuery : p.AD role
  rightQuery : p.AD role
  test : OriginalFiniteTest y
  leftSupport : s.Supports (rawOutputIndex (d := prepared p s encoding) (P := P) left) (rawOutput (d := prepared p s encoding) (P := P) left) test
  rightSupport : s.Supports (rawOutputIndex (d := prepared p s encoding) (P := P) right) (rawOutput (d := prepared p s encoding) (P := P) right) test
  beta : y.boundaryFamily.Query y.target role
  leftEncode : y.boundaryFamily.RawAnswer y.target role beta → p.RawAnswer role leftQuery
  rightEncode : y.boundaryFamily.RawAnswer y.target role beta → p.RawAnswer role rightQuery
  leftRespects : ∀ x z, (y.boundaryFamily.answerEq y.target role beta).r x z →
    (p.answerEq role leftQuery).r (leftEncode x) (leftEncode z)
  rightRespects : ∀ x z, (y.boundaryFamily.answerEq y.target role beta).r x z →
    (p.answerEq role rightQuery).r (rightEncode x) (rightEncode z)
  leftFrame : encoding.frame (rawOutputIndex (d := prepared p s encoding) (P := P) left) (rawOutput (d := prepared p s encoding) (P := P) left) role leftQuery =
    (⟨test,leftSupport,beta,leftEncode,leftRespects⟩ : FrameCode p s _ _ role leftQuery)
  rightFrame : encoding.frame (rawOutputIndex (d := prepared p s encoding) (P := P) right) (rawOutput (d := prepared p s encoding) (P := P) right) role rightQuery =
    (⟨test,rightSupport,beta,rightEncode,rightRespects⟩ : FrameCode p s _ _ role rightQuery)
  gauge : OriginalGaugeFamily
    (s.assemble (rawOutputIndex (d := prepared p s encoding) (P := P) left) (rawOutput (d := prepared p s encoding) (P := P) left) test leftSupport)
    (s.assemble (rawOutputIndex (d := prepared p s encoding) (P := P) right) (rawOutput (d := prepared p s encoding) (P := P) right) test rightSupport)
  sameDomain : OriginalSameDomain
    (s.assemble (rawOutputIndex (d := prepared p s encoding) (P := P) left) (rawOutput (d := prepared p s encoding) (P := P) left) test leftSupport)
    (s.assemble (rawOutputIndex (d := prepared p s encoding) (P := P) right) (rawOutput (d := prepared p s encoding) (P := P) right) test rightSupport)
  leftEntry : ApplicationEntry p (rawOutputIndex (d := prepared p s encoding) (P := P) left) (rawOutput (d := prepared p s encoding) (P := P) left) role leftQuery
  rightEntry : ApplicationEntry p (rawOutputIndex (d := prepared p s encoding) (P := P) right) (rawOutput (d := prepared p s encoding) (P := P) right) role rightQuery

variable {P} {left right : RawApplication P}

def originalProbe (c : OriginalComparison p s encoding P left right) : OriginalProbe y :=
  ⟨c.test,s.assemble _ _ c.test c.leftSupport,s.assemble _ _ c.test c.rightSupport,c.gauge,c.sameDomain⟩

def actualLeftObservation (c : OriginalComparison p s encoding P left right) :=
  y.boundaryFamily.read y.target (d0.assemble c.test (originalProbe p s encoding c).left) c.role c.beta

def actualRightObservation (c : OriginalComparison p s encoding P left right) :=
  y.boundaryFamily.read y.target (d0.assemble c.test (originalProbe p s encoding c).right) c.role c.beta

/-- This witness is tied to ACTUAL computed source observations. It is not a
new equality between distinct local answer carriers or a coarser quotient. -/
def JointWitness (c : OriginalComparison p s encoding P left right)
    (l : p.RawAnswer c.role c.leftQuery) (r : p.RawAnswer c.role c.rightQuery) : Prop :=
  (y.boundaryFamily.answerEq y.target c.role c.beta).r
    (actualLeftObservation p s encoding c) (actualRightObservation p s encoding c) ∧
  (p.answerEq c.role c.leftQuery).r (c.leftEncode (actualLeftObservation p s encoding c)) l ∧
  (p.answerEq c.role c.rightQuery).r (c.rightEncode (actualRightObservation p s encoding c)) r

theorem original_source_joint_witness
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble)
    (c : OriginalComparison p s encoding P left right) :
    JointWitness p s encoding c
      (originalRead p (constructedOutput p s encoding) (rawOutputIndex (d := prepared p s encoding) (P := P) left) (rawOutput (d := prepared p s encoding) (P := P) left) c.role c.leftQuery)
      (originalRead p (constructedOutput p s encoding) (rawOutputIndex (d := prepared p s encoding) (P := P) right) (rawOutput (d := prepared p s encoding) (P := P) right) c.role c.rightQuery) := by
  refine ⟨physicalAdmission (originalProbe p s encoding c) c.role c.beta,?_,?_⟩
  · change (p.answerEq c.role c.leftQuery).r _ (observe p s (encoding.frame _ _ c.role c.leftQuery))
    rw [c.leftFrame]
    exact (p.answerEq c.role c.leftQuery).refl _
  · change (p.answerEq c.role c.rightQuery).r _ (observe p s (encoding.frame _ _ c.role c.rightQuery))
    rw [c.rightFrame]
    exact (p.answerEq c.role c.rightQuery).refl _

/-- E-only original A5 partial-domain records of the whole residual inventory,
fixed before native requests or their outcomes. The added receipt is precisely
original frame/gauge/same-domain/call data, not native compatibility. -/
def OriginalA5Records
    {rr : OriginalRefinementData (prepared p s encoding).reduction (prepared p s encoding).schema}
    {x : ResidualImage (prepared p s encoding).reduction} {hx : rr.Retained x}
    {K : InventorySchema P rr x hx} (z : OriginalInventory K) :=
  Σ w : Active z, OriginalComparison p s encoding P (z.left w.1 w.2) (z.right w.1 w.2)

section Native
variable {Z : Type} {F : OriginalResidualCarriers (prepared p s encoding) Z}
  (V : OriginalFullV (prepared p s encoding) Z F)
  (J : OriginalSourceRelations p)
  (a : OriginalModuleInputs (source (prepared p s encoding)))
  (sectors : a.SectorLedger) (product : a.ProductStatus sectors) (coupled : a.CoupledLedger sectors)
  {A : {A : a.Algebra // a.algebraQualified A}} {baseline : a.DefBase}

abbrev canonicalInputs := AASC.SMA4Retention.sourceInputs p (constructedOutput p s encoding) J a sectors product coupled

abbrev canonicalCoreInputs := AASC.SMA4Retention.sourceCore p (constructedOutput p s encoding) J a sectors product coupled V A baseline

variable (n : NativeProgramme (V := V) (a := canonicalInputs p s encoding J a sectors product coupled)
  (c := canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)) P)
  (laws : RawClosure P)

theorem actual_native_joint_witness
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble)
    {wl wr : P.Witness} (l : SourceRequest (nativeView n wl)) (r : SourceRequest (nativeView n wr))
    (c : OriginalComparison p s encoding P (forgetRequest n l) (forgetRequest n r))
    (nl : NativeLift l) (nr : NativeLift r) :
    JointWitness p s encoding c (nativeReply l nl c.role c.leftQuery) (nativeReply r nr c.role c.rightQuery) := by
  obtain ⟨global,leftSource,rightSource⟩ := original_source_joint_witness p s encoding physicalAdmission c
  have leftNative := lattice_operation_action_square l nl c.role c.leftQuery
  have rightNative := lattice_operation_action_square r nr c.role c.rightQuery
  exact ⟨global,(p.answerEq c.role c.leftQuery).trans leftSource leftNative,
    (p.answerEq c.role c.rightQuery).trans rightSource rightNative⟩

def JointCoordinateWitness (c : OriginalComparison p s encoding P left right)
    (l : Quotient (p.answerEq c.role c.leftQuery)) (r : Quotient (p.answerEq c.role c.rightQuery)) : Prop :=
  (y.boundaryFamily.answerEq y.target c.role c.beta).r
    (actualLeftObservation p s encoding c) (actualRightObservation p s encoding c) ∧
  Quotient.mk (p.answerEq c.role c.leftQuery) (c.leftEncode (actualLeftObservation p s encoding c)) = l ∧
  Quotient.mk (p.answerEq c.role c.rightQuery) (c.rightEncode (actualRightObservation p s encoding c)) = r

variable {g : OriginalQualifications (modules V (canonicalInputs p s encoding J a sectors product coupled))}
  {rest : OriginalChargeRest (modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite}
  {ratio : SourceRatioProgramme (core V (canonicalInputs p s encoding J a sectors product coupled)
    (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)))}
  (q : OriginalSourceQualification g (latticeRest (nativeSource n laws) rest) ratio)

theorem same_source_point_joint_coordinate_witness
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble)
    {wl wr : P.Witness} (l : SourceRequest (nativeView n wl)) (r : SourceRequest (nativeView n wr))
    (c : OriginalComparison p s encoding P (forgetRequest n l) (forgetRequest n r))
    (nl : NativeLift l) (nr : NativeLift r) :
    JointCoordinateWitness p s encoding c
      ((projectCharge (receivePoint q)).C.Q.read
        ((projectCharge (receivePoint q)).C.Q.Q
          (responseChargeClass (receivePoint q) (sourceResultUse (nativeSource n laws) q wl l).source.response))
        c.role c.leftQuery)
      ((projectCharge (receivePoint q)).C.Q.read
        ((projectCharge (receivePoint q)).C.Q.Q
          (responseChargeClass (receivePoint q) (sourceResultUse (nativeSource n laws) q wr r).source.response))
        c.role c.rightQuery) := by
  obtain ⟨global,hl,hr⟩ := actual_native_joint_witness p s encoding V J a sectors product coupled n
    physicalAdmission l r c nl nr
  exact ⟨global,(Quotient.sound hl).trans
      (output_member_coordinate_is_actual_native_readout (nativeSource n laws) wl l nl
        (projectCharge (receivePoint q)).C.Q c.role c.leftQuery).symm,
    (Quotient.sound hr).trans
      (output_member_coordinate_is_actual_native_readout (nativeSource n laws) wr r nr
        (projectCharge (receivePoint q)).C.Q c.role c.rightQuery).symm⟩

end Native

section OriginalRecords
variable {Z : Type} {ratioP : OriginalProgramme (prepared p s encoding)}
  {S : OriginalRedChSignature (prepared p s encoding) ratioP}
  {L : SchemaFamily P} {other : OtherResidualCarriers (prepared p s encoding) Z}
  (V : OriginalFullV (prepared p s encoding) Z (sourceCarriers (extendedSignature S P L) other))
  (J : OriginalSourceRelations p)
  (a : OriginalModuleInputs (source (prepared p s encoding)))
  (sectors : a.SectorLedger) (product : a.ProductStatus sectors) (coupled : a.CoupledLedger sectors)
  {A : {A : a.Algebra // a.algebraQualified A}} {baseline : a.DefBase}
  (n : NativeProgramme (V := V) (a := canonicalInputs p s encoding J a sectors product coupled)
    (c := canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)) P)
  (laws : RawClosure P)
  {g : OriginalQualifications (modules V (canonicalInputs p s encoding J a sectors product coupled))}
  {rest : OriginalChargeRest (modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite}
  {ratio : SourceRatioProgramme (core V (canonicalInputs p s encoding J a sectors product coupled)
    (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)))}
  (q : OriginalSourceQualification g (latticeRest (nativeSource n laws) rest) ratio)

/-- Original A5 partial-domain data on THIS whole residual record and its exact
raw application pair. It is raw source/gauge/frame/call data, not the desired
native comparison. Other residual records remain in the entire fullV inventory.
No assertion that arbitrary such data populate the original required family. -/
abbrev OriginalA5RecordDomain (t : ActualPair n laws q) :=
  OriginalComparison p s encoding P (forgetRequest n t.left) (forgetRequest n t.right)

structure RecordQuestion where
  original : ActualPair n laws q
  domain : OriginalA5RecordDomain p s encoding V J a sectors product coupled n laws q original
  leftLift : NativeLift original.left
  rightLift : NativeLift original.right

/-- Receive EVERY original active record with its original A5-domain data and
actual native applications. Entire Type-valued source/domain receipts remain;
no outcome-dependent subset or native-domain selector is constructed. -/
def receiveOriginalRecord (w : Active (qualifiedInventory n laws q))
    (domain : OriginalComparison p s encoding P
      ((qualifiedInventory n laws q).left w.1 w.2) ((qualifiedInventory n laws q).right w.1 w.2))
    (nl : NativeLift (receiveRequest n ((qualifiedInventory n laws q).left w.1 w.2)))
    (nr : NativeLift (receiveRequest n ((qualifiedInventory n laws q).right w.1 w.2))) :
    RecordQuestion p s encoding V J a sectors product coupled n laws q where
  original := receiveOriginalPair n laws q w
  domain := by
    have hl := raw_application_receiving_retains_entire_domain n ((qualifiedInventory n laws q).left w.1 w.2)
    have hr := raw_application_receiving_retains_entire_domain n ((qualifiedInventory n laws q).right w.1 w.2)
    exact Eq.mpr ((congrArg (fun l => OriginalComparison p s encoding P l
      (forgetRequest n (receiveRequest n ((qualifiedInventory n laws q).right w.1 w.2)))) hl).trans
      (congrArg (fun r => OriginalComparison p s encoding P
        ((qualifiedInventory n laws q).left w.1 w.2) r) hr)) domain
  leftLift := nl
  rightLift := nr

theorem every_original_admitted_record_retains_its_entire_test
    (w : Active (qualifiedInventory n laws q))
    (domain : OriginalComparison p s encoding P
      ((qualifiedInventory n laws q).left w.1 w.2) ((qualifiedInventory n laws q).right w.1 w.2))
    (nl : NativeLift (receiveRequest n ((qualifiedInventory n laws q).left w.1 w.2)))
    (nr : NativeLift (receiveRequest n ((qualifiedInventory n laws q).right w.1 w.2))) :
    (receiveOriginalRecord p s encoding V J a sectors product coupled n laws q w domain nl nr).original.test.val = w := rfl

def recordReadout (physicalAdmission : OriginalAssemblyStanding y d0.assemble)
    (u : RecordQuestion p s encoding V J a sectors product coupled n laws q) :=
  (u,(receivePoint q).parent.val.V,actualPairOriginalComparison n laws q u.original,
    nativeOutput u.original.left u.leftLift,nativeOutput u.original.right u.rightLift,
    nativeReply u.original.left u.leftLift u.domain.role u.domain.leftQuery,
    nativeReply u.original.right u.rightLift u.domain.role u.domain.rightQuery,
    actualLeftObservation p s encoding u.domain,actualRightObservation p s encoding u.domain,
    normalizedLeft (receivePoint q).parent.val.V u.original.test.val,
    normalizedRight (receivePoint q).parent.val.V u.original.test.val,
    PLift.up (same_source_point_joint_coordinate_witness p s encoding V J a sectors product coupled n laws q
      physicalAdmission u.original.left u.original.right u.domain u.leftLift u.rightLift))

theorem original_record_readout_retains_same_full_RedCh
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble)
    (u : RecordQuestion p s encoding V J a sectors product coupled n laws q) :
    (recordReadout p s encoding V J a sectors product coupled n laws q physicalAdmission u).2.1 =
      (receivePoint q).parent.val.V := rfl

theorem original_record_readout_retains_original_complete_test
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble)
    (u : RecordQuestion p s encoding V J a sectors product coupled n laws q) :
    (recordReadout p s encoding V J a sectors product coupled n laws q physicalAdmission u).1.original.test.val =
      u.original.test.val := rfl

theorem original_record_normalization_uses_same_residual_source
    (u : RecordQuestion p s encoding V J a sectors product coupled n laws q) :
    normalizedLeft (receivePoint q).parent.val.V u.original.test.val =
      rawLeft (qualifiedInventory n laws q) u.original.test.val ∧
    normalizedRight (receivePoint q).parent.val.V u.original.test.val =
      rawRight (qualifiedInventory n laws q) u.original.test.val :=
  ⟨normalized_left_is_original_raw_reply (receivePoint q).parent.val.V u.original.test.val,
    normalized_right_is_original_raw_reply (receivePoint q).parent.val.V u.original.test.val⟩

/-- Every original admitted-domain record has an actual native performance.
Only existence is derived: no domain/outcome selector or all-source occupancy. -/
theorem every_original_A5_record_has_native_performance
    (w : OriginalA5Records p s encoding (qualifiedInventory n laws q)) :
    ∃ u : RecordQuestion p s encoding V J a sectors product coupled n laws q,
      u.original.test.val = w.1 := by
  obtain ⟨nl⟩ := every_original_lattice_request_has_native_lift
    (receiveRequest n ((qualifiedInventory n laws q).left w.1.1 w.1.2))
  obtain ⟨nr⟩ := every_original_lattice_request_has_native_lift
    (receiveRequest n ((qualifiedInventory n laws q).right w.1.1 w.1.2))
  exact ⟨receiveOriginalRecord p s encoding V J a sectors product coupled n laws q w.1 w.2 nl nr,rfl⟩

/-- The actual point-coordinate comparison, keeping both local answer carriers
and fixed source observations. This is a defined conclusion, never an input. -/
def RecordCompatible (u : RecordQuestion p s encoding V J a sectors product coupled n laws q) : Prop :=
  JointCoordinateWitness p s encoding u.domain
    ((projectCharge (receivePoint q)).C.Q.read
      ((projectCharge (receivePoint q)).C.Q.Q
        (responseChargeClass (receivePoint q)
          (sourceResultUse (nativeSource n laws) q u.original.leftOrigin u.original.left).source.response))
      u.domain.role u.domain.leftQuery)
    ((projectCharge (receivePoint q)).C.Q.read
      ((projectCharge (receivePoint q)).C.Q.Q
        (responseChargeClass (receivePoint q)
          (sourceResultUse (nativeSource n laws) q u.original.rightOrigin u.original.right).source.response))
      u.domain.role u.domain.rightQuery)

theorem every_original_A5_record_has_compatible_performance
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble)
    (w : OriginalA5Records p s encoding (qualifiedInventory n laws q)) :
    ∃ u : RecordQuestion p s encoding V J a sectors product coupled n laws q,
      u.original.test.val = w.1 ∧ RecordCompatible p s encoding V J a sectors product coupled n laws q u := by
  obtain ⟨u,retained⟩ := every_original_A5_record_has_native_performance p s encoding V J a sectors product coupled n laws q w
  exact ⟨u,retained,same_source_point_joint_coordinate_witness p s encoding V J a sectors product coupled n laws q
    physicalAdmission u.original.left u.original.right u.domain u.leftLift u.rightLift⟩

end OriginalRecords
end AASC.SMLatticeComparison

