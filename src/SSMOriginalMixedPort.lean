import SSMOriginalSequentialContext

/-! CSP-S Lem2.2/Prop2.3, CSP-R Lem3.4: a source-defined pointed/shared recipe.
Original partial operators, their whole joint admission, output quotients and a
licensed presentation receipt are inputs. No algebraic identity licenses them.
All application witnesses are kept; Domain may be Type-valued, so no selected
functional lift or totalization of a relational mechanism is asserted.
The native specialization uses the SAME actual NativeRep output/alpha and ONE
transported operand at both incidences. Scalar output sorts stay scalar sorts.
This constructs a re-presentation recipe, not an identification with an
independently supplied primed physical primitive, full tensor/duality structure,
full mixed target, relative quotient congruence, RedRep, Mraw or Stage5A. -/
namespace AASC.SMOriginalMixedPort
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMOperationDiagnostics
  AASC.SMOriginalSequentialContext
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The source's partial mechanism, retaining every original application receipt. -/
structure PartialMechanism (A B : Type) where
  Domain : A → Type
  output : (a : A) → Domain a → B

def composeMechanisms {A B C : Type} (f : PartialMechanism A B) (g : PartialMechanism B C) :
    PartialMechanism A C where
  Domain := fun a => Σ d : f.Domain a, g.Domain (f.output a d)
  output := fun a d => g.output (f.output a d.1) d.2

def coordinateDomain {A A' : Type} (D : A → Type) (u : A ≃ A') (a' : A') :=
  Σ a : A, D a × PLift (u a = a')

def changeInput {A A' B : Type} (f : PartialMechanism A B) (u : A ≃ A') :
    PartialMechanism A' B where
  Domain := coordinateDomain f.Domain u
  output := fun _ d => f.output d.1 d.2.1

def changeOutput {A B B' : Type} (f : PartialMechanism A B) (u : B ≃ B') :
    PartialMechanism A B' where
  Domain := f.Domain
  output := fun a d => u (f.output a d)

def changeEndomorphism {A A' : Type} (f : PartialMechanism A A) (u : A ≃ A') :
    PartialMechanism A' A' := changeOutput (changeInput f u) u

theorem coordinate_domain_reflects_original {A A' : Type} (D : A → Type)
    (u : A ≃ A') (a' : A') :
    Nonempty (coordinateDomain D u a') ↔ Nonempty (D (u.symm a')) := by
  constructor
  · rintro ⟨⟨a,d,h⟩⟩
    have old : a = u.symm a' :=
      (u.symm_apply_apply a).symm.trans (congrArg u.symm h.down)
    exact ⟨old ▸ d⟩
  · rintro ⟨d⟩
    exact ⟨⟨u.symm a',d,⟨u.apply_symm_apply a'⟩⟩⟩

def coordinateDomainEquivAtImage {A A' : Type} (D : A → Type) (u : A ≃ A') (a : A) :
    D a ≃ coordinateDomain D u (u a) where
  toFun := fun d => ⟨a,d,⟨rfl⟩⟩
  invFun := fun d => (u.injective d.2.2.down) ▸ d.2.1
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨x,d,⟨h⟩⟩
    have old : x = a := u.injective h
    cases old
    rfl

abbrev MechanismUse {A B : Type} (f : PartialMechanism A B) := Σ a, f.Domain a

def coordinateUseEquiv {A A' B : Type} (f : PartialMechanism A B) (u : A ≃ A') :
    MechanismUse f ≃ MechanismUse (changeInput f u) where
  toFun := fun d => ⟨u d.1,d.1,d.2,⟨rfl⟩⟩
  invFun := fun d => ⟨d.2.1,d.2.2.1⟩
  left_inv := by rintro ⟨a,d⟩; rfl
  right_inv := by
    rintro ⟨a',a,d,h⟩
    rcases h with ⟨h⟩
    cases h
    rfl

theorem coordinate_use_preserves_whole_output {A A' B : Type}
    (f : PartialMechanism A B) (u : A ≃ A') (d : MechanismUse f) :
    (changeInput f u).output ((coordinateUseEquiv f u) d).1
      ((coordinateUseEquiv f u) d).2 = f.output d.1 d.2 := rfl

theorem incoming_square {A B B' : Type} (f : PartialMechanism A B) (u : B ≃ B')
    (a : A) (d : f.Domain a) : (changeOutput f u).output a d = u (f.output a d) := rfl

theorem outgoing_square {A A' B : Type} (f : PartialMechanism A B) (u : A ≃ A')
    (a : A) (d : f.Domain a) :
    (changeInput f u).output (u a) ⟨a,d,⟨rfl⟩⟩ = f.output a d := rfl

theorem endomorphism_square {A A' : Type} (f : PartialMechanism A A) (u : A ≃ A')
    (a : A) (d : f.Domain a) :
    (changeEndomorphism f u).output (u a) ⟨a,d,⟨rfl⟩⟩ = u (f.output a d) := rfl

/-- Two actual branches ctxUse ONE intrinsic operand and an ORIGINAL joint domain.
No constructor produces the joint witness from the two marginal receipts. -/
def sharedMechanism {A B C : Type} (f : PartialMechanism A B) (g : PartialMechanism A C)
    (Joint : (a : A) → f.Domain a → g.Domain a → Type) : PartialMechanism A (B × C) where
  Domain := fun a => Σ dl : f.Domain a, Σ dr : g.Domain a, Joint a dl dr
  output := fun a d => ⟨f.output a d.1, g.output a d.2.1⟩

structure SourcePrimitive (V : Type) where
  WLeft : Type
  WRight : Type
  SLeft : Type
  SRight : Type
  leftAction : PartialMechanism V WLeft
  rightAction : PartialMechanism V WRight
  leftDetector : PartialMechanism WLeft SLeft
  rightDetector : PartialMechanism WRight SRight
  Joint : (v : V) → (composeMechanisms leftAction leftDetector).Domain v →
    (composeMechanisms rightAction rightDetector).Domain v → Type
  resultEq : Setoid (SLeft × SRight)
  Status : Type
  statusEq : Setoid Status
  StatusGraph : V → Status → Type

def coupling {V : Type} (m : SourcePrimitive V) : PartialMechanism V (m.SLeft × m.SRight) :=
  sharedMechanism (composeMechanisms m.leftAction m.leftDetector)
    (composeMechanisms m.rightAction m.rightDetector) m.Joint

theorem both_contractions_use_one_transported_operand {V V' : Type}
    (m : SourcePrimitive V) (u : V ≃ V') (v : V) (d : (coupling m).Domain v) :
    (changeInput (coupling m) u).output (u v) ⟨v,d,⟨rfl⟩⟩ =
      ⟨m.leftDetector.output (m.leftAction.output v d.1.1) d.1.2,
        m.rightDetector.output (m.rightAction.output v d.2.1.1) d.2.1.2⟩ := rfl

abbrev StatusRecord {V : Type} (m : SourcePrimitive V) := m.Status → Prop

def statusRecordEq {V : Type} (m : SourcePrimitive V) : Setoid (StatusRecord m) where
  r := fun x y => ∀ status, x status ↔ y status
  iseqv := ⟨fun _ _ => Iff.rfl, fun h s => (h s).symm, fun h g s => (h s).trans (g s)⟩

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R) (G : NativeFamily (programme p)) (rep : NativeRep G)

/-- Existing native graphs instantiate the partial-mechanism format literally. -/
def nativeMechanism (q : Request p) : PartialMechanism (SourceFrame R) (SourceFrame R) where
  Domain := fun s => Application p s q.1 q.2
  output := fun _ entry => nextFrame p entry

theorem native_mechanism_retains_original_application (q : Request p) (s : SourceFrame R) :
    (nativeMechanism p q).Domain s = Application p s q.1 q.2 := rfl

abbrev OutputCarrier := G.V rep.algebra
  (embedSite (programme p) rep.formation (resultSite rep.entry))

def outputAlpha (v : OutputCarrier p G rep) : Type :=
  G.alpha rep.algebra (embedSite (programme p) rep.formation (resultSite rep.entry))
    rep.entry.result.response v

variable (m : SourcePrimitive (OutputCarrier p G rep)) {V' : Type}
  (u : OutputCarrier p G rep ≃ V')

/-- Original joint application domain, including both partial branches and the
independent joint-admission witness; it is not a request-success classifier. -/
abbrev NativeDomain := (coupling m).Domain rep.outputRealized

-- The source's ORIGINAL per-pointed-record presentation-admission family is
-- received independently of coupling application availability. No arbitrary
-- Type family is thereby certified to be physical authority.
variable (admission : SourcePrimitive (OutputCarrier p G rep) → (OutputCarrier p G rep ≃ V') → Type)

abbrev LicensedNativeUse := NativeDomain p G rep m × admission m u

structure PointedNativeChart where
  license : admission m u
  coordinate : V'
  realizes : u rep.outputRealized = coordinate

def chartOfLicense (license : admission m u) : PointedNativeChart p G rep m u admission :=
  ⟨license,u rep.outputRealized,rfl⟩

/-- One original source is re-presented; no coupling application is created. -/
def sourceChartEquiv : admission m u ≃ PointedNativeChart p G rep m u admission where
  toFun := chartOfLicense p G rep m u admission
  invFun := fun chart => chart.license
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨license,coordinate,realizes⟩
    cases realizes
    rfl

structure AdmittedPointedUse where
  chart : PointedNativeChart p G rep m u admission
  originalDomain : NativeDomain p G rep m

def chartApplicationEquiv : LicensedNativeUse p G rep m u admission ≃
    AdmittedPointedUse p G rep m u admission where
  toFun := fun original => ⟨chartOfLicense p G rep m u admission original.2, original.1⟩
  invFun := fun ctxUse => ⟨ctxUse.originalDomain,ctxUse.chart.license⟩
  left_inv := by rintro ⟨d,license⟩; rfl
  right_inv := by
    rintro ⟨⟨license,coordinate,realizes⟩,d⟩
    cases realizes
    rfl

def chartDomainEquiv (chart : PointedNativeChart p G rep m u admission) :
    NativeDomain p G rep m ≃ (changeInput (coupling m) u).Domain chart.coordinate := by
  rcases chart with ⟨license,coordinate,realizes⟩
  cases realizes
  exact coordinateDomainEquivAtImage (coupling m).Domain u rep.outputRealized

theorem chart_application_availability_is_original
    (chart : PointedNativeChart p G rep m u admission) :
    Nonempty ((changeInput (coupling m) u).Domain chart.coordinate) ↔
      Nonempty (NativeDomain p G rep m) := by
  constructor
  · rintro ⟨d⟩
    exact ⟨(chartDomainEquiv p G rep m u admission chart).symm d⟩
  · rintro ⟨d⟩
    exact ⟨(chartDomainEquiv p G rep m u admission chart) d⟩

def chartApplication (ctxUse : AdmittedPointedUse p G rep m u admission) :
    (changeInput (coupling m) u).Domain ctxUse.chart.coordinate :=
  ⟨rep.outputRealized,ctxUse.originalDomain,⟨ctxUse.chart.realizes⟩⟩

def chartPair (ctxUse : AdmittedPointedUse p G rep m u admission) : m.SLeft × m.SRight :=
  (changeInput (coupling m) u).output ctxUse.chart.coordinate
    (chartApplication p G rep m u admission ctxUse)

theorem native_chart_pair_is_original_shared_application
    (ctxUse : AdmittedPointedUse p G rep m u admission) :
    chartPair p G rep m u admission ctxUse =
      (coupling m).output rep.outputRealized ctxUse.originalDomain := rfl

def retainedNativeAlpha (chart : PointedNativeChart p G rep m u admission) :
    coordinateDomain (outputAlpha p G rep) u chart.coordinate :=
  ⟨rep.outputRealized,rep.outputRealization,⟨chart.realizes⟩⟩

theorem native_alpha_image_reflects_original_witness (coordinate : V') :
    Nonempty (coordinateDomain (outputAlpha p G rep) u coordinate) ↔
      Nonempty (outputAlpha p G rep (u.symm coordinate)) :=
  coordinate_domain_reflects_original (outputAlpha p G rep) u coordinate

def nativeStatusEquiv (chart : PointedNativeChart p G rep m u admission) (status : m.Status) :
    m.StatusGraph rep.outputRealized status ≃
      coordinateDomain (fun v => m.StatusGraph v status) u chart.coordinate := by
  rcases chart with ⟨license,coordinate,realizes⟩
  cases realizes
  exact coordinateDomainEquivAtImage (fun v => m.StatusGraph v status) u rep.outputRealized


def sourceStatusRead : StatusRecord m := fun status =>
  Nonempty (Σ actual : m.Status, m.StatusGraph rep.outputRealized actual ×
    PLift (m.statusEq.r actual status))

def chartStatusRead (chart : PointedNativeChart p G rep m u admission) : StatusRecord m :=
  fun status => Nonempty (Σ actual : m.Status,
    coordinateDomain (fun v => m.StatusGraph v actual) u chart.coordinate ×
      PLift (m.statusEq.r actual status))

theorem chart_status_support_is_original (chart : PointedNativeChart p G rep m u admission)
    (status : m.Status) :
    chartStatusRead p G rep m u admission chart status ↔ sourceStatusRead p G rep m status := by
  constructor
  · rintro ⟨⟨actual,domain,related⟩⟩
    exact ⟨⟨actual,(nativeStatusEquiv p G rep m u admission chart actual).symm domain,related⟩⟩
  · rintro ⟨⟨actual,domain,related⟩⟩
    exact ⟨⟨actual,(nativeStatusEquiv p G rep m u admission chart actual) domain,related⟩⟩

def sourceCouplingPort : AASC.SMWholeResidualClass.Port (LicensedNativeUse p G rep m u admission) where
  Probe := Unit
  Answer := fun _ => m.SLeft × m.SRight
  answerEq := fun _ => m.resultEq
  read := fun original _ => (coupling m).output rep.outputRealized original.1

def chartCouplingPort : AASC.SMWholeResidualClass.Port (AdmittedPointedUse p G rep m u admission) where
  Probe := Unit
  Answer := fun _ => m.SLeft × m.SRight
  answerEq := fun _ => m.resultEq
  read := fun ctxUse _ => chartPair p G rep m u admission ctxUse

theorem chart_reply_is_same_original_joint_reply
    (ctxUse : AdmittedPointedUse p G rep m u admission) :
    (chartCouplingPort p G rep m u admission).reply ctxUse () =
      (sourceCouplingPort p G rep m u admission).reply
        ((chartApplicationEquiv p G rep m u admission).symm ctxUse) () := rfl

def sourceStatusPort : AASC.SMWholeResidualClass.Port (admission m u) where
  Probe := Unit
  Answer := fun _ => StatusRecord m
  answerEq := fun _ => statusRecordEq m
  read := fun _ _ => sourceStatusRead p G rep m

def chartStatusPort : AASC.SMWholeResidualClass.Port (PointedNativeChart p G rep m u admission) where
  Probe := Unit
  Answer := fun _ => StatusRecord m
  answerEq := fun _ => statusRecordEq m
  read := fun chart _ => chartStatusRead p G rep m u admission chart

theorem chart_status_reply_is_same_original_diagnostic
    (chart : PointedNativeChart p G rep m u admission) :
    (chartStatusPort p G rep m u admission).reply chart () =
      (sourceStatusPort p G rep m u admission).reply chart.license () :=
  Quotient.sound (chart_status_support_is_original p G rep m u admission chart)

theorem original_joint_domain_and_license_are_retained
    (original : LicensedNativeUse p G rep m u admission) :
    (chartApplicationEquiv p G rep m u admission).symm
      ((chartApplicationEquiv p G rep m u admission) original) = original :=
  (chartApplicationEquiv p G rep m u admission).left_inv original

end AASC.SMOriginalMixedPort
