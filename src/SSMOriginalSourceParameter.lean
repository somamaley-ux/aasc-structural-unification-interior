import SSMOriginalVacuumSupport

/-! Original source-frame/representative parameter receiving, beyond units.
Actual changed frames carry original local gauge and same-domain/load receipts;
the unchanged branch needs neither a baseline nor a gauge-existence premise.
All source AD, partial calls/results/extractions and failed statuses remain.
Changed source observation, whole encoding fidelity and charge quotient maps
are CONSTRUCTED. No finished agreement, skin or qualification transfer is input.
This is the source-test/representative part of Kparam, not full Knorm/Kparam,
physical coupling/RG invariance, general Mraw descent or SR4/root admission. -/
namespace AASC.SMSourceParameter
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMAbelianAction
  AASC.SMAuthoritativeRatio AASC.SMResidualRatio AASC.SMLatticeComparison
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {d : OriginalPreparation y} {R : ResponseGraphs d.particles}
  (p : Programme R d.formation) (s : OriginalStateFormation (d0 := d) R)
  (encoding : OriginalEncoding p s)

/-- The actual replacement support of the SAME source state and finite test.
Gauge and load are the original primitive553 predicates, not native readback.
No desired output equation, old/new class equivalence or new result is a field. -/
structure ChangedFrame (i : ParticleIndex d.particles d.formation)
    (e : NativeE R i) (r : LedgerRole) (a : p.AD r) where
  support : s.Supports i e (encoding.frame i e r a).test
  gauge : OriginalGaugeFamily (frameAssembly p s (encoding.frame i e r a))
    (s.assemble i e (encoding.frame i e r a).test support)
  sameDomain : OriginalSameDomain (frameAssembly p s (encoding.frame i e r a))
    (s.assemble i e (encoding.frame i e r a).test support)

/-- Optional on each ORIGINAL frame: no change preserves even failed/inactive
frames directly. The source family is fixed before observation/qualification. -/
abbrev Parameter := (i : ParticleIndex d.particles d.formation) → (e : NativeE R i) →
  (r : LedgerRole) → (a : p.AD r) → Option (ChangedFrame p s encoding i e r a)

def identityParameter : Parameter p s encoding := fun _ _ _ _ => none

def support (theta : Parameter p s encoding)
    (i : ParticleIndex d.particles d.formation) (e : NativeE R i)
    (r : LedgerRole) (a : p.AD r) : s.Supports i e (encoding.frame i e r a).test :=
  match theta i e r a with
  | none => (encoding.frame i e r a).support
  | some change => change.support

def parameterFrame (theta : Parameter p s encoding)
    (i : ParticleIndex d.particles d.formation) (e : NativeE R i)
    (r : LedgerRole) (a : p.AD r) : FrameCode p s i e r a where
  test := (encoding.frame i e r a).test
  support := support p s encoding theta i e r a
  beta := (encoding.frame i e r a).beta
  encode := (encoding.frame i e r a).encode
  respects := (encoding.frame i e r a).respects

def changedProbe {i : ParticleIndex d.particles d.formation} {e : NativeE R i}
    {r : LedgerRole} {a : p.AD r} (change : ChangedFrame p s encoding i e r a) :
    OriginalProbe y :=
  ⟨(encoding.frame i e r a).test,frameAssembly p s (encoding.frame i e r a),
    s.assemble i e (encoding.frame i e r a).test change.support,change.gauge,change.sameDomain⟩

variable (physicalAdmission : OriginalAssemblyStanding y d.assemble)
include physicalAdmission

theorem actual_parameter_observation_is_original_source_equivalent
    (theta : Parameter p s encoding)
    (i : ParticleIndex d.particles d.formation) (e : NativeE R i)
    (r : LedgerRole) (a : p.AD r) :
    (p.answerEq r a).r (observe p s (encoding.frame i e r a))
      (observe p s (parameterFrame p s encoding theta i e r a)) := by
  cases h : theta i e r a with
  | none =>
    change (p.answerEq r a).r _ ((encoding.frame i e r a).encode
      (y.boundaryFamily.read y.target
        (d.assemble (encoding.frame i e r a).test
          (s.assemble i e (encoding.frame i e r a).test (support p s encoding theta i e r a)))
        r (encoding.frame i e r a).beta))
    simp only [support,h]
    exact (p.answerEq r a).refl _
  | some change =>
    have original := (source_normalized_neutral_iff_original
      (y.boundaryFamily.answerEq y.target) (y.boundaryFamily.read y.target)
      d.assemble (interpretedOriginalProbe (changedProbe p s encoding change))).mp
        (bound_original_A5_neutrality y d.assemble physicalAdmission (changedProbe p s encoding change))
    have atBeta := original r (encoding.frame i e r a).beta
    change (y.boundaryFamily.answerEq y.target r (encoding.frame i e r a).beta).r
      (frameObservation p s (encoding.frame i e r a))
      (y.boundaryFamily.read y.target
        (d.assemble (encoding.frame i e r a).test
          (s.assemble i e (encoding.frame i e r a).test change.support))
        r (encoding.frame i e r a).beta) at atBeta
    have encoded := (encoding.frame i e r a).respects _ _ atBeta
    change (p.answerEq r a).r _ ((encoding.frame i e r a).encode
      (y.boundaryFamily.read y.target
        (d.assemble (encoding.frame i e r a).test
          (s.assemble i e (encoding.frame i e r a).test (support p s encoding theta i e r a)))
        r (encoding.frame i e r a).beta))
    simpa only [support,h] using encoded

/-- Build full ORIGINAL graph fidelity from the computed answer relation.
The partial action and status graphs are unchanged, never selected or filled. -/
def parameterEncoding (theta : Parameter p s encoding) : OriginalEncoding p s where
  frame := parameterFrame p s encoding theta
  boundaryFidelity := fun i e r a b =>
    ((p.boundarySupportStable r a _ _
      (actual_parameter_observation_is_original_source_equivalent p s encoding physicalAdmission theta i e r a) b).symm).trans
      (encoding.boundaryFidelity i e r a b)
  statusFidelity := fun i e r a b =>
    ((p.statusSupportStable r a _ _
      (actual_parameter_observation_is_original_source_equivalent p s encoding physicalAdmission theta i e r a) b).symm).trans
      (encoding.statusFidelity i e r a b)

abbrev output (theta : Parameter p s encoding) :=
  constructedOutput p s (parameterEncoding p s encoding physicalAdmission theta)

theorem every_original_answer_survives_actual_source_parameter
    (theta : Parameter p s encoding)
    (i : ParticleIndex d.particles d.formation) (e : NativeE R i)
    (r : LedgerRole) (a : p.AD r) :
    (p.answerEq r a).r (originalRead p (constructedOutput p s encoding) i e r a)
      (originalRead p (output p s encoding physicalAdmission theta) i e r a) :=
  actual_parameter_observation_is_original_source_equivalent p s encoding physicalAdmission theta i e r a

theorem full_original_boundary_and_status_support_are_preserved
    (theta : Parameter p s encoding)
    (i : ParticleIndex d.particles d.formation) (e : NativeE R i)
    (r : LedgerRole) (a : p.AD r) :
    (∀ b, p.supportsBoundary r a (originalRead p (output p s encoding physicalAdmission theta) i e r a) b ↔
      p.supportsBoundary r a (originalRead p (constructedOutput p s encoding) i e r a) b) ∧
    (∀ b, p.supportsStatus r a (originalRead p (output p s encoding physicalAdmission theta) i e r a) b ↔
      p.supportsStatus r a (originalRead p (constructedOutput p s encoding) i e r a) b) :=
  ⟨fun b => (p.boundarySupportStable r a _ _
      (every_original_answer_survives_actual_source_parameter p s encoding physicalAdmission theta i e r a) b).symm,
    fun b => (p.statusSupportStable r a _ _
      (every_original_answer_survives_actual_source_parameter p s encoding physicalAdmission theta i e r a) b).symm⟩

theorem source_parameter_preserves_entire_original_witness_equivalence
    (theta : Parameter p s encoding) (x z : RawResponse (f := d.formation) R) :
    sourceWitnessEq p (output p s encoding physicalAdmission theta) x z ↔
      sourceWitnessEq p (constructedOutput p s encoding) x z := by
  constructor
  · intro h r a
    exact (p.answerEq r a).trans
      (every_original_answer_survives_actual_source_parameter p s encoding physicalAdmission theta x.1 x.2 r a)
      ((p.answerEq r a).trans (h r a)
        ((p.answerEq r a).symm
          (every_original_answer_survives_actual_source_parameter p s encoding physicalAdmission theta z.1 z.2 r a)))
  · intro h r a
    exact (p.answerEq r a).trans
      ((p.answerEq r a).symm
        (every_original_answer_survives_actual_source_parameter p s encoding physicalAdmission theta x.1 x.2 r a))
      ((p.answerEq r a).trans (h r a)
        (every_original_answer_survives_actual_source_parameter p s encoding physicalAdmission theta z.1 z.2 r a))

abbrev OriginalClass := ChargeClass (responseSource p (constructedOutput p s encoding)).chargeSite
abbrev ParameterClass (theta : Parameter p s encoding) :=
  ChargeClass (responseSource p (output p s encoding physicalAdmission theta)).chargeSite

def toParameter (theta : Parameter p s encoding) :
    OriginalClass p s encoding → ParameterClass p s encoding physicalAdmission theta :=
  Quotient.lift (sourceCharge p (output p s encoding physicalAdmission theta)) (by
    intro x z h
    apply (native_charge_equality_iff_original_full_AD p (output p s encoding physicalAdmission theta) x z).mpr
    apply (source_parameter_preserves_entire_original_witness_equivalence p s encoding physicalAdmission theta x z).mpr
    exact (native_charge_equality_iff_original_full_AD p (constructedOutput p s encoding) x z).mp
      (show sourceCharge p (constructedOutput p s encoding) x = sourceCharge p (constructedOutput p s encoding) z from Quotient.sound h))

def fromParameter (theta : Parameter p s encoding) :
    ParameterClass p s encoding physicalAdmission theta → OriginalClass p s encoding :=
  Quotient.lift (sourceCharge p (constructedOutput p s encoding)) (by
    intro x z h
    apply (native_charge_equality_iff_original_full_AD p (constructedOutput p s encoding) x z).mpr
    apply (source_parameter_preserves_entire_original_witness_equivalence p s encoding physicalAdmission theta x z).mp
    exact (native_charge_equality_iff_original_full_AD p (output p s encoding physicalAdmission theta) x z).mp
      (show sourceCharge p (output p s encoding physicalAdmission theta) x = sourceCharge p (output p s encoding physicalAdmission theta) z from Quotient.sound h))

theorem original_charge_round_trip (theta : Parameter p s encoding) (x : OriginalClass p s encoding) :
    fromParameter p s encoding physicalAdmission theta (toParameter p s encoding physicalAdmission theta x) = x := by
  refine Quotient.inductionOn x ?_
  intro x
  rfl

theorem parameter_charge_round_trip (theta : Parameter p s encoding)
    (x : ParameterClass p s encoding physicalAdmission theta) :
    toParameter p s encoding physicalAdmission theta (fromParameter p s encoding physicalAdmission theta x) = x := by
  refine Quotient.inductionOn x ?_
  intro x
  rfl

def chargeEquiv (theta : Parameter p s encoding) :
    OriginalClass p s encoding ≃ ParameterClass p s encoding physicalAdmission theta where
  toFun := toParameter p s encoding physicalAdmission theta
  invFun := fromParameter p s encoding physicalAdmission theta
  left_inv := original_charge_round_trip p s encoding physicalAdmission theta
  right_inv := parameter_charge_round_trip p s encoding physicalAdmission theta

theorem source_parameter_cannot_create_charge_distinction
    (theta : Parameter p s encoding) (x z : RawResponse (f := d.formation) R) :
    sourceCharge p (output p s encoding physicalAdmission theta) x =
      sourceCharge p (output p s encoding physicalAdmission theta) z ↔
    sourceCharge p (constructedOutput p s encoding) x =
      sourceCharge p (constructedOutput p s encoding) z :=
  (native_charge_equality_iff_original_full_AD p (output p s encoding physicalAdmission theta) x z).trans
    ((source_parameter_preserves_entire_original_witness_equivalence p s encoding physicalAdmission theta x z).trans
      (native_charge_equality_iff_original_full_AD p (constructedOutput p s encoding) x z).symm)

/-- Actual coordinate on the computed parameter-source quotient. Its readback
is proved from the real changed source encoding, not a primed equality field.
This constructs no new qualified physical point or old-q transfer. -/
def sourceCoordinate (theta : Parameter p s encoding)
    (Q : ChargeCoordinate (responseSource p (constructedOutput p s encoding)).chargeSite) :
    ChargeCoordinate (responseSource p (output p s encoding physicalAdmission theta)).chargeSite where
  Carrier := Q.Carrier
  Q := fun c => Q.Q (fromParameter p s encoding physicalAdmission theta c)
  read := Q.read
  readback := by
    intro c r a
    refine Quotient.inductionOn c ?_
    intro x
    change Q.read (Q.Q (sourceCharge p (constructedOutput p s encoding) x)) r a = _
    rw [coordinate_reply_is_original_whole_answer]
    exact Quotient.sound (every_original_answer_survives_actual_source_parameter p s encoding physicalAdmission theta x.1 x.2 r a)

theorem parameter_coordinate_value_is_actual_original_value
    (theta : Parameter p s encoding)
    (Q : ChargeCoordinate (responseSource p (constructedOutput p s encoding)).chargeSite)
    (x : RawResponse (f := d.formation) R) :
    (sourceCoordinate p s encoding physicalAdmission theta Q).Q
      (sourceCharge p (output p s encoding physicalAdmission theta) x) =
      Q.Q (sourceCharge p (constructedOutput p s encoding) x) := rfl

end AASC.SMSourceParameter
