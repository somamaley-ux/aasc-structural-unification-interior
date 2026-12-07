import SSMOriginalChargeAttachment
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! A concrete original PSM4 Def4.3 normalization-presentation construction.
This is a licensed multiplicative-scalar SPECIALIZATION, not an assumption that
all PSM4 coordinate objects are fields. The original qualified source, original
full native payloads and all original reply/status/graph sorts are retained.
It constructs an inverse-coordinate receiver, not an identity with a separately
supplied physical prescription and not the missing complete SR4 admission. -/
namespace AASC.SMChargeNormalization
open AASC.SMA5 AASC.SMChargeAttachment
set_option autoImplicit false
variable {I : Type} {D : I} {y : OriginalYD I D}
  {s : ChargeWitnessSite y} {m : SourceModules y} {g : OriginalQualifications m}

theorem unit_inverse_decode {K : Type} [Monoid K] (u : Units K) (x : K) :
    u.inv * (u.val * x) = x := by
  calc
    u.inv * (u.val * x) = (u.inv * u.val) * x := (mul_assoc _ _ _).symm
    _ = 1 * x := congrArg (fun a => a * x) u.inv_val
    _ = x := one_mul x

theorem unit_forward_decode {K : Type} [Monoid K] (u : Units K) (x : K) :
    u.val * (u.inv * x) = x := by
  calc
    u.val * (u.inv * x) = (u.val * u.inv) * x := (mul_assoc _ _ _).symm
    _ = 1 * x := congrArg (fun a => a * x) u.val_inv
    _ = x := one_mul x

def rescaleCoordinate (q : ChargeCoordinate s) [Monoid q.Carrier] (u : Units q.Carrier) :
    ChargeCoordinate s where
  Carrier := q.Carrier
  Q := fun c => u.val * q.Q c
  read := fun x r p => q.read (u.inv * x) r p
  readback := fun c r p =>
    (congrArg (fun x => q.read x r p) (unit_inverse_decode u (q.Q c))).trans (q.readback c r p)

theorem rescaled_Q_is_computed (q : ChargeCoordinate s) [Monoid q.Carrier]
    (u : Units q.Carrier) (c : AASC.SMChargeAttachment.ChargeClass s) :
    (rescaleCoordinate q u).Q c = u.val * q.Q c := rfl

theorem rescaled_reader_is_inverse_decoder (q : ChargeCoordinate s) [Monoid q.Carrier]
    (u : Units q.Carrier) (x : q.Carrier) (r : LedgerRole) (p : s.Query r) :
    (rescaleCoordinate q u).read x r p = q.read (u.inv * x) r p := rfl

theorem rescaled_coordinate_preserves_original_charge_reply (q : ChargeCoordinate s)
    [Monoid q.Carrier] (u : Units q.Carrier) (c : AASC.SMChargeAttachment.ChargeClass s)
    (r : LedgerRole) (p : s.Query r) :
    (rescaleCoordinate q u).read ((rescaleCoordinate q u).Q c) r p = chargeRead s r p c :=
  (rescaleCoordinate q u).readback c r p

def rescaleCoupling {K : Type} [Monoid K] (u : Units K) (a : K) : K := a * u.inv

theorem decode_rescaled_coupling {K : Type} [Monoid K] (u : Units K) (a : K) :
    rescaleCoupling u a * u.val = a := by
  change (a * u.inv) * u.val = a
  calc
    (a * u.inv) * u.val = a * (u.inv * u.val) := mul_assoc _ _ _
    _ = a * 1 := congrArg (fun x => a * x) u.inv_val
    _ = a := mul_one a

theorem original_coupling_charge_response_is_preserved {K : Type} [Monoid K]
    (u : Units K) (a x : K) : rescaleCoupling u a * (u.val * x) = a * x := by
  change (a * u.inv) * (u.val * x) = a * x
  exact (mul_assoc a u.inv (u.val * x)).trans (congrArg (fun z => a * z) (unit_inverse_decode u x))

/-- Original numeric normalization lambda != 0 supplies a unit by construction;
no completed coordinate-bijection or physical standing certificate is an input. -/
def nonzeroNormalization (q : ChargeCoordinate s) [Field q.Carrier]
    (lambda : q.Carrier) (nonzero : lambda ≠ 0) : ChargeCoordinate s :=
  rescaleCoordinate q (Units.mk0 lambda nonzero)

theorem nonzero_normalization_has_original_formula (q : ChargeCoordinate s) [Field q.Carrier]
    (lambda : q.Carrier) (nonzero : lambda ≠ 0) (c : AASC.SMChargeAttachment.ChargeClass s) :
    (nonzeroNormalization q lambda nonzero).Q c = lambda * q.Q c := rfl

theorem nonzero_coupling_has_original_formula {K : Type} [Field K]
    (lambda : K) (nonzero : lambda ≠ 0) (a : K) :
    rescaleCoupling (Units.mk0 lambda nonzero) a = a / lambda := by
  change a * lambda⁻¹ = a / lambda
  exact (div_eq_mul_inv a lambda).symm

theorem original_normalization_pair_preserves_combined_response {K : Type} [Field K]
    (lambda : K) (nonzero : lambda ≠ 0) (a x : K) :
    (a / lambda) * (lambda * x) = a * x := by
  rw [← nonzero_coupling_has_original_formula lambda nonzero a]
  exact original_coupling_charge_response_is_preserved (Units.mk0 lambda nonzero) a x

/-- Recompute the original full AbRef presentation by changing ONLY its Q
operation and inverse reader. Its original witness/readiness/guard data remain
literal source data, not newly proved qualification or survival certificates. -/
def rescaleRefinement (c : AbelianRefinement s) [Monoid c.Q.Carrier] (u : Units c.Q.Carrier) :
    AbelianRefinement s := { c with Q := rescaleCoordinate c.Q u }

variable (p : RepresentationPoint m g)

def rescaledNativeCandidate [Monoid p.parent.val.C.val.Q.Carrier]
    (u : Units p.parent.val.C.val.Q.Carrier) : ChargeData m :=
  { projectCharge p with C := { (projectCharge p).C with
      Q := rescaleCoordinate p.parent.val.C.val.Q u } }

theorem rescaled_native_C_is_original_retained_projection [Monoid p.parent.val.C.val.Q.Carrier]
    (u : Units p.parent.val.C.val.Q.Carrier) :
    (rescaledNativeCandidate p u).C =
      retainedChargeCoordinates m.chargeSite (rescaleRefinement p.parent.val.C.val u) := rfl

/-- The actual native source core, including source ancestry, BOTH original
coordinate/readiness field groups and full Z/V/DefBase. The displayed Q/read
operation is separate; its old source counterpart remains in source ancestry. -/
structure RetainedCore (m : SourceModules y) where
  parentRepresentation : RepresentationData m
  coordinateRatio : AASC.SMChargeAttachment.ChargeClass m.chargeSite →
    AASC.SMChargeAttachment.ChargeClass m.chargeSite → Type
  coordinateLambda : LatticeData m.chargeSite
  coordinateU1Like : AASC.SMChargeAttachment.ChargeClass m.chargeSite → Type
  ChWit : y.roles.charge y.target
  Char : AASC.SMChargeAttachment.ChargeClass m.chargeSite → Type
  Rat : AASC.SMChargeAttachment.ChargeClass m.chargeSite →
    AASC.SMChargeAttachment.ChargeClass m.chargeSite → Type
  Lat : LatticeData m.chargeSite
  Z : m.Anomaly
  V : m.Residual
  DefBase : m.DefBase

def nativeCore (c : ChargeData m) : RetainedCore m :=
  ⟨c.parentRepresentation,c.C.Ratio,c.C.Lambda,c.C.U1Like,c.ChWit,c.Char,c.Rat,c.Lat,c.Z,c.V,c.DefBase⟩

theorem rescaled_native_retains_exact_whole_core [Monoid p.parent.val.C.val.Q.Carrier]
    (u : Units p.parent.val.C.val.Q.Carrier) :
    nativeCore (rescaledNativeCandidate p u) = nativeCore (projectCharge p) := rfl

theorem rescaled_native_keeps_original_S3_and_S2 [Monoid p.parent.val.C.val.Q.Carrier]
    (u : Units p.parent.val.C.val.Q.Carrier) :
    (rescaledNativeCandidate p u).parentRepresentation = representationData p ∧
      (rescaledNativeCandidate p u).parentRepresentation.parentProduct = p.parent.val := ⟨rfl,rfl⟩

theorem rescaled_native_keeps_all_readiness [Monoid p.parent.val.C.val.Q.Carrier]
    (u : Units p.parent.val.C.val.Q.Carrier) :
    (rescaledNativeCandidate p u).C.Ratio = (projectCharge p).C.Ratio ∧
    (rescaledNativeCandidate p u).C.U1Like = (projectCharge p).C.U1Like ∧
    (rescaledNativeCandidate p u).C.Lambda = (projectCharge p).C.Lambda ∧
    (rescaledNativeCandidate p u).Char = (projectCharge p).Char ∧
    (rescaledNativeCandidate p u).Rat = (projectCharge p).Rat ∧
    (rescaledNativeCandidate p u).Lat = (projectCharge p).Lat := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rescaled_native_keeps_full_Z_V_and_baseline [Monoid p.parent.val.C.val.Q.Carrier]
    (u : Units p.parent.val.C.val.Q.Carrier) :
    (rescaledNativeCandidate p u).Z = p.parent.val.Z ∧
    (rescaledNativeCandidate p u).V = p.parent.val.V ∧
    (rescaledNativeCandidate p u).DefBase = p.parent.val.DefBase := ⟨rfl,rfl,rfl⟩

theorem rescaled_native_coordinate_reports_actual_original_response
    [Monoid p.parent.val.C.val.Q.Carrier] (u : Units p.parent.val.C.val.Q.Carrier)
    (a : CoordinateUse p) (r : LedgerRole) (q : m.chargeSite.Query r) :
    (rescaledNativeCandidate p u).C.Q.read
      ((rescaledNativeCandidate p u).C.Q.Q (responseChargeClass p a.response)) r q =
    Quotient.mk (m.chargeSite.answerEq r q)
      (m.responseChargeRead p.parent.val.A.val a.response r q) :=
  (rescaled_coordinate_preserves_original_charge_reply p.parent.val.C.val.Q u
    (responseChargeClass p a.response) r q).trans
    ((source_charge_readback m.chargeSite (m.responseCharge p.parent.val.A.val a.response) r q).trans
      (Quotient.sound (m.responseChargeReadback p.parent.val.A.val a.response r q)))

/-- The ORIGINAL full reply interface on the actual retained native core and
its two explicit coupling/charge coordinate ports. Answer may be the complete
original status/authority/partial-graph object; no outcome is selected. Queries
and answer sorts are fixed before the new presentation. This does not assert
that an arbitrary separately supplied downstream prescription has this form. -/
structure WholeTask (m : SourceModules y) (K : Type) where
  Query : LedgerRole → Type
  Answer : (r : LedgerRole) → Query r → Type
  read : RetainedCore m → K → K → (r : LedgerRole) → (q : Query r) → Answer r q

def inverseCoordinateReceiver {K : Type} [Monoid K] (u : Units K) (task : WholeTask m K) : WholeTask m K :=
  { Query := task.Query,
    Answer := task.Answer,
    read := fun core coupling charge r q => task.read core (coupling * u.val) (u.inv * charge) r q }

theorem whole_original_reply_square [Monoid p.parent.val.C.val.Q.Carrier]
    (u : Units p.parent.val.C.val.Q.Carrier) (task : WholeTask m p.parent.val.C.val.Q.Carrier)
    (coupling : p.parent.val.C.val.Q.Carrier)
    (c : AASC.SMChargeAttachment.ChargeClass m.chargeSite) (r : LedgerRole) (q : task.Query r) :
    (inverseCoordinateReceiver u task).read (nativeCore (rescaledNativeCandidate p u))
      (rescaleCoupling u coupling) ((rescaledNativeCandidate p u).C.Q.Q c) r q =
    task.read (nativeCore (projectCharge p)) coupling (p.parent.val.C.val.Q.Q c) r q := by
  change task.read (nativeCore (rescaledNativeCandidate p u))
    (rescaleCoupling u coupling * u.val) (u.inv * (u.val * p.parent.val.C.val.Q.Q c)) r q = _
  rw [rescaled_native_retains_exact_whole_core p u,decode_rescaled_coupling,unit_inverse_decode]

/-- Original reply-based tests are transported by the constructed receiver;
arbitrary predicates that directly inspect a changed display are not covered. -/
def ReplyTests {K : Type} (task : WholeTask m K) :=
  (r : LedgerRole) → (q : task.Query r) → task.Answer r q → Prop

def RepliesPass {K : Type} (task : WholeTask m K) (tests : ReplyTests task)
    (core : RetainedCore m) (coupling charge : K) : Prop := ∀ r q, tests r q (task.read core coupling charge r q)

theorem constructed_receiver_preserves_exact_original_test_status
    [Monoid p.parent.val.C.val.Q.Carrier] (u : Units p.parent.val.C.val.Q.Carrier)
    (task : WholeTask m p.parent.val.C.val.Q.Carrier) (tests : ReplyTests task)
    (coupling : p.parent.val.C.val.Q.Carrier) (c : AASC.SMChargeAttachment.ChargeClass m.chargeSite) :
    RepliesPass (inverseCoordinateReceiver u task) tests (nativeCore (rescaledNativeCandidate p u))
      (rescaleCoupling u coupling) ((rescaledNativeCandidate p u).C.Q.Q c) ↔
    RepliesPass task tests (nativeCore (projectCharge p)) coupling (p.parent.val.C.val.Q.Q c) := by
  constructor
  · intro h r q
    have hp := h r q
    rw [whole_original_reply_square p u task coupling c r q] at hp
    exact hp
  · intro h r q
    rw [whole_original_reply_square p u task coupling c r q]
    exact h r q

theorem constructed_receiver_preserves_original_failure
    [Monoid p.parent.val.C.val.Q.Carrier] (u : Units p.parent.val.C.val.Q.Carrier)
    (task : WholeTask m p.parent.val.C.val.Q.Carrier) (tests : ReplyTests task)
    (coupling : p.parent.val.C.val.Q.Carrier) (c : AASC.SMChargeAttachment.ChargeClass m.chargeSite)
    (failed : ¬ RepliesPass task tests (nativeCore (projectCharge p)) coupling (p.parent.val.C.val.Q.Q c)) :
    ¬ RepliesPass (inverseCoordinateReceiver u task) tests (nativeCore (rescaledNativeCandidate p u))
      (rescaleCoupling u coupling) ((rescaledNativeCandidate p u).C.Q.Q c) :=
  fun passed => failed ((constructed_receiver_preserves_exact_original_test_status p u task tests coupling c).mp passed)

end AASC.SMChargeNormalization
