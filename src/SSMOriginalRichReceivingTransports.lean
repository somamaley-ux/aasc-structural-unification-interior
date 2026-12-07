import SSMOriginalRepresentationIntertwiners

/-! Original rich receiving-image transports, derived from the SAME received
source comparison. Licensing, licensed domain inhabitation, status, every
attained native reply class and ledger probe, the full common bridge tuple and
partial mediation, and genuine dependent boundary/continuation schemas are
retained. Map data and identity/inverse/composition laws are explicit; actual
chain binding retains the original gauge, role and raw field comparison.

The fixed-alphabet source-generated working package is a constructed OUTPUT.
It does not replace or claim to exhaust the paper's whole rich Rcf groupoid.
The complete Rcf embedding/functors and Eq6 remain required. Original source
hypotheses remain conditional; old realized histories, complete-target failure
records and all frozen20 obligations retain their original scope. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AASC.SMOriginalRichReceivingTransports
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
  AASC.SMOriginalBridgeWitnessReduction AASC.SMOriginalNativeSourceBinding
  AASC.SMOriginalJointSourceBridge

/-- Transport an observed value, changing only its proved image membership. -/
def valueEquiv {A : Type} {p q : A → Prop} (h : ∀ a, p a ↔ q a) :
    Subtype p ≃ Subtype q where
  toFun a := ⟨a.val, (h a.val).mp a.property⟩
  invFun a := ⟨a.val, (h a.val).mpr a.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem value_equiv_value {A : Type} {p q : A → Prop}
    (h : ∀ a, p a ↔ q a) (a : Subtype p) : (valueEquiv h a).val = a.val := rfl

theorem value_equiv_identity {A : Type} (p : A → Prop) :
    valueEquiv (fun _ => Iff.rfl : ∀ a, p a ↔ p a) = Equiv.refl (Subtype p) := by
  apply Equiv.ext
  intro a
  apply Subtype.ext
  rfl

theorem value_equiv_inverse {A : Type} {p q : A → Prop}
    (h : ∀ a, p a ↔ q a) :
    (valueEquiv h).symm = valueEquiv (fun a => (h a).symm) := by
  apply Equiv.ext
  intro a
  apply Subtype.ext
  rfl

theorem value_equiv_composition {A : Type} {p q r : A → Prop}
    (h : ∀ a, p a ↔ q a) (k : ∀ a, q a ↔ r a) :
    (valueEquiv h).trans (valueEquiv k) = valueEquiv (fun a => (h a).trans (k a)) := by
  apply Equiv.ext
  intro a
  apply Subtype.ext
  rfl

def NativeAttained {X : Type} (P : SourceProtocol X) (x : X) (q : P.Request) : Type :=
  {v : Quotient (P.replyEq q) //
    ∃ w : P.Domain x q, Quotient.mk (P.replyEq q) (P.reply x q w) = v}

/-- The actual decoded attained image in the NATIVE receiving quotient. This
does not assert injectivity of the original full-source quotient decoder. -/
def DecodedAttained {X Y : Type} {P : SourceProtocol X} {Q : SourceProtocol Y}
    {f : Y → X} (r : ProtocolRestriction P Q f) (y : Y) (q : P.Request) : Type :=
  {v : Quotient (P.replyEq q) // ∃ w : Q.Domain y (r.query q),
    Quotient.mk (P.replyEq q) (r.replyRead q (Q.reply y (r.query q) w)) = v}

namespace Restriction
variable {X Y : Type} {P : SourceProtocol X} {Q : SourceProtocol Y} {f : Y → X}
  (r : ProtocolRestriction P Q f)

theorem original_query_licence (y : Y) (q : P.Request) :
    Q.Licensed y (r.query q) ↔ P.Licensed (f y) q := r.licence y q

/-- Only the licensed branch of the partial protocol observes this predicate. -/
theorem licensed_domain_inhabitation (y : Y) (q : P.Request)
    (hp : P.Licensed (f y) q) :
    Nonempty (Q.Domain y (r.query q)) ↔ Nonempty (P.Domain (f y) q) := by
  constructor
  · rintro ⟨w⟩
    exact ⟨r.backwardDomain y q ((r.licence y q).mpr hp) w⟩
  · rintro ⟨w⟩
    exact ⟨r.forwardDomain y q hp w⟩

theorem decoded_reply_respects (q : P.Request) (a b : Q.Reply (r.query q))
    (h : (Q.replyEq (r.query q)).r a b) :
    Quotient.mk (P.replyEq q) (r.replyRead q a) =
      Quotient.mk (P.replyEq q) (r.replyRead q b) :=
  Quotient.sound (r.replyRespects q a b h)

theorem decoded_attained_iff (y : Y) (q : P.Request)
    (hp : P.Licensed (f y) q) (v : Quotient (P.replyEq q)) :
    (∃ w : Q.Domain y (r.query q),
      Quotient.mk (P.replyEq q) (r.replyRead q (Q.reply y (r.query q) w)) = v) ↔
    (∃ w : P.Domain (f y) q,
      Quotient.mk (P.replyEq q) (P.reply (f y) q w) = v) := by
  have hq := (r.licence y q).mpr hp
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨r.backwardDomain y q hq w, ?_⟩
    exact (Quotient.sound (r.backwardReply y q hq w)).symm.trans hw
  · rintro ⟨w, hw⟩
    refine ⟨r.forwardDomain y q hp w, ?_⟩
    exact (Quotient.sound (r.forwardReply y q hp w)).trans hw

/-- A computed equivalence of OBSERVED attained images. Its licence argument
selects the existing licensed branch; it imposes no global licensing gate. -/
def attainedEquiv (y : Y) (q : P.Request) (hp : P.Licensed (f y) q) :
    DecodedAttained r y q ≃ NativeAttained P (f y) q :=
  valueEquiv (decoded_attained_iff r y q hp)

theorem attained_equiv_value (y : Y) (q : P.Request)
    (hp : P.Licensed (f y) q) (a : DecodedAttained r y q) :
    (attainedEquiv r y q hp a).val = a.val := rfl

theorem attained_equiv_roundtrip (y : Y) (q : P.Request)
    (hp : P.Licensed (f y) q) (a : DecodedAttained r y q) :
    (attainedEquiv r y q hp).symm (attainedEquiv r y q hp a) = a :=
  (attainedEquiv r y q hp).symm_apply_apply a

theorem licensed_status_readback (y : Y) (q : P.Request)
    (hp : P.Licensed (f y) q) :
    r.statusRead q (Q.status y (r.query q)) = P.status (f y) q :=
  r.statusReadback y q ((r.licence y q).mpr hp)

theorem original_ledger_readback (r : ProtocolRestriction P Q f) (y : Y) (k : LedgerProbe) :
    Q.ledger y k ↔ P.ledger (f y) k := r.ledgerReadback y k

/-- This existing full readback also preserves the UNLICENSED branch. -/
theorem complete_record_readback (y : Y) (q : P.Request) :
    r.observation q (protocolRecord Q y (r.query q)) = protocolRecord P (f y) q :=
  r.original_record_readback y q

theorem complete_signature_readback (y : Y) :
    r.projectSignature (protocolSignature Q y) = protocolSignature P (f y) :=
  r.original_signature_readback y

end Restriction


/-! A receiving observation keeps the whole native alphabet and every attained
class. Domain INHABITATION is observed, rather than a bijection of raw receipts.
These fixed-alphabet working maps do not define all arrows of rich Rcf. -/
structure ProtocolView {X : Type} (P : SourceProtocol X) where
  licensed : P.Request → Prop
  inhabited : P.Request → Prop
  status : (q : P.Request) → P.Status q
  attained : (q : P.Request) → Quotient (P.replyEq q) → Prop
  ledger : LedgerProbe → Prop

def nativeProtocolView {X : Type} (P : SourceProtocol X) (x : X) : ProtocolView P where
  licensed := P.Licensed x
  inhabited := fun q => Nonempty (P.Domain x q)
  status := P.status x
  attained := fun q v => ∃ w : P.Domain x q,
    Quotient.mk (P.replyEq q) (P.reply x q w) = v
  ledger := P.ledger x

def decodedProtocolView {X Y : Type} {P : SourceProtocol X} {Q : SourceProtocol Y}
    {f : Y → X} (r : ProtocolRestriction P Q f) (y : Y) : ProtocolView P where
  licensed := fun q => Q.Licensed y (r.query q)
  inhabited := fun q => Nonempty (Q.Domain y (r.query q))
  status := fun q => r.statusRead q (Q.status y (r.query q))
  attained := fun q v => ∃ w : Q.Domain y (r.query q),
    Quotient.mk (P.replyEq q) (r.replyRead q (Q.reply y (r.query q) w)) = v
  ledger := Q.ledger y

/-- Actual maps are data, even when a particular decoder emits identity maps on
its retained native alphabet. No uniqueness of rich arrows is asserted. -/
structure ProtocolViewIso {X : Type} {P : SourceProtocol X} (a b : ProtocolView P) where
  statusMap : (q : P.Request) → P.Status q ≃ P.Status q
  replyMap : (q : P.Request) → Quotient (P.replyEq q) ≃ Quotient (P.replyEq q)
  licence : ∀ q, a.licensed q ↔ b.licensed q
  domain : ∀ q, a.licensed q → (a.inhabited q ↔ b.inhabited q)
  status_square : ∀ q, a.licensed q → statusMap q (a.status q) = b.status q
  attained_square : ∀ q, a.licensed q → ∀ v,
    a.attained q v ↔ b.attained q (replyMap q v)
  ledger : ∀ k, a.ledger k ↔ b.ledger k

namespace ProtocolViewIso
variable {X : Type} {P : SourceProtocol X} {a b c d : ProtocolView P}

def identity (a : ProtocolView P) : ProtocolViewIso a a where
  statusMap := fun _ => Equiv.refl _
  replyMap := fun _ => Equiv.refl _
  licence := fun _ => Iff.rfl
  domain := fun _ _ => Iff.rfl
  status_square := fun _ _ => rfl
  attained_square := fun _ _ _ => Iff.rfl
  ledger := fun _ => Iff.rfl

def inverse (h : ProtocolViewIso a b) : ProtocolViewIso b a where
  statusMap := fun q => (h.statusMap q).symm
  replyMap := fun q => (h.replyMap q).symm
  licence := fun q => (h.licence q).symm
  domain := fun q hp => (h.domain q ((h.licence q).mpr hp)).symm
  status_square := by
    intro q hp
    have hs := h.status_square q ((h.licence q).mpr hp)
    rw [← hs]
    exact (h.statusMap q).symm_apply_apply _
  attained_square := by
    intro q hp v
    have hs := h.attained_square q ((h.licence q).mpr hp) ((h.replyMap q).symm v)
    simpa only [Equiv.apply_symm_apply] using hs.symm
  ledger := fun k => (h.ledger k).symm

def comp (h : ProtocolViewIso a b) (k : ProtocolViewIso b c) : ProtocolViewIso a c where
  statusMap := fun q => (h.statusMap q).trans (k.statusMap q)
  replyMap := fun q => (h.replyMap q).trans (k.replyMap q)
  licence := fun q => (h.licence q).trans (k.licence q)
  domain := fun q hp => (h.domain q hp).trans (k.domain q ((h.licence q).mp hp))
  status_square := by
    intro q hp
    change k.statusMap q (h.statusMap q (a.status q)) = c.status q
    rw [h.status_square q hp, k.status_square q ((h.licence q).mp hp)]
  attained_square := fun q hp v => (h.attained_square q hp v).trans
    (k.attained_square q ((h.licence q).mp hp) (h.replyMap q v))
  ledger := fun j => (h.ledger j).trans (k.ledger j)

@[ext] theorem ext {h k : ProtocolViewIso a b}
    (hs : h.statusMap = k.statusMap) (hr : h.replyMap = k.replyMap) : h = k := by
  cases h
  cases k
  cases hs
  cases hr
  rfl

theorem identity_comp (h : ProtocolViewIso a b) : (identity a).comp h = h := by
  apply ext <;> funext q <;> apply Equiv.ext <;> intro v <;> rfl

theorem comp_identity (h : ProtocolViewIso a b) : h.comp (identity b) = h := by
  apply ext <;> funext q <;> apply Equiv.ext <;> intro v <;> rfl

theorem comp_assoc (h : ProtocolViewIso a b) (k : ProtocolViewIso b c)
    (l : ProtocolViewIso c d) : (h.comp k).comp l = h.comp (k.comp l) := by
  apply ext <;> funext q <;> apply Equiv.ext <;> intro v <;> rfl

theorem comp_inverse (h : ProtocolViewIso a b) : h.comp h.inverse = identity a := by
  apply ext <;> funext q <;> apply Equiv.ext <;> intro v <;>
    exact Equiv.symm_apply_apply _ v

theorem inverse_comp (h : ProtocolViewIso a b) : h.inverse.comp h = identity b := by
  apply ext <;> funext q <;> apply Equiv.ext <;> intro v <;>
    exact Equiv.apply_symm_apply _ v

end ProtocolViewIso

/-- All observed laws are derived from the ORIGINAL primitive restriction.
The maps act on the retained native alphabet; no full-source quotient inverse
is claimed or required. Unlicensed status/domain values remain unobserved. -/
def originalProtocolViewIso {X Y : Type} {P : SourceProtocol X} {Q : SourceProtocol Y}
    {f : Y → X} (r : ProtocolRestriction P Q f) (y : Y) :
    ProtocolViewIso (decodedProtocolView r y) (nativeProtocolView P (f y)) where
  statusMap := fun _ => Equiv.refl _
  replyMap := fun _ => Equiv.refl _
  licence := r.licence y
  domain := by
    intro q hp
    exact Restriction.licensed_domain_inhabitation r y q ((r.licence y q).mp hp)
  status_square := by
    intro q hp
    exact Restriction.licensed_status_readback r y q ((r.licence y q).mp hp)
  attained_square := by
    intro q hp v
    exact Restriction.decoded_attained_iff r y q ((r.licence y q).mp hp) v
  ledger := r.ledgerReadback y


/-- Simultaneous schema transport retains the dependent answer fibres through
its commuting sigma projection. These are schema maps, never realized histories. -/
structure SchemaIso (Q : Type) (A : Q → Type) (C : Type) where
  query : Q ≃ Q
  answer : (Sigma A) ≃ (Sigma A)
  answer_fibre : ∀ v, (answer v).1 = query v.1
  continuation : C ≃ C

namespace SchemaIso
variable {Q : Type} {A : Q → Type} {C : Type}

def identity : SchemaIso Q A C where
  query := Equiv.refl _
  answer := Equiv.refl _
  answer_fibre := fun _ => rfl
  continuation := Equiv.refl _

def inverse (h : SchemaIso Q A C) : SchemaIso Q A C where
  query := h.query.symm
  answer := h.answer.symm
  answer_fibre := by
    intro v
    apply h.query.injective
    rw [Equiv.apply_symm_apply]
    have hs := h.answer_fibre (h.answer.symm v)
    simpa only [Equiv.apply_symm_apply] using hs.symm
  continuation := h.continuation.symm

def comp (h k : SchemaIso Q A C) : SchemaIso Q A C where
  query := h.query.trans k.query
  answer := h.answer.trans k.answer
  answer_fibre := by
    intro v
    change (k.answer (h.answer v)).1 = k.query (h.query v.1)
    rw [k.answer_fibre, h.answer_fibre]
  continuation := h.continuation.trans k.continuation

@[ext] theorem ext {h k : SchemaIso Q A C}
    (hq : h.query = k.query) (ha : h.answer = k.answer)
    (hc : h.continuation = k.continuation) : h = k := by
  cases h
  cases k
  cases hq
  cases ha
  cases hc
  rfl

theorem identity_comp (h : SchemaIso Q A C) : identity.comp h = h := by
  apply ext <;> apply Equiv.ext <;> intro v <;> rfl

theorem comp_identity (h : SchemaIso Q A C) : h.comp identity = h := by
  apply ext <;> apply Equiv.ext <;> intro v <;> rfl

theorem comp_assoc (h k l : SchemaIso Q A C) : (h.comp k).comp l = h.comp (k.comp l) := by
  apply ext <;> apply Equiv.ext <;> intro v <;> rfl

theorem comp_inverse (h : SchemaIso Q A C) : h.comp h.inverse = identity := by
  apply ext <;> apply Equiv.ext <;> intro v <;> exact Equiv.symm_apply_apply _ v

theorem inverse_comp (h : SchemaIso Q A C) : h.inverse.comp h = identity := by
  apply ext <;> apply Equiv.ext <;> intro v <;> exact Equiv.apply_symm_apply _ v

def fibreEquiv (q : Q) : A q ≃ {v : Sigma A // v.1 = q} where
  toFun a := ⟨⟨q,a⟩,rfl⟩
  invFun := by
    rintro ⟨⟨q',a⟩,hp⟩
    cases hp
    exact a
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨q',a⟩,hp⟩
    cases hp
    rfl

/-- The sigma map induces the genuine dependent answer-fibre map. -/
def answerFibre (h : SchemaIso Q A C) (q : Q) : A q ≃ A (h.query q) :=
  (fibreEquiv q).trans (({
    toFun := fun v => ⟨h.answer v.val, by rw [h.answer_fibre, v.property]⟩
    invFun := fun v => ⟨h.answer.symm v.val, by
      apply h.query.injective
      have hs := h.answer_fibre (h.answer.symm v.val)
      have normalized : h.query (h.answer.symm v.val).1 = v.val.1 := by
        simpa only [Equiv.apply_symm_apply] using hs.symm
      exact normalized.trans v.property⟩
    left_inv := fun v => Subtype.ext (h.answer.symm_apply_apply v.val)
    right_inv := fun v => Subtype.ext (h.answer.apply_symm_apply v.val)
  } : {v : Sigma A // v.1 = q} ≃ {v : Sigma A // v.1 = h.query q}).trans
    (fibreEquiv (h.query q)).symm)

theorem answer_fibre_graph (h : SchemaIso Q A C) (q : Q) (a : A q) :
    Sigma.mk (h.query q) (h.answerFibre q a) = h.answer ⟨q,a⟩ := by
  have hp := (fibreEquiv (h.query q)).apply_symm_apply
    (⟨h.answer ⟨q,a⟩, h.answer_fibre ⟨q,a⟩⟩ : {v : Sigma A // v.1 = h.query q})
  exact congrArg Subtype.val hp

theorem answer_fibre_composition_graph (h k : SchemaIso Q A C) (q : Q) (a : A q) :
    Sigma.mk ((h.comp k).query q) ((h.comp k).answerFibre q a) =
      k.answer (h.answer ⟨q,a⟩) := (h.comp k).answer_fibre_graph q a

end SchemaIso

open AASC.SMOriginalRepresentationIntertwiners

namespace RepresentationCoherence

def cellIdentity : CellComparison where
  gauge := MulEquiv.refl _
  field := LinearEquiv.refl ℂ _
  role := fun _ => Equiv.refl _
  action_square := fun _ _ => rfl
  role_square := fun _ _ => rfl

@[ext] theorem cell_ext {h k : CellComparison}
    (hg : h.gauge = k.gauge) (hf : h.field = k.field) (hr : h.role = k.role) : h = k := by
  cases h
  cases k
  cases hg
  cases hf
  cases hr
  rfl

theorem cell_identity_comp (h : CellComparison) : cellIdentity.comp h = h := by
  apply cell_ext
  · apply MulEquiv.ext; intro x; rfl
  · apply LinearEquiv.ext; intro x; rfl
  · funext f; apply Equiv.ext; intro x; rfl

theorem cell_comp_identity (h : CellComparison) : h.comp cellIdentity = h := by
  apply cell_ext
  · apply MulEquiv.ext; intro x; rfl
  · apply LinearEquiv.ext; intro x; rfl
  · funext f; apply Equiv.ext; intro x; rfl

theorem cell_comp_assoc (h k l : CellComparison) : (h.comp k).comp l = h.comp (k.comp l) := by
  apply cell_ext
  · apply MulEquiv.ext; intro x; rfl
  · apply LinearEquiv.ext; intro x; rfl
  · funext f; apply Equiv.ext; intro x; rfl

theorem cell_comp_inverse (h : CellComparison) : h.comp h.inverse = cellIdentity := by
  apply cell_ext
  · apply MulEquiv.ext; intro x; exact h.gauge.symm_apply_apply x
  · apply LinearEquiv.ext; intro x; exact h.field.symm_apply_apply x
  · funext f; apply Equiv.ext; intro x; exact (h.role f).symm_apply_apply x

theorem cell_inverse_comp (h : CellComparison) : h.inverse.comp h = cellIdentity := by
  apply cell_ext
  · apply MulEquiv.ext; intro x; exact h.gauge.apply_symm_apply x
  · apply LinearEquiv.ext; intro x; exact h.field.apply_symm_apply x
  · funext f; apply Equiv.ext; intro x; exact (h.role f).apply_symm_apply x

def familyIdentity (I : Type) : ComparisonFamily I where
  family := Equiv.refl _
  gauge := MulEquiv.refl _
  cells := fun _ => cellIdentity
  gauge_readback := fun _ => rfl

@[ext] theorem family_ext {I : Type} {h k : ComparisonFamily I}
    (hi : h.family = k.family) (hg : h.gauge = k.gauge) (hc : h.cells = k.cells) : h = k := by
  cases h
  cases k
  cases hi
  cases hg
  cases hc
  rfl

theorem family_identity_comp {I : Type} (h : ComparisonFamily I) :
    (familyIdentity I).comp h = h := by
  apply family_ext
  · apply Equiv.ext; intro i; rfl
  · apply MulEquiv.ext; intro g; rfl
  · funext i; exact cell_identity_comp (h.cells i)

theorem family_comp_identity {I : Type} (h : ComparisonFamily I) :
    h.comp (familyIdentity I) = h := by
  apply family_ext
  · apply Equiv.ext; intro i; rfl
  · apply MulEquiv.ext; intro g; rfl
  · funext i; exact cell_comp_identity (h.cells i)

theorem family_comp_assoc {I : Type} (h k l : ComparisonFamily I) :
    (h.comp k).comp l = h.comp (k.comp l) := by
  apply family_ext
  · apply Equiv.ext; intro i; rfl
  · apply MulEquiv.ext; intro g; rfl
  · funext i; exact cell_comp_assoc (h.cells i) (k.cells (h.family i))
      (l.cells (k.family (h.family i)))

theorem family_comp_inverse {I : Type} (h : ComparisonFamily I) :
    h.comp h.inverse = familyIdentity I := by
  apply family_ext
  · apply Equiv.ext; intro i; exact h.family.symm_apply_apply i
  · apply MulEquiv.ext; intro g; exact h.gauge.symm_apply_apply g
  · funext i
    change (h.cells i).comp ((h.cells (h.family.symm (h.family i))).inverse) = cellIdentity
    rw [Equiv.symm_apply_apply]
    exact cell_comp_inverse (h.cells i)

theorem family_inverse_comp {I : Type} (h : ComparisonFamily I) :
    h.inverse.comp h = familyIdentity I := by
  apply family_ext
  · apply Equiv.ext; intro i; exact h.family.apply_symm_apply i
  · apply MulEquiv.ext; intro g; exact h.gauge.apply_symm_apply g
  · funext i
    exact cell_inverse_comp (h.cells (h.family.symm i))

end RepresentationCoherence


/-- Working fixed-kind receiving-image cells. All other static species, charge,
chirality, weak/color and action types are those of that SAME source kind. The
full bridge tuple is stored, not a selected coupling. Original records remain
attached separately; this does not replace the paper's whole Rcf groupoid. -/
structure SourceReceivingCell {X : Type} (P : SourceProtocol X) (T B : Type) where
  root : T
  protocol : ProtocolView P
  bridge : B

/-- A source-generated rich receiving transport. Its family is retained as
actual map data; this stronger OUTPUT witness is not a new source hypothesis,
nor a definition claiming that all possible Rcf arrows have such a witness. -/
structure SourceReceivingIso {X I T B : Type} {P : SourceProtocol X}
    (marking : T ≃ I) (Q : Type) (A : Q → Type) (C : Type)
    (x y : SourceReceivingCell P T B) where
  representation : ComparisonFamily I
  root : x.root = y.root
  root_square : representation.family (marking x.root) = marking y.root
  protocol : ProtocolViewIso x.protocol y.protocol
  bridge : x.bridge = y.bridge
  schema : SchemaIso Q A C

namespace SourceReceivingIso
variable {X I T B Q C : Type} {P : SourceProtocol X} {A : Q → Type}
  {marking : T ≃ I} {x y z w : SourceReceivingCell P T B}

def identity (x : SourceReceivingCell P T B) : SourceReceivingIso marking Q A C x x where
  representation := RepresentationCoherence.familyIdentity I
  root := rfl
  root_square := rfl
  protocol := ProtocolViewIso.identity _
  bridge := rfl
  schema := SchemaIso.identity

def inverse (h : SourceReceivingIso marking Q A C x y) :
    SourceReceivingIso marking Q A C y x where
  representation := h.representation.inverse
  root := h.root.symm
  root_square := by
    apply h.representation.family.injective
    simpa only [ComparisonFamily.inverse, Equiv.apply_symm_apply] using h.root_square.symm
  protocol := h.protocol.inverse
  bridge := h.bridge.symm
  schema := h.schema.inverse

def comp (h : SourceReceivingIso marking Q A C x y)
    (k : SourceReceivingIso marking Q A C y z) : SourceReceivingIso marking Q A C x z where
  representation := h.representation.comp k.representation
  root := h.root.trans k.root
  root_square := by
    change k.representation.family (h.representation.family (marking x.root)) = marking z.root
    rw [h.root_square, k.root_square]
  protocol := h.protocol.comp k.protocol
  bridge := h.bridge.trans k.bridge
  schema := h.schema.comp k.schema

@[ext] theorem ext {h k : SourceReceivingIso marking Q A C x y}
    (hr : h.representation = k.representation) (hp : h.protocol = k.protocol)
    (hs : h.schema = k.schema) : h = k := by
  cases h
  cases k
  cases hr
  cases hp
  cases hs
  rfl

theorem identity_comp (h : SourceReceivingIso marking Q A C x y) : (identity x).comp h = h := by
  apply ext
  · exact RepresentationCoherence.family_identity_comp h.representation
  · exact ProtocolViewIso.identity_comp h.protocol
  · exact SchemaIso.identity_comp h.schema

theorem comp_identity (h : SourceReceivingIso marking Q A C x y) : h.comp (identity y) = h := by
  apply ext
  · exact RepresentationCoherence.family_comp_identity h.representation
  · exact ProtocolViewIso.comp_identity h.protocol
  · exact SchemaIso.comp_identity h.schema

theorem comp_assoc (h : SourceReceivingIso marking Q A C x y)
    (k : SourceReceivingIso marking Q A C y z) (l : SourceReceivingIso marking Q A C z w) :
    (h.comp k).comp l = h.comp (k.comp l) := by
  apply ext
  · exact RepresentationCoherence.family_comp_assoc h.representation k.representation l.representation
  · exact ProtocolViewIso.comp_assoc h.protocol k.protocol l.protocol
  · exact SchemaIso.comp_assoc h.schema k.schema l.schema

theorem comp_inverse (h : SourceReceivingIso marking Q A C x y) : h.comp h.inverse = identity x := by
  apply ext
  · exact RepresentationCoherence.family_comp_inverse h.representation
  · exact ProtocolViewIso.comp_inverse h.protocol
  · exact SchemaIso.comp_inverse h.schema

theorem inverse_comp (h : SourceReceivingIso marking Q A C x y) : h.inverse.comp h = identity y := by
  apply ext
  · exact RepresentationCoherence.family_inverse_comp h.representation
  · exact ProtocolViewIso.inverse_comp h.protocol
  · exact SchemaIso.inverse_comp h.schema

/-- Distinct retained representation maps cannot collapse to one thin arrow. -/
theorem representation_map_retained (h : SourceReceivingIso marking Q A C x x)
    (i : I) (v : AASC.SMOriginalPolynomialRoles.CellFields) (hn : (h.representation.cells i).field v ≠ v) :
    h ≠ identity x := by
  intro he
  apply hn
  rw [he]
  rfl

end SourceReceivingIso

namespace SourceBinding
open AASC.SMOriginalPolynomialRoles AASC.SMOriginalRootedRestrictions
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASC.SMOriginalSourceFieldComparison.SourceBinding
open AASC.SMOriginalRootedChain AASC.SMOriginalOldNativeIncidence
open AASC.SMOriginalMarkedRoleIncidence AASC.SMOriginalCouplingQuotient
  AASC.SMOriginalCouplingBinding AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
  AASC.SMOriginalBridgeWitnessReduction AASC.SMOriginalNativeSourceBinding
  AASC.SMOriginalJointSourceBridge AASC.SMOriginalNeutralSourceInputs
  AASC.SMOriginalNeutralInventory AASC.SMOriginalNeutralCanonicalCore
  AASC.SMOriginalNeutralContextTransport AASC.SMOriginalNeutralReceipt
  AASC.SMOriginalNeutralField
open AASCKleinGordon.StructuralSM.ActualLawReception
  AASCKleinGordon.StructuralSM.LocalLaw

variable {I : Type} {U : Type} {D : U} {y : OriginalYD U D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  {m : SourceModules y} {red : ReductionData y b vs v assemble} {rs : ResidualSchema red}
  {src : SourceCandidate m red rs} {d : DeformationInput src}
  {o : OriginalOrderInput d} {a : OriginalBridgeInput o}
  {owner : y.a1.Presentation y.target} {entry : SourceEntry y owner}
  [Fintype I] [DecidableEq I] {z : EdgePhases I} {p : OriginalFamilyParameters}
  {formed : entry.CopyDomain I z p} {F : OldFixedTarget} {T H : Type}
  {marking : T ≃ I}
  (old : CompleteSource (a := a) (entry := entry) (z := z) (p := p) (formed := formed))
  (q : OriginalQuotientOutputs F T)
  (betaSource : OriginalBetaVertex old q marking H)
  {V₀ V₁ C₀ C₁ G₀ G₁ : Type}
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup C₀] [Module ℂ C₀] [AddCommGroup C₁] [Module ℂ C₁]
  [Group G₀] [Group G₁]


variable {rows : OriginalBetaPayload (a := a) (F := F) (T := T) (I := I) (y := y)}
  (endpoints : OriginalFieldEndpoints (V₀ := V₀) (V₁ := V₁) (C₀ := C₀) (C₁ := C₁)
    (G₀ := G₀) (G₁ := G₁) old rows)
  (comparison : OriginalOperationComparison old endpoints)

/-- Compute status restriction from the SAME actual original comparison.
The original conditional interpretation is retained; the name adds no authority. -/
def statusReceivingRestriction : ProtocolRestriction old.roles.operatorStatus rows.fullResponse
    (fun _ : Unit => (F.kind, rows.nativeFamily)) :=
  AASC.SMOriginalRootedChain.statusRestriction old rows comparison.originalPorts

def bridgeReceivingRestriction : ProtocolRestriction (bridgeProtocol a) rows.fullBridge id :=
  AASC.SMOriginalRootedChain.bridgeRestriction old rows comparison.originalPorts

theorem actual_status_query (request : old.roles.operatorStatus.Request) :
    (statusReceivingRestriction old endpoints comparison).query request =
      comparison.originalPorts.status_query request := rfl

theorem actual_bridge_query (request : (bridgeProtocol a).Request) :
    (bridgeReceivingRestriction old endpoints comparison).query request =
      comparison.originalPorts.bridge_query request := rfl

theorem original_status_licence (request : old.roles.operatorStatus.Request) :
    rows.fullResponse.Licensed () (comparison.originalPorts.status_query request) ↔
      old.roles.operatorStatus.Licensed (F.kind, rows.nativeFamily) request :=
  comparison.originalPorts.status_licence () request

def originalStatusAttainedEquiv (request : old.roles.operatorStatus.Request)
    (hp : old.roles.operatorStatus.Licensed (F.kind, rows.nativeFamily) request) :
    DecodedAttained (statusReceivingRestriction old endpoints comparison) () request ≃
      NativeAttained old.roles.operatorStatus (F.kind, rows.nativeFamily) request :=
  Restriction.attainedEquiv (statusReceivingRestriction old endpoints comparison) () request hp

theorem original_status_value (request : old.roles.operatorStatus.Request)
    (hp : old.roles.operatorStatus.Licensed (F.kind, rows.nativeFamily) request)
    (v : DecodedAttained (statusReceivingRestriction old endpoints comparison) () request) :
    (originalStatusAttainedEquiv old endpoints comparison request hp v).val = v.val := rfl

/-- Both sides are computed from the same primitive status ports. -/
theorem decoded_status_is_actual_observation (request : old.roles.operatorStatus.Request) :
    protocolRecord (AASC.SMOriginalRootedChain.decodedStatus old rows comparison.originalPorts) () request =
      (statusReceivingRestriction old endpoints comparison).observation request
        (protocolRecord rows.fullResponse () (comparison.originalPorts.status_query request)) :=
  (AASC.SMOriginalRootedChain.decoded_record_readback old rows comparison.originalPorts request).trans
    (Restriction.complete_record_readback
      (statusReceivingRestriction old endpoints comparison) () request).symm

theorem original_status_signature :
    protocolSignature (AASC.SMOriginalRootedChain.decodedStatus old rows comparison.originalPorts) () =
      protocolSignature old.roles.operatorStatus (F.kind, rows.nativeFamily) :=
  AASC.SMOriginalRootedChain.decoded_signature_readback old rows comparison.originalPorts

/-- Every original admitted bridge argument is covered; none is selected. -/
def originalBridgeAttainedEquiv (w : BridgeAdmitted a) (request : (bridgeProtocol a).Request)
    (hp : (bridgeProtocol a).Licensed w request) :
    DecodedAttained (bridgeReceivingRestriction old endpoints comparison) w request ≃
      NativeAttained (bridgeProtocol a) w request :=
  Restriction.attainedEquiv (bridgeReceivingRestriction old endpoints comparison) w request hp

theorem original_bridge_value (w : BridgeAdmitted a) (request : (bridgeProtocol a).Request)
    (hp : (bridgeProtocol a).Licensed w request)
    (v : DecodedAttained (bridgeReceivingRestriction old endpoints comparison) w request) :
    (originalBridgeAttainedEquiv old endpoints comparison w request hp v).val = v.val := rfl

theorem original_bridge_signature (w : BridgeAdmitted a) :
    (bridgeReceivingRestriction old endpoints comparison).projectSignature
        (protocolSignature rows.fullBridge w) = protocolSignature (bridgeProtocol a) w :=
  Restriction.complete_signature_readback (bridgeReceivingRestriction old endpoints comparison) w

theorem original_bridge_readout_class :
    AASC.SMOriginalRootedChain.decodedBridgeSignature old rows comparison.originalPorts = bridgeSignature a :=
  AASC.SMOriginalRootedChain.decoded_bridge_law_readback old rows comparison.originalPorts

/-- The complete original bridge tuple, including every leg and actual
partial mediation, is retained at its original admitted carrier. -/
theorem original_full_bridge_carrier :
    (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).bridge =
      bridgeLaw (nativeView old (toOldIncidence old rows comparison.originalPorts)) :=
  AASC.SMOriginalRootedChain.old_bridge_carrier_readback old rows comparison.originalPorts

theorem original_bridge_order_leg (w : BridgeClass a) :
    (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).bridge.2.1 w =
      orderProjection a old.queryRestrictions w := rfl

theorem original_bridge_deformation_leg (w : BridgeClass a) :
    (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).bridge.2.2.1 w =
      deformationProjection a old.queryRestrictions w := rfl

theorem original_bridge_relation (oClass : OrderClass o) (dClass : SourceDeformationClass d) :
    (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).bridge.2.2.2.1
        oClass dClass ↔ ReducedRelation a oClass dClass := Iff.rfl

theorem original_bridge_partial_mediation (w : SupportedOrder a) :
    (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).bridge.2.2.2.2 w =
      reducedMediation a old.mediationLaw w := rfl

/-- Original fixed-target schema carriers are literally those from725/726.
This identity transport asserts no equality of stored realized histories. -/
def originalBoundaryQueryEquiv (comparison : OriginalOperationComparison old endpoints) :
    (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).BoundaryQuery ≃
      originalBoundaryQueries (y := y) := Equiv.refl _

def originalBoundaryAnswerEquiv (comparison : OriginalOperationComparison old endpoints)
    (request : (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).BoundaryQuery) :
    (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).BoundaryAnswer request ≃
      originalBoundaryAnswers (originalBoundaryQueryEquiv old endpoints comparison request) :=
  Equiv.refl _

def originalContinuationEquiv (comparison : OriginalOperationComparison old endpoints) :
    (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).Continuation ≃
      originalContinuationType (y := y) := Equiv.refl _

theorem original_boundary_query_value
    (request : (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).BoundaryQuery) :
    originalBoundaryQueryEquiv old endpoints comparison request = request := rfl

theorem original_boundary_answer_value
    (request : (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).BoundaryQuery)
    (answer : (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).BoundaryAnswer request) :
    originalBoundaryAnswerEquiv old endpoints comparison request answer = answer := rfl

theorem original_continuation_value
    (value : (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).Continuation) :
    originalContinuationEquiv old endpoints comparison value = value := rfl

theorem original_boundary_query_roundtrip
    (request : (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).BoundaryQuery) :
    (originalBoundaryQueryEquiv old endpoints comparison).symm
      (originalBoundaryQueryEquiv old endpoints comparison request) = request :=
  (originalBoundaryQueryEquiv old endpoints comparison).symm_apply_apply request

theorem original_boundary_answer_roundtrip
    (request : (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).BoundaryQuery)
    (answer : (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).BoundaryAnswer request) :
    (originalBoundaryAnswerEquiv old endpoints comparison request).symm
      (originalBoundaryAnswerEquiv old endpoints comparison request answer) = answer :=
  (originalBoundaryAnswerEquiv old endpoints comparison request).symm_apply_apply answer

theorem original_continuation_roundtrip
    (value : (AASC.SMOriginalRootedChain.oldRead old rows comparison.originalPorts).Continuation) :
    (originalContinuationEquiv old endpoints comparison).symm
      (originalContinuationEquiv old endpoints comparison value) = value :=
  (originalContinuationEquiv old endpoints comparison).symm_apply_apply value


/- This is the SAME comparison at the actual beta slot; no comparison or
native restriction has been supplied independently of that original call. -/
variable (lift : OriginalFieldLift (V₀ := V₀) (V₁ := V₁) (C₀ := C₀) (C₁ := C₁)
  (G₀ := G₀) (G₁ := G₁) old q betaSource)

def chainRepresentationFamily (e : Positioned T F.kind) :
    AASC.SMOriginalRepresentationIntertwiners.ComparisonFamily I :=
  AASC.SMOriginalRepresentationIntertwiners.SourceBinding.originalFamily old
    (lift.endpointData (chi q (eta q e))) (lift.actualComparison (chi q (eta q e)))

theorem chain_exact_original_ports (e : Positioned T F.kind) :
    (lift.actualComparison (chi q (eta q e))).originalPorts =
      chainComparison old q betaSource e :=
  same_original_source_ports old q betaSource lift e

theorem chain_representation_root (e : Positioned T F.kind) :
    (chainRepresentationFamily old q betaSource lift e).family (marking e.1) = marking e.1 :=
  chain_fields_preserve_root old q betaSource lift e

theorem chain_status_receiving_image (e : Positioned T F.kind) :
    protocolSignature
      (AASC.SMOriginalRootedChain.decodedStatus old (chainPayload old q betaSource e)
        (lift.actualComparison (chi q (eta q e))).originalPorts) () =
      protocolSignature (commonReduct (currentRestriction old marking e)).status () := by
  rw [chain_exact_original_ports old q betaSource lift e]
  exact chain_status_signature old q betaSource e

theorem chain_full_bridge_receiving_image (e : Positioned T F.kind) :
    (AASC.SMOriginalRootedChain.oldRead old (chainPayload old q betaSource e)
      (lift.actualComparison (chi q (eta q e))).originalPorts).bridge =
      (commonReduct (currentRestriction old marking e)).bridge := by
  rw [chain_exact_original_ports old q betaSource lift e]
  exact chain_full_bridge old q betaSource e

/-- The role square retains the original E_role at the actual chain root. -/
theorem chain_actual_role_transport (e : Positioned T F.kind)
    (x : AASCKleinGordon.StructuralSM.GradedGauge.ActualFieldTuple I) (spin : Fin 2) :
    let ep := lift.endpointData (chi q (eta q e))
    let c := lift.actualComparison (chi q (eta q e))
    targetEndpointReader old ep (marking e.1) spin F.kind
      ((chainFields old q betaSource lift e).portMap (ports x)) =
        c.role (marking e.1) F.kind
          (sourceEndpointReader old ep (marking e.1) spin F.kind (ports x)) :=
  chain_original_role_square old q betaSource lift e x spin


/-- Every original bridge leg, including the actual partial mediation domain. -/
abbrev OriginalBridgeCarrier :=
  (BridgeClass a → ProtocolSignature (bridgeProtocol a)) ×
    (BridgeClass a → OrderClass o) × (BridgeClass a → SourceDeformationClass d) ×
    (OrderClass o → SourceDeformationClass d → Prop) ×
    (SupportedOrder a → SourceDeformationClass d)

def chainOldReceivingCell (e : Positioned T F.kind) :
    SourceReceivingCell old.roles.operatorStatus T (OriginalBridgeCarrier (a := a)) where
  root := e.1
  protocol := decodedProtocolView
    (AASC.SMOriginalRootedChain.statusRestriction old (chainPayload old q betaSource e)
      (lift.actualComparison (chi q (eta q e))).originalPorts) ()
  bridge := (AASC.SMOriginalRootedChain.oldRead old (chainPayload old q betaSource e)
    (lift.actualComparison (chi q (eta q e))).originalPorts).bridge

def chainCurrentReceivingCell (e : Positioned T F.kind) :
    SourceReceivingCell old.roles.operatorStatus T (OriginalBridgeCarrier (a := a)) where
  root := e.1
  protocol := nativeProtocolView old.roles.operatorStatus (F.kind,marking e.1)
  bridge := (commonReduct (currentRestriction old marking e)).bridge

/-- The whole receiving transport is computed from the SAME original c at
chi(eta e). Its source maps retain genuine automorphisms and E_role; all partial
protocol/bridge/schema coordinates are transported together. This is not yet
the paper's full Rcf functor or Eq6 natural isomorphism. -/
def chainActualReceivingIso (e : Positioned T F.kind) :
    SourceReceivingIso marking (originalBoundaryQueries (y := y))
      (fun r => originalBoundaryAnswers r) (originalContinuationType (y := y))
      (chainOldReceivingCell old q betaSource lift e)
      (chainCurrentReceivingCell (marking := marking) old e) where
  representation := chainRepresentationFamily old q betaSource lift e
  root := rfl
  root_square := chain_representation_root old q betaSource lift e
  protocol := by
    have hf := congrArg Prod.snd (chain_native_argument old q betaSource e)
    change (chainPayload old q betaSource e).nativeFamily = marking e.1 at hf
    change ProtocolViewIso
      (decodedProtocolView
        (AASC.SMOriginalRootedChain.statusRestriction old (chainPayload old q betaSource e)
          (lift.actualComparison (chi q (eta q e))).originalPorts) ())
      (nativeProtocolView old.roles.operatorStatus (F.kind,marking e.1))
    rw [← hf]
    exact originalProtocolViewIso
      (AASC.SMOriginalRootedChain.statusRestriction old (chainPayload old q betaSource e)
        (lift.actualComparison (chi q (eta q e))).originalPorts) ()
  bridge := chain_full_bridge_receiving_image old q betaSource lift e
  schema := SchemaIso.identity

theorem chain_actual_receiving_roundtrip (e : Positioned T F.kind) :
    let h := chainActualReceivingIso old q betaSource lift e
    h.comp h.inverse = SourceReceivingIso.identity (chainOldReceivingCell old q betaSource lift e) :=
  SourceReceivingIso.comp_inverse _

theorem chain_actual_receiving_reverse_roundtrip (e : Positioned T F.kind) :
    let h := chainActualReceivingIso old q betaSource lift e
    h.inverse.comp h = SourceReceivingIso.identity (chainCurrentReceivingCell (marking := marking) old e) :=
  SourceReceivingIso.inverse_comp _


/-- Fixed-kind representation/color/weak/chirality/charge species, action ports,
and dependent interface types are the actual ORIGINAL displayed coordinates.
The role species reference their whole representations and charge convention;
no extra numerical primitive or selected weak invariant subspace is inserted. -/
theorem chain_static_receiving_coordinates (e : Positioned T F.kind) :
    let x := AASC.SMOriginalRootedChain.oldRead old (chainPayload old q betaSource e)
      (lift.actualComparison (chi q (eta q e))).originalPorts
    let y := commonReduct (currentRestriction old marking e)
    x.root = y.root ∧ x.kind = y.kind ∧
      x.leftSpecies = y.leftSpecies ∧ x.rightSpecies = y.rightSpecies ∧
      x.weakMember = y.weakMember ∧ x.leftColor = y.leftColor ∧ x.rightColor = y.rightColor ∧
      x.leftAction = y.leftAction ∧ x.rightAction = y.rightAction ∧
      x.BoundaryQuery = y.BoundaryQuery ∧ HEq x.BoundaryAnswer y.BoundaryAnswer ∧
      x.Continuation = y.Continuation := by
  rw [chain_exact_original_ports old q betaSource lift e]
  exact chain_static_cell old q betaSource e

theorem chain_actual_intertwiner_ports (e : Positioned T F.kind) :
    let h := chainActualReceivingIso old q betaSource lift e
    LeftIntertwining h.representation.gauge
        ((h.representation.cells (marking e.1)).leftPort F.kind) (CurrentMatter.leftActionPort F.kind) ∧
      RightIntertwining h.representation.gauge
        ((h.representation.cells (marking e.1)).rightPort F.kind) (CurrentMatter.rightActionPort F.kind) :=
  AASC.SMOriginalRepresentationIntertwiners.SourceBinding.actual_original_intertwiners old
    (lift.endpointData (chi q (eta q e))) (lift.actualComparison (chi q (eta q e)))
    (marking e.1) F.kind

theorem chain_actual_raw_cell_graph (e : Positioned T F.kind) (v : C₀) :
    let ep := lift.endpointData (chi q (eta q e))
    let c := lift.actualComparison (chi q (eta q e))
    let h := chainActualReceivingIso old q betaSource lift e
    let d := h.representation.cells (marking e.1)
    let x := ep.sourceCellChart (marking e.1) v
    (d.quarkMap x.1, d.leptonMap x.2.1, d.upMap x.2.2.1,
      d.downMap x.2.2.2.1, d.chargedMap x.2.2.2.2) =
        ep.targetCellChart (c.family (marking e.1)) (c.cell (marking e.1) v) :=
  AASC.SMOriginalRepresentationIntertwiners.SourceBinding.raw_cell_intertwiner_graph old
    (lift.endpointData (chi q (eta q e))) (lift.actualComparison (chi q (eta q e)))
    (marking e.1) v

theorem chain_actual_boundary_query (e : Positioned T F.kind)
    (request : originalBoundaryQueries (y := y)) :
    (chainActualReceivingIso old q betaSource lift e).schema.query request = request := rfl

theorem chain_actual_boundary_answer_bundle (e : Positioned T F.kind)
    (request : originalBoundaryQueries (y := y)) (answer : originalBoundaryAnswers request) :
    (chainActualReceivingIso old q betaSource lift e).schema.answer ⟨request,answer⟩ =
      ⟨request,answer⟩ := rfl

theorem chain_actual_continuation (e : Positioned T F.kind)
    (value : originalContinuationType (y := y)) :
    (chainActualReceivingIso old q betaSource lift e).schema.continuation value = value := rfl

end SourceBinding

end AASC.SMOriginalRichReceivingTransports
