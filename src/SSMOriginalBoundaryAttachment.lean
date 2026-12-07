import SSMOriginalNetworkCoverage

/-! Actual original A5 local boundary-family attachment. A5Def5.1–5.8/§6.7,
A4Def4.1–4.10 and CSP-R Lem3.3–3.4. This module constructs its inventory from
accepted553's actual OriginalYD.localData, boundaryFamily, original answer
quotients and standing-quotient readback; it receives no new interpreter map,
whole-program invariance certificate or finished SM structure. Canonical probes
read only ORIGINAL answer classes, never raw presentation/ledger identities.
Ledger and standing sorts are restricted to their actual attained source images.
All domains True below belong to these total extraction/receiving/readout maps,
not to physical actions or arbitrary source processes. The original full-family
meaning of boundaryFamily and y.localA4Compatibility remain EXPLICIT source
hypotheses. Seven A1 preservation readings alone do not supply that law.
Only same-U local lawful comparison is attached: no physical inverse, repaired
failed standing, cross-domain transport or global assembly neutrality follows.
The larger mixed/physical CSP target, PSM6 authority, Mraw and Stage5A stay open. -/
namespace AASC.SMOriginalBoundaryAttachment
open AASC.SMA5 AASC.SMOriginalTargetInventory AASC.SMOriginalNetworkCoverage
set_option autoImplicit false
set_option maxHeartbeats 1500000

inductive BoundarySort (Q : LedgerRole → Type) where
  | presentation | ledger | standing
  | answer (role : LedgerRole) (query : Q role)

inductive BoundaryName (Q : LedgerRole → Type) where
  | localLedger | ledgerStanding
  | ledgerAnswer (role : LedgerRole) (query : Q role)
  | standingAnswer (role : LedgerRole) (query : Q role)

def inputSort {Q : LedgerRole → Type} : BoundaryName Q → BoundarySort Q
  | .localLedger => .presentation
  | .ledgerStanding => .ledger
  | .ledgerAnswer _ _ => .ledger
  | .standingAnswer _ _ => .standing

def outputSort {Q : LedgerRole → Type} : BoundaryName Q → BoundarySort Q
  | .localLedger => .ledger
  | .ledgerStanding => .standing
  | .ledgerAnswer r q => .answer r q
  | .standingAnswer r q => .answer r q

inductive BoundaryProbe (Q : LedgerRole → Type) : BoundarySort Q → Type where
  | presentation (role : LedgerRole) (query : Q role) : BoundaryProbe Q .presentation
  | ledger (role : LedgerRole) (query : Q role) : BoundaryProbe Q .ledger
  | standing (role : LedgerRole) (query : Q role) : BoundaryProbe Q .standing
  | answer (role : LedgerRole) (query : Q role) : BoundaryProbe Q (.answer role query)

def equalitySetoid (A : Type) : Setoid A where
  r := Eq
  iseqv := ⟨Eq.refl, Eq.symm, Eq.trans⟩

section OriginalSource
variable {I : Type} {D : I} (y : OriginalYD I D) (U : y.roles.Domain)

abbrev SourceQuery := y.boundaryFamily.Query U
abbrev AnswerClass (r : LedgerRole) (q : SourceQuery y U r) :=
  Quotient (y.boundaryFamily.answerEq U r q)

def ledgerSetoid : Setoid (SourceLedger y.roles U) :=
  originalStandingSetoid (y.boundaryFamily.answerEq U) (y.boundaryFamily.read U)

abbrev StandingCarrier := Quotient (ledgerSetoid y U)

def normalizedRead (ledger : SourceLedger y.roles U) (r : LedgerRole) (q : SourceQuery y U r) :
    AnswerClass y U r q :=
  sourceNormalizedRead (y.boundaryFamily.answerEq U) (y.boundaryFamily.read U) ledger r q

def standingProjection (ledger : SourceLedger y.roles U) : StandingCarrier y U :=
  Quotient.mk (ledgerSetoid y U) ledger

/-- Actual accepted original-to-constructed standing comparison and descended
answer reader. It never chooses a raw representative of a standing class. -/
def classRead (r : LedgerRole) (q : SourceQuery y U r) : StandingCarrier y U → AnswerClass y U r q :=
  fun c => standingRead
    (sourceNormalizedRead (y.boundaryFamily.answerEq U) (y.boundaryFamily.read U)) r q
    (originalToConstructedStanding (y.boundaryFamily.answerEq U) (y.boundaryFamily.read U) c)

theorem class_read_is_original_answer (ledger : SourceLedger y.roles U)
    (r : LedgerRole) (q : SourceQuery y U r) :
    classRead y U r q (standingProjection y U ledger) = normalizedRead y U ledger r q := rfl

/-- Only ledger values attained by the original presentation map are source
objects here. This image subtype asserts no ambient-ledger surjectivity. -/
abbrev AttainedLedger :=
  { ledger : SourceLedger y.roles U //
      ∃ p : y.a1.Presentation U, y.localData U p = ledger }

/-- Standing classes attained by the SAME original local source. -/
abbrev AttainedStanding :=
  { c : StandingCarrier y U //
      ∃ p : y.a1.Presentation U, standingProjection y U (y.localData U p) = c }

def localLedger (p : y.a1.Presentation U) : AttainedLedger y U :=
  ⟨y.localData U p, p, rfl⟩

/-- The output value is the quotient of the supplied attained ledger. The
image witness is eliminated only into a proof; no source preimage is selected. -/
def attainedStandingProjection (ledger : AttainedLedger y U) : AttainedStanding y U :=
  ⟨standingProjection y U ledger.val, by
    obtain ⟨p, hp⟩ := ledger.property
    exact ⟨p, congrArg (standingProjection y U) hp⟩⟩

def SourceValue : BoundarySort (SourceQuery y U) → Type
  | .presentation => y.a1.Presentation U
  | .ledger => AttainedLedger y U
  | .standing => AttainedStanding y U
  | .answer r q => AnswerClass y U r q

/-- All four actual original extraction/receiving functions, with their fixed
source types. No arbitrary callback or domain based on desired equivalence. -/
def boundaryInventory : JointInventory where
  CarrierSort := BoundarySort (SourceQuery y U)
  Value := SourceValue y U
  Name := BoundaryName (SourceQuery y U)
  arity := fun _ => 1
  input := fun g _ => inputSort g
  outputSort := outputSort
  Domain := fun _ _ => True
  output := fun g xs _ => match g with
    | .localLedger => localLedger y U (xs (0 : Fin 1))
    | .ledgerStanding => attainedStandingProjection y U (xs (0 : Fin 1))
    | .ledgerAnswer r q => normalizedRead y U (xs (0 : Fin 1)).val r q
    | .standingAnswer r q => classRead y U r q (xs (0 : Fin 1)).val
  Error := fun _ => Empty
  diagnostic := fun _ _ h => False.elim (h trivial)

def ProbeAnswer : {a : BoundarySort (SourceQuery y U)} → BoundaryProbe (SourceQuery y U) a → Type
  | _, .presentation r q => AnswerClass y U r q
  | _, .ledger r q => AnswerClass y U r q
  | _, .standing r q => AnswerClass y U r q
  | _, .answer r q => AnswerClass y U r q

def probeRead : {a : BoundarySort (SourceQuery y U)} →
    (probe : BoundaryProbe (SourceQuery y U) a) → SourceValue y U a → ProbeAnswer y U probe
  | _, .presentation r q, p => normalizedRead y U (y.localData U p) r q
  | _, .ledger r q, ledger => normalizedRead y U ledger.val r q
  | _, .standing r q, c => classRead y U r q c.val
  | _, .answer _ _, answer => answer

abbrev receivedInventory :=
  OriginalInventory (boundaryInventory y U) (BoundaryProbe (SourceQuery y U))
    (@ProbeAnswer I D y U) (@probeRead I D y U)

def sourceRelation : (a : BoundarySort (SourceQuery y U)) → Setoid (SourceValue y U a)
  | .presentation => {
      r := fun p q => (ledgerSetoid y U).r (y.localData U p) (y.localData U q)
      iseqv := ⟨fun p => (ledgerSetoid y U).refl (y.localData U p),
        fun h => (ledgerSetoid y U).symm h,
        fun h k => (ledgerSetoid y U).trans h k⟩ }
  | .ledger => {
      r := fun a b => (ledgerSetoid y U).r a.val b.val
      iseqv := ⟨fun a => (ledgerSetoid y U).refl a.val,
        fun h => (ledgerSetoid y U).symm h,
        fun h k => (ledgerSetoid y U).trans h k⟩ }
  | .standing => equalitySetoid (AttainedStanding y U)
  | .answer r q => equalitySetoid (AnswerClass y U r q)

theorem original_standing_preserves_answer (a b : SourceLedger y.roles U)
    (h : (ledgerSetoid y U).r a b) (r : LedgerRole) (q : SourceQuery y U r) :
    normalizedRead y U a r q = normalizedRead y U b r q := Quotient.sound (h r q)

/-- Primitive closure is PROVED for the constructed source-bound inventory;
the original full-program preservation conclusion is not an input field. -/
def sourcePrimitiveCongruence : PrimitiveCongruence (receivedInventory y U) where
  relation := sourceRelation y U
  observations := by
    intro a probe x z h
    cases probe with
    | presentation r q => exact original_standing_preserves_answer y U _ _ h r q
    | ledger r q => exact original_standing_preserves_answer y U _ _ h r q
    | standing r q => exact congrArg (fun c : AttainedStanding y U => classRead y U r q c.val) h
    | answer r q => exact h
  domains := by
    intro a b frame x z h
    cases frame with
    | «at» g i fixed => exact Iff.rfl
  diagnostics := by
    intro a b frame x z h hx hz
    cases frame with
    | «at» g i fixed => exact False.elim (hx trivial)
  outputs := by
    intro a b frame x z h hx hz
    cases frame with
    | «at» g i fixed =>
      have hi : i = (0 : Fin 1) :=
        Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst i
      cases g with
      | localLedger => exact h
      | ledgerStanding => exact Subtype.ext (Quotient.sound h)
      | ledgerAnswer r q => exact original_standing_preserves_answer y U _ _ h r q
      | standingAnswer r q => exact congrArg (fun c : AttainedStanding y U => classRead y U r q c.val) h

theorem ledger_kernel_iff_original_standing (a b : AttainedLedger y U) :
    Equivalent (receivedInventory y U) (a := .ledger) a b ↔ (ledgerSetoid y U).r a.val b.val := by
  constructor
  · intro h r q
    exact Quotient.exact (h (.probe (.ledger r q)))
  · intro h
    exact greatest (receivedInventory y U) (sourcePrimitiveCongruence y U) h

theorem presentation_kernel_iff_original_standing (p q : y.a1.Presentation U) :
    Equivalent (receivedInventory y U) (a := .presentation) p q ↔
      (ledgerSetoid y U).r (y.localData U p) (y.localData U q) := by
  constructor
  · intro h r a
    exact Quotient.exact (h (.probe (.presentation r a)))
  · intro h
    exact greatest (receivedInventory y U) (sourcePrimitiveCongruence y U) h

theorem ledger_program_kernel_iff_original_standing (a b : AttainedLedger y U) :
    FullProgramEquivalent (boundaryInventory y U) (BoundaryProbe (SourceQuery y U))
      (@ProbeAnswer I D y U) (@probeRead I D y U) (a := .ledger) a b ↔
      (ledgerSetoid y U).r a.val b.val :=
  (full_program_kernel_equals_pointed (boundaryInventory y U) (BoundaryProbe (SourceQuery y U))
    (@ProbeAnswer I D y U) (@probeRead I D y U) (a := .ledger) a b).trans
      (ledger_kernel_iff_original_standing y U a b)

theorem presentation_program_kernel_iff_original_standing (p q : y.a1.Presentation U) :
    FullProgramEquivalent (boundaryInventory y U) (BoundaryProbe (SourceQuery y U))
      (@ProbeAnswer I D y U) (@probeRead I D y U) (a := .presentation) p q ↔
      (ledgerSetoid y U).r (y.localData U p) (y.localData U q) :=
  (full_program_kernel_equals_pointed (boundaryInventory y U) (BoundaryProbe (SourceQuery y U))
    (@ProbeAnswer I D y U) (@probeRead I D y U) (a := .presentation) p q).trans
      (presentation_kernel_iff_original_standing y U p q)

/-- The ORIGINAL source law is used explicitly. No inference from the seven
A1 readings alone, no new whole-context law and no global assembly theorem. -/
theorem original_local_arrow_attaches (p q : y.a1.Presentation U)
    (arrow : A1SourceArrow y.a1 U U p q) :
    FullProgramEquivalent (boundaryInventory y U) (BoundaryProbe (SourceQuery y U))
      (@ProbeAnswer I D y U) (@probeRead I D y U) (a := .presentation) p q :=
  (presentation_program_kernel_iff_original_standing y U p q).mpr
    (y.localA4Compatibility U p q arrow)

/-- The actual localData→original-standing→original-answer diagram. -/
def quotientReadProgram (r : LedgerRole) (q : SourceQuery y U r) :
    Program (boundaryInventory y U) (.answer r q) [.presentation] :=
  .call .localLedger (fun _ => .reference .here)
    (.call .ledgerStanding (fun _ => .reference .here)
      (.call (.standingAnswer r q) (fun _ => .reference .here)
        (.done (.reference .here))))

def directReadProgram (r : LedgerRole) (q : SourceQuery y U r) :
    Program (boundaryInventory y U) (.answer r q) [.presentation] :=
  .call .localLedger (fun _ => .reference .here)
    (.call (.ledgerAnswer r q) (fun _ => .reference .here)
      (.done (.reference .here)))

theorem original_quotient_diagram_evaluates (p : y.a1.Presentation U)
    (r : LedgerRole) (q : SourceQuery y U r) :
    evaluateProgram (boundaryInventory y U) (quotientReadProgram y U r q) (p, ()) =
      .inr (normalizedRead y U (y.localData U p) r q) := by
  simp [quotientReadProgram, evaluateProgram, boundaryInventory, readOperand,
    readVariable, advanceFailure, classRead, standingProjection,
    localLedger, attainedStandingProjection, originalToConstructedStanding, standingRead,
    sourceNormalizedRead, normalizedRead]
  rfl

theorem original_direct_diagram_evaluates (p : y.a1.Presentation U)
    (r : LedgerRole) (q : SourceQuery y U r) :
    evaluateProgram (boundaryInventory y U) (directReadProgram y U r q) (p, ()) =
      .inr (normalizedRead y U (y.localData U p) r q) := by
  simp [directReadProgram, evaluateProgram, boundaryInventory, readOperand,
    readVariable, advanceFailure, localLedger]

theorem original_diagram_square (p : y.a1.Presentation U)
    (r : LedgerRole) (q : SourceQuery y U r) :
    evaluateProgram (boundaryInventory y U) (quotientReadProgram y U r q) (p, ()) =
      evaluateProgram (boundaryInventory y U) (directReadProgram y U r q) (p, ()) :=
  (original_quotient_diagram_evaluates y U p r q).trans
    (original_direct_diagram_evaluates y U p r q).symm

/-- All generated contexts of THIS original family, on the actual local gauge
endpoints. The same-domain arrow and full local observer law remain retained. -/
theorem every_local_boundary_program_preserves_original_comparison
    (p q : y.a1.Presentation U) (arrow : A1SourceArrow y.a1 U U p q)
    {out : (boundaryInventory y U).CarrierSort}
    (program : Program (boundaryInventory y U) out [.presentation])
    (test : Test (receivedInventory y U) out) :
    observeProgram (boundaryInventory y U) (BoundaryProbe (SourceQuery y U))
      (@ProbeAnswer I D y U) (@probeRead I D y U) program test (p, ()) =
    observeProgram (boundaryInventory y U) (BoundaryProbe (SourceQuery y U))
      (@ProbeAnswer I D y U) (@probeRead I D y U) program test (q, ()) :=
  original_local_arrow_attaches y U p q arrow program test
end OriginalSource

end AASC.SMOriginalBoundaryAttachment
