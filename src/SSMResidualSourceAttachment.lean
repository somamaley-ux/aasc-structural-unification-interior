import SSMOriginalBoundaryAttachment

/-! Original same-occurrence A5/A6/PSM6 attachment to625/626.
The native reduction is the accepted616 construction, whose RepRaw is the actual
NativeRep. Source formation/assembly and residual reduction are computed from
ONE witnessed Occurrence. Original Type-valued response receipts stay retained.
True domains below describe only these receiving/extraction/quotient readers on
witnessed objects; no response is selected on arbitrary unqualified requests.
Source and residual answer families remain DIFFERENT: lawful reduction may
change response. No residual normal form recovers source standing or history.
Original source meaning, complete supplied observer families, A5 assembly
admission and A6 reduction laws remain explicit conditional premises. No
unconditional occupancy, global physical authority, full RedRep, Mraw or root.
-/
namespace AASC.SMResidualSourceAttachment
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMOriginalAlgebraImage AASC.SMNativeA6Incidence
  AASC.SMOriginalTargetInventory AASC.SMOriginalNetworkCoverage
set_option autoImplicit false
set_option maxHeartbeats 1500000

inductive SourceSort (SQ RQ : LedgerRole → Type) where
  | occurrence | formation | ledger | sourceClass | residual | normal
  | sourceAnswer (role : LedgerRole) (query : SQ role)
  | residualAnswer (role : LedgerRole) (query : RQ role)

inductive SourceName (SQ RQ : LedgerRole → Type) where
  | formation | assemble | sourceClass
  | sourceAnswer (role : LedgerRole) (query : SQ role)
  | classAnswer (role : LedgerRole) (query : SQ role)
  | reduce | normalize
  | residualAnswer (role : LedgerRole) (query : RQ role)
  | normalAnswer (role : LedgerRole) (query : RQ role)

def inputSort {SQ RQ : LedgerRole → Type} : SourceName SQ RQ → SourceSort SQ RQ
  | .formation => .occurrence
  | .assemble => .formation
  | .sourceClass => .ledger
  | .sourceAnswer _ _ => .ledger
  | .classAnswer _ _ => .sourceClass
  | .reduce => .occurrence
  | .normalize => .residual
  | .residualAnswer _ _ => .residual
  | .normalAnswer _ _ => .normal

def outputSort {SQ RQ : LedgerRole → Type} : SourceName SQ RQ → SourceSort SQ RQ
  | .formation => .formation
  | .assemble => .ledger
  | .sourceClass => .sourceClass
  | .sourceAnswer r q | .classAnswer r q => .sourceAnswer r q
  | .reduce => .residual
  | .normalize => .normal
  | .residualAnswer r q | .normalAnswer r q => .residualAnswer r q

inductive SourceProbe (SQ RQ : LedgerRole → Type) : SourceSort SQ RQ → Type where
  | occurrenceSource (r : LedgerRole) (q : SQ r) : SourceProbe SQ RQ .occurrence
  | occurrenceResidual (r : LedgerRole) (q : RQ r) : SourceProbe SQ RQ .occurrence
  | formation (r : LedgerRole) (q : SQ r) : SourceProbe SQ RQ .formation
  | ledger (r : LedgerRole) (q : SQ r) : SourceProbe SQ RQ .ledger
  | sourceClass (r : LedgerRole) (q : SQ r) : SourceProbe SQ RQ .sourceClass
  | residual (r : LedgerRole) (q : RQ r) : SourceProbe SQ RQ .residual
  | normal (r : LedgerRole) (q : RQ r) : SourceProbe SQ RQ .normal
  | sourceAnswer (r : LedgerRole) (q : SQ r) : SourceProbe SQ RQ (.sourceAnswer r q)
  | residualAnswer (r : LedgerRole) (q : RQ r) : SourceProbe SQ RQ (.residualAnswer r q)

section AssembledSource
variable {I : Type} {D : I} (y : OriginalYD I D)
abbrev SourceQuery := y.boundaryFamily.Query y.target
abbrev SourceAnswer (r : LedgerRole) (q : SourceQuery y r) :=
  Quotient (y.boundaryFamily.answerEq y.target r q)
def sourceSetoid : Setoid (SourceLedger y.roles y.target) :=
  originalStandingSetoid (y.boundaryFamily.answerEq y.target) (y.boundaryFamily.read y.target)
abbrev SourceClass := Quotient (sourceSetoid y)
def sourceRead (ledger : SourceLedger y.roles y.target) (r : LedgerRole) (q : SourceQuery y r) :
    SourceAnswer y r q := AASC.SMOriginalBoundaryAttachment.normalizedRead y y.target ledger r q
def sourceProjection (ledger : SourceLedger y.roles y.target) : SourceClass y :=
  Quotient.mk (sourceSetoid y) ledger
def sourceClassRead (r : LedgerRole) (q : SourceQuery y r) : SourceClass y → SourceAnswer y r q :=
  AASC.SMOriginalBoundaryAttachment.classRead y y.target r q
variable (assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target)
abbrev AssemblyLedger :=
  { ledger : SourceLedger y.roles y.target // ∃ f : Formation y, assemble f.1 f.2 = ledger }
abbrev AssemblyClass :=
  { c : SourceClass y // ∃ f : Formation y, sourceProjection y (assemble f.1 f.2) = c }
def assembledLedger (f : Formation y) : AssemblyLedger y assemble := ⟨assemble f.1 f.2,f,rfl⟩
def assembledClass (ledger : AssemblyLedger y assemble) : AssemblyClass y assemble :=
  ⟨sourceProjection y ledger.val, by
    obtain ⟨f,hf⟩ := ledger.property
    exact ⟨f,congrArg (sourceProjection y) hf⟩⟩
end AssembledSource

section NativeSource
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k} {src : Programmes R}
  (G : NativeFamily src) {b : BaselineTypes y} {s : VacuumSchema y b}
  {v : VacuumContext s}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  (n : SourceInputs G b s v assemble) (w : ResidualSchema (reduction G n))

abbrev P := reduction G n
abbrev ResidualAnswer (r : LedgerRole) (q : w.Query r) := Quotient (w.answerEq r q)

def residualReadDirect (x : ResidualImage (P G n)) (r : LedgerRole) (q : w.Query r) :
    ResidualAnswer G n w r q := Quotient.mk (w.answerEq r q) (w.read x.1 r q)

def SourceValue : SourceSort (SourceQuery y) w.Query → Type
  | .occurrence => Occurrence (P G n)
  | .formation => Formation y
  | .ledger => AssemblyLedger y assemble
  | .sourceClass => AssemblyClass y assemble
  | .residual => ResidualImage (P G n)
  | .normal => ResidualNormalForm (P G n) w
  | .sourceAnswer r q => SourceAnswer y r q
  | .residualAnswer r q => ResidualAnswer G n w r q

/-- Every output is an actual original map, or its proved quotient reader.
No arbitrary interpreter or desired comparison square is received. -/
def sourceInventory : JointInventory where
  CarrierSort := SourceSort (SourceQuery y) w.Query
  Value := SourceValue G n w
  Name := SourceName (SourceQuery y) w.Query
  arity := fun _ => 1
  input := fun g _ => inputSort g
  outputSort := outputSort
  Domain := fun _ _ => True
  output := fun g xs _ => match g with
    | .formation => (xs (0 : Fin 1)).input
    | .assemble => assembledLedger y assemble (xs (0 : Fin 1))
    | .sourceClass => assembledClass y assemble (xs (0 : Fin 1))
    | .sourceAnswer r q => sourceRead y (xs (0 : Fin 1)).val r q
    | .classAnswer r q => sourceClassRead y r q (xs (0 : Fin 1)).val
    | .reduce => presentResidual (P G n) (xs (0 : Fin 1))
    | .normalize => normalizeResidual (P G n) w (xs (0 : Fin 1))
    | .residualAnswer r q => residualReadDirect G n w (xs (0 : Fin 1)) r q
    | .normalAnswer r q => residualRead (P G n) w r q (xs (0 : Fin 1))
  Error := fun _ => Empty
  diagnostic := fun _ _ h => False.elim (h trivial)

def ProbeAnswer : {a : SourceSort (SourceQuery y) w.Query} → SourceProbe (SourceQuery y) w.Query a → Type
  | _, .occurrenceSource r q | _, .formation r q | _, .ledger r q
    | _, .sourceClass r q | _, .sourceAnswer r q => SourceAnswer y r q
  | _, .occurrenceResidual r q | _, .residual r q | _, .normal r q
    | _, .residualAnswer r q => ResidualAnswer G n w r q

def probeRead : {a : SourceSort (SourceQuery y) w.Query} →
    (probe : SourceProbe (SourceQuery y) w.Query a) → SourceValue G n w a → ProbeAnswer G n w probe
  | _, .occurrenceSource r q, o => sourceRead y (assemble o.input.1 o.input.2) r q
  | _, .occurrenceResidual r q, o => residualReadDirect G n w (presentResidual (P G n) o) r q
  | _, .formation r q, f => sourceRead y (assemble f.1 f.2) r q
  | _, .ledger r q, x => sourceRead y x.val r q
  | _, .sourceClass r q, c => sourceClassRead y r q c.val
  | _, .residual r q, x => residualReadDirect G n w x r q
  | _, .normal r q, c => residualRead (P G n) w r q c
  | _, .sourceAnswer _ _, answer => answer
  | _, .residualAnswer _ _, answer => answer

abbrev receivedInventory := OriginalInventory (sourceInventory G n w)
  (SourceProbe (SourceQuery y) w.Query) (@ProbeAnswer I D y k R src G b s v assemble n w)
  (@probeRead I D y k R src G b s v assemble n w)

def residualSetoid : Setoid (ResidualImage (P G n)) where
  r := fun x z => ResidualStanding (P G n) w x.1 z.1
  iseqv := ⟨fun x => (originalStandingSetoid w.answerEq w.read).refl x.1,
    fun h => (originalStandingSetoid w.answerEq w.read).symm h,
    fun h h' => (originalStandingSetoid w.answerEq w.read).trans h h'⟩

def sourceRelation : (a : SourceSort (SourceQuery y) w.Query) → Setoid (SourceValue G n w a)
  | .occurrence => {
      r := fun x z => (sourceSetoid y).r (assemble x.input.1 x.input.2) (assemble z.input.1 z.input.2) ∧
        (residualSetoid G n w).r (presentResidual (P G n) x) (presentResidual (P G n) z)
      iseqv := ⟨fun _ => ⟨(sourceSetoid y).refl _,(residualSetoid G n w).refl _⟩,
        fun h => ⟨(sourceSetoid y).symm h.1,(residualSetoid G n w).symm h.2⟩,
        fun h h' => ⟨(sourceSetoid y).trans h.1 h'.1,(residualSetoid G n w).trans h.2 h'.2⟩⟩ }
  | .formation => {
      r := fun x z => (sourceSetoid y).r (assemble x.1 x.2) (assemble z.1 z.2)
      iseqv := ⟨fun _ => (sourceSetoid y).refl _,fun h => (sourceSetoid y).symm h,
        fun h h' => (sourceSetoid y).trans h h'⟩ }
  | .ledger => {
      r := fun x z => (sourceSetoid y).r x.val z.val
      iseqv := ⟨fun _ => (sourceSetoid y).refl _,fun h => (sourceSetoid y).symm h,
        fun h h' => (sourceSetoid y).trans h h'⟩ }
  | .sourceClass => AASC.SMOriginalBoundaryAttachment.equalitySetoid _
  | .residual => residualSetoid G n w
  | .normal => AASC.SMOriginalBoundaryAttachment.equalitySetoid _
  | .sourceAnswer _ _ => AASC.SMOriginalBoundaryAttachment.equalitySetoid _
  | .residualAnswer _ _ => AASC.SMOriginalBoundaryAttachment.equalitySetoid _

theorem source_answer_preserved (x z : SourceLedger y.roles y.target)
    (h : (sourceSetoid y).r x z) (r : LedgerRole) (q : SourceQuery y r) :
    sourceRead y x r q = sourceRead y z r q := Quotient.sound (h r q)

theorem residual_answer_preserved (x z : ResidualImage (P G n))
    (h : (residualSetoid G n w).r x z) (r : LedgerRole) (q : w.Query r) :
    residualReadDirect G n w x r q = residualReadDirect G n w z r q := Quotient.sound (h r q)

def sourcePrimitiveCongruence : PrimitiveCongruence (receivedInventory G n w) where
  relation := sourceRelation G n w
  observations := by
    intro a probe x z h
    cases probe with
    | occurrenceSource r q => exact source_answer_preserved _ _ h.1 r q
    | occurrenceResidual r q => exact residual_answer_preserved G n w _ _ h.2 r q
    | formation r q => exact source_answer_preserved _ _ h r q
    | ledger r q => exact source_answer_preserved _ _ h r q
    | sourceClass r q => exact congrArg (fun c : AssemblyClass y assemble => sourceClassRead y r q c.val) h
    | residual r q => exact residual_answer_preserved G n w _ _ h r q
    | normal r q => exact congrArg (residualRead (P G n) w r q) h
    | sourceAnswer r q => exact h
    | residualAnswer r q => exact h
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
      have hi : i = (0 : Fin 1) := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst i
      cases g with
      | formation => exact h.1
      | assemble => exact h
      | sourceClass => exact Subtype.ext (Quotient.sound h)
      | sourceAnswer r q => exact source_answer_preserved _ _ h r q
      | classAnswer r q => exact congrArg (fun c : AssemblyClass y assemble => sourceClassRead y r q c.val) h
      | reduce => exact h.2
      | normalize => exact (residual_normal_form_exact (P G n) w _ _).mpr h
      | residualAnswer r q => exact residual_answer_preserved G n w _ _ h r q
      | normalAnswer r q => exact congrArg (residualRead (P G n) w r q) h

/-- Exact kernel for the ATTACHED source-plus-residual family. This does not
identify every original CSP comparison or equate before/after answer sorts. -/
theorem occurrence_kernel_exact (x z : Occurrence (P G n)) :
    Equivalent (receivedInventory G n w) (a := .occurrence) x z ↔
      (sourceSetoid y).r (assemble x.input.1 x.input.2) (assemble z.input.1 z.input.2) ∧
      ResidualStanding (P G n) w (reducedDatum (P G n) x) (reducedDatum (P G n) z) := by
  constructor
  · intro h
    constructor
    · intro r q; exact Quotient.exact (h (.probe (.occurrenceSource r q)))
    · intro r q; exact Quotient.exact (h (.probe (.occurrenceResidual r q)))
  · intro h
    exact greatest (receivedInventory G n w) (sourcePrimitiveCongruence G n w) h

theorem occurrence_program_kernel_exact (x z : Occurrence (P G n)) :
    FullProgramEquivalent (sourceInventory G n w) (SourceProbe (SourceQuery y) w.Query)
      (@ProbeAnswer I D y k R src G b s v assemble n w)
      (@probeRead I D y k R src G b s v assemble n w) (a := .occurrence) x z ↔
      (sourceSetoid y).r (assemble x.input.1 x.input.2) (assemble z.input.1 z.input.2) ∧
      ResidualStanding (P G n) w (reducedDatum (P G n) x) (reducedDatum (P G n) z) :=
  (full_program_kernel_equals_pointed (sourceInventory G n w) (SourceProbe (SourceQuery y) w.Query)
    (@ProbeAnswer I D y k R src G b s v assemble n w)
    (@probeRead I D y k R src G b s v assemble n w) (a := .occurrence) x z).trans
      (occurrence_kernel_exact G n w x z)

/-- The actual native scoped response supplies this identity, not a new
matching field or reconstructed history. -/
theorem same_native_formation (o : Occurrence (P G n)) :
    o.input = o.representation.formation := every_occurrence_keeps_its_own_original_formation G n o

/-- Original physical source admission and original A6 quotient stability are
retained inputs. The resulting generated-program equality is DERIVED here. -/
theorem original_source_choice_attaches (physicalAdmission : OriginalAssemblyStanding y assemble)
    (laws : ReductionLaws (P G n) w) (c : SourceChoiceChange (P G n)) :
    FullProgramEquivalent (sourceInventory G n w) (SourceProbe (SourceQuery y) w.Query)
      (@ProbeAnswer I D y k R src G b s v assemble n w)
      (@probeRead I D y k R src G b s v assemble n w) (a := .occurrence)
      (leftOccurrence c.probe) (rightOccurrence c.probe) := by
  apply (occurrence_program_kernel_exact G n w _ _).mpr
  have hs := physicalAdmission c.source
  exact ⟨hs,laws.quotientStable c.probe hs⟩

def sourceDirectProgram (r : LedgerRole) (q : SourceQuery y r) :
    Program (sourceInventory G n w) (.sourceAnswer r q) [.occurrence] :=
  .call .formation (fun _ => .reference .here)
    (.call .assemble (fun _ => .reference .here)
      (.call (.sourceAnswer r q) (fun _ => .reference .here) (.done (.reference .here))))
def sourceQuotientProgram (r : LedgerRole) (q : SourceQuery y r) :
    Program (sourceInventory G n w) (.sourceAnswer r q) [.occurrence] :=
  .call .formation (fun _ => .reference .here)
    (.call .assemble (fun _ => .reference .here)
      (.call .sourceClass (fun _ => .reference .here)
        (.call (.classAnswer r q) (fun _ => .reference .here) (.done (.reference .here)))))
def residualDirectProgram (r : LedgerRole) (q : w.Query r) :
    Program (sourceInventory G n w) (.residualAnswer r q) [.occurrence] :=
  .call .reduce (fun _ => .reference .here)
    (.call (.residualAnswer r q) (fun _ => .reference .here) (.done (.reference .here)))
def residualNormalProgram (r : LedgerRole) (q : w.Query r) :
    Program (sourceInventory G n w) (.residualAnswer r q) [.occurrence] :=
  .call .reduce (fun _ => .reference .here)
    (.call .normalize (fun _ => .reference .here)
      (.call (.normalAnswer r q) (fun _ => .reference .here) (.done (.reference .here))))

theorem source_direct_evaluates (o : Occurrence (P G n)) (r : LedgerRole) (q : SourceQuery y r) :
    evaluateProgram (sourceInventory G n w) (sourceDirectProgram G n w r q) (o,()) =
      .inr (sourceRead y (assemble o.input.1 o.input.2) r q) := by
  simp [sourceDirectProgram,evaluateProgram,sourceInventory,readOperand,readVariable,
    advanceFailure,assembledLedger]
theorem source_quotient_evaluates (o : Occurrence (P G n)) (r : LedgerRole) (q : SourceQuery y r) :
    evaluateProgram (sourceInventory G n w) (sourceQuotientProgram G n w r q) (o,()) =
      .inr (sourceRead y (assemble o.input.1 o.input.2) r q) := by
  simp [sourceQuotientProgram,evaluateProgram,sourceInventory,readOperand,readVariable,
    advanceFailure,assembledLedger,assembledClass,sourceClassRead,sourceProjection,
    AASC.SMOriginalBoundaryAttachment.classRead,AASC.SMOriginalBoundaryAttachment.normalizedRead,
    sourceRead,originalToConstructedStanding,standingRead,sourceNormalizedRead]
  rfl

theorem source_diagram_commutes (o : Occurrence (P G n)) (r : LedgerRole) (q : SourceQuery y r) :
    evaluateProgram (sourceInventory G n w) (sourceQuotientProgram G n w r q) (o,()) =
      evaluateProgram (sourceInventory G n w) (sourceDirectProgram G n w r q) (o,()) :=
  (source_quotient_evaluates G n w o r q).trans (source_direct_evaluates G n w o r q).symm

theorem residual_direct_evaluates (o : Occurrence (P G n)) (r : LedgerRole) (q : w.Query r) :
    evaluateProgram (sourceInventory G n w) (residualDirectProgram G n w r q) (o,()) =
      .inr (residualReadDirect G n w (presentResidual (P G n) o) r q) := by
  simp [residualDirectProgram,evaluateProgram,sourceInventory,readOperand,readVariable,advanceFailure]
theorem residual_normal_evaluates (o : Occurrence (P G n)) (r : LedgerRole) (q : w.Query r) :
    evaluateProgram (sourceInventory G n w) (residualNormalProgram G n w r q) (o,()) =
      .inr (residualReadDirect G n w (presentResidual (P G n) o) r q) := by
  simp [residualNormalProgram,evaluateProgram,sourceInventory,readOperand,readVariable,
    advanceFailure,residualRead,normalizeResidual,standingRead,residualReadDirect,sourceNormalizedRead]
  rfl

theorem residual_diagram_commutes (o : Occurrence (P G n)) (r : LedgerRole) (q : w.Query r) :
    evaluateProgram (sourceInventory G n w) (residualNormalProgram G n w r q) (o,()) =
      evaluateProgram (sourceInventory G n w) (residualDirectProgram G n w r q) (o,()) :=
  (residual_normal_evaluates G n w o r q).trans (residual_direct_evaluates G n w o r q).symm
end NativeSource
end AASC.SMResidualSourceAttachment
