import SSMOriginalNeutralRequest

/-!
PSM2 Defs4.1--4.4, Lem4.5/Prop4.6; preferred CSP-R §§2.1--2.4;
BCRS-III Def3.1. Source-declared neutral ports and actual original partial
primitive graphs are received BEFORE effects. The canonical dependent sums
below COMPUTE the query/domain inventory and its710 receiver. No successful
history, unequal response, sector standing, factor count or finished native
inventory/comparison is an input. Original source ownership, neutrality and
completeness of declarations remain their original conditional hypotheses.
This bounded unit does not prove full lawful-comparison or diagnostic coverage,
sector standing, qualification, whole N2 or the connected root.
-/
namespace AASC.SMOriginalNeutralQueryInventory
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMWholeSourceReader AASC.SMOriginalNativeSourceBinding
  AASC.SMOriginalProbeFactory AASC.SMOriginalContextAttachment AASC.SMA4Retention
  AASC.SMOriginalNeutralRequest
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D} {k : OriginalParticleInputs y}
  {o : OriginalOwner (k := k)} {c : OriginalComposition o} {L : PSM1Operand y}

/-- Original raw neutral port declarations, indexed before candidate effects.
A whole-process source primitive stays a literal original Effect.sourceTest.
-/
structure OriginalPorts (o : OriginalOwner (k := k)) where
  AtomPort : Atom o → Type
  OperationPort : Operation o → Type

/-- Marking of an actual source-formed context. Source declarations, fixed
siblings, order and all native operands are retained; marking grants no action.
-/
inductive Marked (ports : OriginalPorts o) : {code : Code o} → Formed o c code → Type where
  | atomFixed (a : Atom o) : Marked ports (.atom a)
  | atomHole (a : Atom o) (port : ports.AtomPort a) : Marked ports (.atom a)
  | outputFixed (op : Operation o) {code : Code o} (tail : Formed o c code)
      (decl : c.Declaration op code) (marked : Marked ports tail) :
      Marked ports (.output op code tail decl)
  | outputHole (op : Operation o) (port : ports.OperationPort op)
      {code : Code o} (tail : Formed o c code) (decl : c.Declaration op code)
      (marked : Marked ports tail) : Marked ports (.output op code tail decl)

def markedPositions {ports : OriginalPorts o} {code : Code o} {formed : Formed o c code}
    (marked : Marked ports formed) : Invocation o c formed → Prop := by
  induction marked with
  | atomFixed => exact fun _ => False
  | atomHole => exact fun _ => True
  | outputFixed _op _tail _decl _marked ih => exact Sum.elim (fun _ => False) ih
  | outputHole _op _port _tail _decl _marked ih => exact Sum.elim (fun _ => True) ih

/-- The original declared experiments and inputs are received, not all freely
written trees. Comparisons refer to the whole source declaration and input.
These primitive comparison graphs precede candidate substitution and contain
no equality of completed answers or no finished ContextTransport.
-/
structure OriginalDeclarations (ports : OriginalPorts o) (c : OriginalComposition o) where
  Declaration : Type
  code : Declaration → Code o
  formed : (d : Declaration) → Formed o c (code d)
  marked : (d : Declaration) → Marked ports (formed d)
  Input : Declaration → Type
  input : (d : Declaration) → Input d → SourceFrame o.native
  FrameComparison : SourceFrame o.native → SourceFrame o.native → Type
  Comparison : (a b : Declaration) → Input a → Input b → Type
  inputComparison : ∀ {a b ia ib}, Comparison a b ia ib →
    FrameComparison (input a ia) (input b ib)

structure Parameter {ports : OriginalPorts o} (decls : OriginalDeclarations ports c) where
  declaration : decls.Declaration
  input : decls.Input declaration

def parameterRequest {ports : OriginalPorts o} (decls : OriginalDeclarations ports c)
    (p : Parameter decls) : Request o c :=
  ⟨decls.code p.declaration, decls.formed p.declaration,
    decls.input p.declaration p.input, markedPositions (decls.marked p.declaration)⟩

def neutralSource {ports : OriginalPorts o} (decls : OriginalDeclarations ports c) :
    OriginalNeutralSource o c where
  Parameter := Parameter decls
  parameter := parameterRequest decls
  FrameComparison := decls.FrameComparison
  ParameterComparison := fun a b => decls.Comparison a.declaration b.declaration a.input b.input
  inputComparison := decls.inputComparison

/-- Actual pre-effect candidate images at the SAME original observer. None of
these source formation laws asserts equality of responses or qualification.
-/
structure AtomImage {r : LedgerRole} (observer : o.observers.Observer r)
    (original : Recipe o.observers observer) where
  recipe : Recipe o.observers observer
  address : original.address = recipe.address
  kind : original.kind = recipe.kind
  operator : mechanism original.effect = mechanism recipe.effect
  order : observationOrder original.order = observationOrder recipe.order

structure OperationImage (original : Operation o) where
  operation : Operation o
  address : original.address = operation.address
  operator : mechanism original.effect = mechanism operation.effect

/-- Original PSM1/PSM2 candidates and their RAW primitive application graphs.
The native domain/execution maps are projections of actual authority, action,
extraction and persistence receipts. They are not finished profile equations.
RawStep may be empty; no existence or positive sector occupancy is assumed.
-/
structure OriginalSource (L : PSM1Operand y) (o : OriginalOwner (k := k))
    (ports : OriginalPorts o) where
  Sector : Type
  sector : Sector → OriginalCandidate L o
  SectorComparison : Sector → Sector → Type
  AtomApplication : (s : Sector) → (a : Atom o) → ports.AtomPort a → Type
  atomImage : ∀ {s a port}, AtomApplication s a port → AtomImage a.2.1 a.2.2
  OperationApplication : (s : Sector) → (op : Operation o) → ports.OperationPort op → Type
  operationImage : ∀ {s op port}, OperationApplication s op port → OperationImage op

/-- Actual source substitutions. No Domain or Execution is required to be a
query. Each changed primitive uses its original source-owned application graph;
each composite keeps the actual original target formation declaration.
-/
inductive Plug {ports : OriginalPorts o} (src : OriginalSource L o ports) (s : src.Sector) :
    {baseCode : Code o} → {base : Formed o c baseCode} → Marked ports base →
      {imageCode : Code o} → Formed o c imageCode → Type where
  | atomFixed (a : Atom o) : Plug src s (.atomFixed a) (.atom a)
  | atomHole (a : Atom o) (port : ports.AtomPort a)
      (app : src.AtomApplication s a port) :
      Plug src s (.atomHole a port) (.atom ⟨a.1,a.2.1,(src.atomImage app).recipe⟩)
  | outputFixed (op : Operation o) {baseCode imageCode : Code o}
      (base : Formed o c baseCode) (image : Formed o c imageCode)
      (baseDecl : c.Declaration op baseCode) (imageDecl : c.Declaration op imageCode)
      (marked : Marked ports base) (tail : Plug src s marked image) :
      Plug src s (.outputFixed op base baseDecl marked) (.output op imageCode image imageDecl)
  | outputHole (op : Operation o) (port : ports.OperationPort op)
      (app : src.OperationApplication s op port) {baseCode imageCode : Code o}
      (base : Formed o c baseCode) (image : Formed o c imageCode)
      (baseDecl : c.Declaration op baseCode)
      (imageDecl : c.Declaration (src.operationImage app).operation imageCode)
      (marked : Marked ports base) (tail : Plug src s marked image) :
      Plug src s (.outputHole op port base baseDecl marked)
        (.output (src.operationImage app).operation imageCode image imageDecl)

def application {ports : OriginalPorts o} {src : OriginalSource L o ports} {s : src.Sector}
    {baseCode imageCode : Code o} {base : Formed o c baseCode}
    {marked : Marked ports base} {image : Formed o c imageCode}
    (plug : Plug src s marked image) : ContextApplication base image :=
  match plug with
  | .atomFixed a => .atomFixed a
  | .atomHole a _port app =>
      .atomInput a.2.1 a.2.2 (src.atomImage app).recipe
        (src.atomImage app).address (src.atomImage app).kind
        (src.atomImage app).operator (src.atomImage app).order
  | .outputFixed op _base _image baseDecl imageDecl _marked tail =>
      .outputFixed op baseDecl imageDecl (application tail)
  | .outputHole op _port app _base _image baseDecl imageDecl _marked tail =>
      .outputInput op (src.operationImage app).operation
        (src.operationImage app).address (src.operationImage app).operator
        baseDecl imageDecl (application tail)

theorem application_selects_original_ports {ports : OriginalPorts o}
    {src : OriginalSource L o ports} {s : src.Sector}
    {baseCode imageCode : Code o} {base : Formed o c baseCode}
    {marked : Marked ports base} {image : Formed o c imageCode}
    (plug : Plug src s marked image) (pos : Invocation o c base) :
    sourceSelected (application plug) pos ↔ markedPositions marked pos := by
  induction plug with
  | atomFixed => exact Iff.rfl
  | atomHole => exact Iff.rfl
  | outputFixed _op _base _image _baseDecl _imageDecl _marked _tail ih =>
      cases pos with
      | inl u => cases u; exact Iff.rfl
      | inr p => exact ih p
  | outputHole _op _port _app _base _image _baseDecl _imageDecl _marked _tail ih =>
      cases pos with
      | inl u => cases u; exact Iff.rfl
      | inr p => exact ih p

/-- Original pointed source instance BEFORE observer-interface classification.
All raw declaration/input and candidate-substitution receipts remain indices.
Same native projections do not identify two original source instances.
-/
structure SourceInstance {ports : OriginalPorts o} (decls : OriginalDeclarations ports c)
    (src : OriginalSource L o ports) where
  sector : src.Sector
  parameter : Parameter decls
  imageCode : Code o
  image : Formed o c imageCode
  plug : Plug src sector (decls.marked parameter.declaration) image

/-- Original partial primitive graphs on the FULL original pointed incidence.
In particular, graph fibres need not factor through Recipe.Use or SourceFrame.
The native projection below keeps every original source receipt without an
injectivity assumption or an inverse raw-history lift.
-/
structure OriginalPrimitiveGraphs {ports : OriginalPorts o}
    (decls : OriginalDeclarations ports c) (src : OriginalSource L o ports) where
  RawStep : (point : SourceInstance decls src) → Invocation o c point.image → Type
  component : ∀ {point pos}, RawStep point pos →
    ComponentIncidence (src.sector point.sector) (requestedAt point.image pos)
  RawDomain : ∀ {point pos}, RawStep point pos → SourceFrame o.native → Type
  nativeDomain : ∀ {point pos} {raw : RawStep point pos} {input},
    RawDomain raw input → requestedDomain (requestedAt point.image pos) input
  RawExecution : ∀ {point pos} {raw : RawStep point pos} {input}, RawDomain raw input → Type
  nativeExecution : ∀ {point pos} {raw : RawStep point pos} {input}
    {domain : RawDomain raw input}, RawExecution domain →
      requestedExecution (requestedAt point.image pos) input (nativeDomain domain)

/-- Canonical source queries: no successful domain, execution or standing
witness is needed. Original source-family completeness remains a hypothesis.
-/
structure Question {ports : OriginalPorts o} (decls : OriginalDeclarations ports c)
    (src : OriginalSource L o ports) where
  point : SourceInstance decls src
  interface : Interface
  classReceipt : InterfaceReceipt (parameterRequest decls point.parameter) interface

def appliedQuestion {ports : OriginalPorts o} {decls : OriginalDeclarations ports c}
    {src : OriginalSource L o ports} (q : Question decls src) :
    AppliedRequest (parameterRequest decls q.point.parameter) where
  code := q.point.imageCode
  formed := q.point.image
  application := application q.point.plug
  originalHoles := application_selects_original_ports q.point.plug

/-- Original domain-test declarations are indexed by native position, not by
execution. Arbitrary extra frames are not silently added as domain questions.
RawUse is the original partial availability graph at that declared input.
-/
structure OriginalDomainTests {ports : OriginalPorts o}
    (decls : OriginalDeclarations ports c) (src : OriginalSource L o ports) where
  Test : (point : SourceInstance decls src) → Invocation o c point.image → Type
  input : ∀ {point pos}, Test point pos → SourceFrame o.native
  RawUse : ∀ {point pos}, Test point pos → Type
  nativeDomain : ∀ {point pos} {test : Test point pos}, RawUse test →
    requestedDomain (requestedAt point.image pos) (input test)
  Comparison : ∀ {left right : SourceInstance decls src} {leftPos rightPos},
    Test left leftPos → Test right rightPos → Type

structure DomainQuestion {ports : OriginalPorts o} {decls : OriginalDeclarations ports c}
    {src : OriginalSource L o ports} (tests : OriginalDomainTests decls src) where
  question : Question decls src
  position : Invocation o c question.point.image
  test : tests.Test question.point position

/-- Exact graph image, retaining every original raw domain/execution receipt.
No inverse raw lift or chosen execution is introduced.
-/
def extractionGraph {ports : OriginalPorts o} {decls : OriginalDeclarations ports c}
    {src : OriginalSource L o ports} (graphs : OriginalPrimitiveGraphs decls src)
    {point : SourceInstance decls src} {pos : Invocation o c point.image}
    (raw : graphs.RawStep point pos) (input : SourceFrame o.native)
    (domain : requestedDomain (requestedAt point.image pos) input)
    (execution : requestedExecution (requestedAt point.image pos) input domain) : Type :=
  Σ rd : graphs.RawDomain raw input, Σ re : graphs.RawExecution rd,
    PLift ((Sigma.mk (graphs.nativeDomain rd) (graphs.nativeExecution re)) = Sigma.mk domain execution)

def inventory {ports : OriginalPorts o} (decls : OriginalDeclarations ports c)
    (src : OriginalSource L o ports) (graphs : OriginalPrimitiveGraphs decls src)
    (tests : OriginalDomainTests decls src) : OriginalInventory L o c (neutralSource decls) where
  Candidate := src.Sector
  candidate := src.sector
  CandidateComparison := src.SectorComparison
  Question := Question decls src
  owner := fun q => q.point.sector
  parameter := fun q => q.point.parameter
  application := appliedQuestion
  interface := Question.interface
  originalClass := Question.classReceipt
  RawStep := fun q pos => graphs.RawStep q.point pos
  stepExtract := fun _q _pos raw input domain execution => extractionGraph graphs raw input domain execution
  stepComponent := fun _q _pos raw _selected => graphs.component raw
  DomainQuestion := DomainQuestion tests
  domainOwner := DomainQuestion.question
  domainQuestion := fun dq => ⟨dq.position,tests.input dq.test⟩
  DomainComparison := fun left right => tests.Comparison left.test right.test
  RawDomain := fun dq => tests.RawUse dq.test
  domainExtract := fun _dq raw domain => PLift (tests.nativeDomain raw = domain)

/-- Both directions use the SAME raw query witness, so coverage is exact on
this original declared family. No arbitrary legacy710 inventory is covered.
-/
theorem query_inventory_readback {ports : OriginalPorts o} (decls : OriginalDeclarations ports c)
    (src : OriginalSource L o ports) (graphs : OriginalPrimitiveGraphs decls src)
    (tests : OriginalDomainTests decls src)
    (q : Question decls src) :
    (actualRequest (inventory decls src graphs tests) q).formed = q.point.image := rfl

theorem query_input_readback {ports : OriginalPorts o} (decls : OriginalDeclarations ports c)
    (src : OriginalSource L o ports) (graphs : OriginalPrimitiveGraphs decls src)
    (tests : OriginalDomainTests decls src)
    (q : Question decls src) :
    (actualRequest (inventory decls src graphs tests) q).input =
      decls.input q.point.parameter.declaration q.point.parameter.input := rfl

/-- The native graph is inhabited EXACTLY by an original raw availability
receipt, independently of successful execution or a cause-of-failure label.
-/
theorem original_domain_inventory_exact {ports : OriginalPorts o}
    (decls : OriginalDeclarations ports c) (src : OriginalSource L o ports)
    (graphs : OriginalPrimitiveGraphs decls src) (tests : OriginalDomainTests decls src) (dq : DomainQuestion (decls := decls) tests) :
    domainSupport (inventory decls src graphs tests) dq ↔
      Nonempty (tests.RawUse dq.test) := by
  constructor
  · rintro ⟨raw,_native,_same⟩
    exact ⟨raw⟩
  · rintro ⟨raw⟩
    exact ⟨raw,tests.nativeDomain raw,⟨rfl⟩⟩

/-- Local raw DOMAIN comparison laws on the original declared tests. These
primitive graph spans do not assume the native710 domain-covariance result.
-/
structure RawDomainComparison {ports : OriginalPorts o} {decls : OriginalDeclarations ports c}
    {src : OriginalSource L o ports} (tests : OriginalDomainTests decls src)
    (left right : DomainQuestion (decls := decls) tests) where
  original : tests.Comparison left.test right.test
  Span : tests.RawUse left.test →
    tests.RawUse right.test → Type
  forth : ∀ raw : tests.RawUse left.test,
    Nonempty (Σ other : tests.RawUse right.test, Span raw other)
  back : ∀ raw : tests.RawUse right.test,
    Nonempty (Σ other : tests.RawUse left.test, Span other raw)

def domainComparison {ports : OriginalPorts o} (decls : OriginalDeclarations ports c)
    (src : OriginalSource L o ports) (graphs : OriginalPrimitiveGraphs decls src)
    (tests : OriginalDomainTests decls src)
    {left right : DomainQuestion (decls := decls) tests}
    (comparison : RawDomainComparison tests left right) :
    DomainCorrespondence (inventory decls src graphs tests) left right where
  original := comparison.original
  Span := fun l r => comparison.Span l.1 r.1
  forth := fun use => by
    obtain ⟨⟨other,span⟩⟩ := comparison.forth use.1
    exact ⟨⟨⟨other,tests.nativeDomain other,⟨rfl⟩⟩,span⟩⟩
  back := fun use => by
    obtain ⟨⟨other,span⟩⟩ := comparison.back use.1
    exact ⟨⟨⟨other,tests.nativeDomain other,⟨rfl⟩⟩,span⟩⟩

theorem declared_domain_comparison_covariance {ports : OriginalPorts o}
    (decls : OriginalDeclarations ports c) (src : OriginalSource L o ports)
    (graphs : OriginalPrimitiveGraphs decls src) (tests : OriginalDomainTests decls src) {left right : DomainQuestion (decls := decls) tests}
    (comparison : RawDomainComparison tests left right) :
    domainSupport (inventory decls src graphs tests) left ↔ domainSupport (inventory decls src graphs tests) right :=
  original_domain_covariance (inventory decls src graphs tests) (domainComparison decls src graphs tests comparison)

end AASC.SMOriginalNeutralQueryInventory
