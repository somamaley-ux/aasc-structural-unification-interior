import SSMOriginalDiagnosticReception

/-!
CSP-R Theorem 3.5, preferred original p11: compose the original partial
graphs at their ACTUAL shared interface. The pre-result licence below is an
original source input. The joining graph is computed from the entire actual
operation output, rather than supplied as a completed comparison certificate.

This constructs the direct shared-interface branch only. An original joining
map with additional guards or an interface re-presentation retains those data;
it is not identified with this branch. Original operation fidelity, tail
comparison, authority and diagnostic laws remain their original conditional
inputs. No source existence, universal comparison coverage or failure classifier
is inferred. All source questions retain their WHOLE declaration/input/Plug.
-/
namespace AASC.SMOriginalDirectGraft
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMWholeSourceReader AASC.SMOriginalNativeSourceBinding
  AASC.SMOriginalProbeFactory AASC.SMOriginalContextAttachment AASC.SMA4Retention
  AASC.SMOriginalNeutralRequest AASC.SMOriginalNeutralQueryInventory
  AASC.SMOriginalNativeDiagnostic AASC.SMOriginalDiagnosticReception
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D} {k : OriginalParticleInputs y}
  {o : OriginalOwner (k := k)}

/-- Original licence for a direct graft, BEFORE asking for an execution.
The handoff is exactly the actual full shared interface of this source branch.
This is not a theorem about every previously supplied OriginalComposition. -/
def directComposition (licence : Operation o → Code o → Type) : OriginalComposition o where
  Declaration := licence
  handoff := fun _declaration _input _domain execution nextInput =>
    PLift (operationOutput o execution = nextInput)

variable (licence : Operation o → Code o → Type)
  {code : Code o} (op : Operation o)
  (tail : Formed o (directComposition licence) code) (declaration : licence op code)
  (input final : SourceFrame o.native)

/-- Compute the exact relational pullback, preserving the complete original
domain, authority, classified result, persistence and continuation witnesses.
An element is not selected from an uninhabited action graph. -/
def graftHistoryEquiv :
    History o (directComposition licence) (.output op code tail declaration) input final ≃
      (Σ domain : OperationDomain o op input,
        Σ execution : OperationExecution o domain,
          History o (directComposition licence) tail (operationOutput o execution) final) where
  toFun := by
    rintro ⟨domain,execution,nextInput,⟨same⟩,rest⟩
    cases same
    exact ⟨domain,execution,rest⟩
  invFun := fun packet =>
    ⟨packet.1,packet.2.1,operationOutput o packet.2.1,⟨rfl⟩,packet.2.2⟩
  left_inv := by
    rintro ⟨domain,execution,nextInput,⟨same⟩,rest⟩
    cases same
    rfl
  right_inv := by
    rintro ⟨domain,execution,rest⟩
    rfl

/-- The SAME pullback with every candidate extraction receipt retained at its
actual prefix input. It does not replace the source history by a native one. -/
def sourceGraftHistoryEquiv
    (steps : StepData (.output op code tail declaration)) :
    SourceHistory (.output op code tail declaration) steps input final ≃
      (Σ domain : OperationDomain o op input,
        Σ execution : OperationExecution o domain,
          steps (Sum.inl ()) input domain execution ×
            SourceHistory tail (tailSteps op tail declaration steps)
              (operationOutput o execution) final) where
  toFun := by
    rintro ⟨domain,execution,step,nextInput,⟨same⟩,rest⟩
    cases same
    exact ⟨domain,execution,step,rest⟩
  invFun := fun packet =>
    ⟨packet.1,packet.2.1,packet.2.2.1,operationOutput o packet.2.1,⟨rfl⟩,packet.2.2.2⟩
  left_inv := by
    rintro ⟨domain,execution,step,nextInput,⟨same⟩,rest⟩
    cases same
    rfl
  right_inv := by
    rintro ⟨domain,execution,step,rest⟩
    rfl

/-- This is a domain statement about actual partial HISTORY support. Original
pre-use admission and diagnostic status remain separate source operations. -/
theorem source_graft_history_domain_exact
    (steps : StepData (.output op code tail declaration)) :
    Nonempty (Σ last : SourceFrame o.native,
      SourceHistory (.output op code tail declaration) steps input last) ↔
    Nonempty (Σ domain : OperationDomain o op input,
      Σ execution : OperationExecution o domain,
        steps (Sum.inl ()) input domain execution ×
          Σ last : SourceFrame o.native,
            SourceHistory tail (tailSteps op tail declaration steps)
              (operationOutput o execution) last) := by
  constructor
  · rintro ⟨⟨last,history⟩⟩
    let packet := sourceGraftHistoryEquiv licence op tail declaration input last steps history
    exact ⟨⟨packet.1,packet.2.1,packet.2.2.1,last,packet.2.2.2⟩⟩
  · rintro ⟨⟨domain,execution,step,last,rest⟩⟩
    exact ⟨⟨last,(sourceGraftHistoryEquiv licence op tail declaration input last steps).symm
      ⟨domain,execution,step,rest⟩⟩⟩

theorem source_graft_answer_is_tail_answer
    (steps : StepData (.output op code tail declaration))
    (history : SourceHistory (.output op code tail declaration) steps input final) :
    sourceAnswer (.output op code tail declaration) steps history =
      sourceAnswer tail (tailSteps op tail declaration steps)
        (sourceGraftHistoryEquiv licence op tail declaration input final steps history).2.2.2 := by
  rcases history with ⟨domain,execution,step,nextInput,⟨same⟩,rest⟩
  cases same
  rfl

section PrimitiveGraft
variable (P : SourceFrame o.native → SourceFrame o.native → Type)
  {leftOp rightOp : Operation o}
  {leftSteps : OperationStepData leftOp} {rightSteps : OperationStepData rightOp}
  (operations : OperationCorrespondence P leftOp rightOp leftSteps rightSteps)
  {leftCode rightCode : Code o}
  (leftDeclaration : licence leftOp leftCode) (rightDeclaration : licence rightOp rightCode)

/-- The missing handoff laws are DERIVED from the original primitive output
law at the literal shared interface. Neither handoff direction is an input. -/
def graftHandoffCorrespondence :
    HandoffCorrespondence (c := directComposition licence) P operations
      leftDeclaration rightDeclaration where
  forth := by
    intro inputLeft inputRight compared leftUse rightUse matched nextLeft continued
    rcases continued with ⟨same⟩
    cases same
    exact ⟨⟨operationOutput o rightUse.2.1,⟨rfl⟩,operations.output matched⟩⟩
  back := by
    intro inputLeft inputRight compared leftUse rightUse matched nextRight continued
    rcases continued with ⟨same⟩
    cases same
    exact ⟨⟨operationOutput o leftUse.2.1,⟨rfl⟩,operations.output matched⟩⟩
end PrimitiveGraft

/-- Actual induction step for source-licensed direct grafts. Primitive operation
and tail fidelity are original inputs; a completed output-context comparison is
constructed using the computed handoff, rather than assumed. -/
def graftContextTransport
    (P : SourceFrame o.native → SourceFrame o.native → Type)
    {leftOp rightOp : Operation o} {leftCode rightCode : Code o}
    {left : Formed o (directComposition licence) leftCode}
    {right : Formed o (directComposition licence) rightCode}
    {leftDeclaration : licence leftOp leftCode} {rightDeclaration : licence rightOp rightCode}
    (leftSteps : StepData (.output leftOp leftCode left leftDeclaration))
    (rightSteps : StepData (.output rightOp rightCode right rightDeclaration))
    (operations : OperationCorrespondence P leftOp rightOp
      (headSteps leftOp left leftDeclaration leftSteps)
      (headSteps rightOp right rightDeclaration rightSteps))
    (tailTransport : ContextTransport P left (tailSteps leftOp left leftDeclaration leftSteps)
      right (tailSteps rightOp right rightDeclaration rightSteps)) :
    ContextTransport P (.output leftOp leftCode left leftDeclaration) leftSteps
      (.output rightOp rightCode right rightDeclaration) rightSteps :=
  .output leftSteps rightSteps operations
    (graftHandoffCorrespondence licence P operations leftDeclaration rightDeclaration) tailTransport

section OriginalQuestions
variable {L : PSM1Operand y} {ports : OriginalPorts o}
  {decls : OriginalDeclarations ports (directComposition licence)}
  {src : OriginalSource L o ports}

/-- The actual WHOLE declared query. The parameter and Plug are supplied by
the original source; a whole declaration is not synthesized from a tail query.
No source standing, domain or successful history is granted by this constructor. -/
def outputQuestion (sector : src.Sector) (parameter : Parameter decls)
    {next : Code o} (operation : Operation o)
    (formed : Formed o (directComposition licence) next) (declared : licence operation next)
    (plug : Plug src sector (decls.marked parameter.declaration)
      (.output operation next formed declared))
    (interface : Interface)
    (receipt : InterfaceReceipt (parameterRequest decls parameter) interface) :
    Question decls src where
  point := ⟨sector,parameter,.output operation next,.output operation next formed declared,plug⟩
  interface := interface
  classReceipt := receipt

variable (graphs : OriginalPrimitiveGraphs decls src) (tests : OriginalDomainTests decls src)
  (M : CompositeDiagnosticPrimitive (o := o) (c := directComposition licence))
  (F : OriginalDiagnosticAction M (decls := decls) (src := src))
  (leftSector rightSector : src.Sector) (leftParameter rightParameter : Parameter decls)
  {leftCode rightCode : Code o} (leftOp rightOp : Operation o)
  (leftTail : Formed o (directComposition licence) leftCode)
  (rightTail : Formed o (directComposition licence) rightCode)
  (leftDeclaration : licence leftOp leftCode) (rightDeclaration : licence rightOp rightCode)
  (leftPlug : Plug src leftSector (decls.marked leftParameter.declaration)
    (.output leftOp leftCode leftTail leftDeclaration))
  (rightPlug : Plug src rightSector (decls.marked rightParameter.declaration)
    (.output rightOp rightCode rightTail rightDeclaration))
  (leftInterface rightInterface : Interface)
  (leftReceipt : InterfaceReceipt (parameterRequest decls leftParameter) leftInterface)
  (rightReceipt : InterfaceReceipt (parameterRequest decls rightParameter) rightInterface)



variable (arrow : F.Arrow (outputQuestion licence leftSector leftParameter leftOp leftTail leftDeclaration leftPlug leftInterface leftReceipt) (outputQuestion licence rightSector rightParameter rightOp rightTail rightDeclaration rightPlug rightInterface rightReceipt))
  (operations : OperationCorrespondence decls.FrameComparison leftOp rightOp
    (headSteps leftOp leftTail leftDeclaration (candidateSteps (inventory decls src graphs tests) (outputQuestion licence leftSector leftParameter leftOp leftTail leftDeclaration leftPlug leftInterface leftReceipt)))
    (headSteps rightOp rightTail rightDeclaration (candidateSteps (inventory decls src graphs tests) (outputQuestion licence rightSector rightParameter rightOp rightTail rightDeclaration rightPlug rightInterface rightReceipt))))
  (tailTransport : ContextTransport decls.FrameComparison
    leftTail (tailSteps leftOp leftTail leftDeclaration (candidateSteps (inventory decls src graphs tests) (outputQuestion licence leftSector leftParameter leftOp leftTail leftDeclaration leftPlug leftInterface leftReceipt)))
    rightTail (tailSteps rightOp rightTail rightDeclaration (candidateSteps (inventory decls src graphs tests) (outputQuestion licence rightSector rightParameter rightOp rightTail rightDeclaration rightPlug rightInterface rightReceipt))))

/-- Bind the computed graft and the accepted717 diagnostic receiver to the
SAME complete711 queries. No OriginalQuestionComparison or handoff law is an input.
This is not a qualification transfer between independently constructed points. -/
def originalGraftQuestionComparison :
    OriginalQuestionComparison (inventory decls src graphs tests) (compositeStatuses M) (outputQuestion licence leftSector leftParameter leftOp leftTail leftDeclaration leftPlug leftInterface leftReceipt) (outputQuestion licence rightSector rightParameter rightOp rightTail rightDeclaration rightPlug rightInterface rightReceipt) where
  candidate := F.sector arrow
  parameter := F.parameter arrow
  context := graftContextTransport licence decls.FrameComparison (candidateSteps (inventory decls src graphs tests) (outputQuestion licence leftSector leftParameter leftOp leftTail leftDeclaration leftPlug leftInterface leftReceipt)) (candidateSteps (inventory decls src graphs tests) (outputQuestion licence rightSector rightParameter rightOp rightTail rightDeclaration rightPlug rightInterface rightReceipt))
    operations tailTransport
  diagnostic := diagnosticCorrespondence M F arrow graphs tests

/-- Complete boundary and recorded-diagnostic covariance for this ORIGINAL
direct-graft branch. Status is never classified by successful-history support.
This supplies no coverage theorem for other original joins or opaque labels. -/
theorem original_graft_boundary_and_diagnostic_covariance
    (answer : Answer o (directComposition licence) (outputQuestion licence leftSector leftParameter leftOp leftTail leftDeclaration leftPlug leftInterface leftReceipt).point.image)
    {a : Status o (directComposition licence) (compositeStatuses M) (outputQuestion licence leftSector leftParameter leftOp leftTail leftDeclaration leftPlug leftInterface leftReceipt).point.image}
    {b : Status o (directComposition licence) (compositeStatuses M) (outputQuestion licence rightSector rightParameter rightOp rightTail rightDeclaration rightPlug rightInterface rightReceipt).point.image}
    (span : originalValueSpan M F arrow a b) :
    (restrictedBoundary (inventory decls src graphs tests) (outputQuestion licence leftSector leftParameter leftOp leftTail leftDeclaration leftPlug leftInterface leftReceipt) answer ↔
      restrictedBoundary (inventory decls src graphs tests) (outputQuestion licence rightSector rightParameter rightOp rightTail rightDeclaration rightPlug rightInterface rightReceipt)
        (contextAnswerEquiv decls.FrameComparison
          (graftContextTransport licence decls.FrameComparison (candidateSteps (inventory decls src graphs tests) (outputQuestion licence leftSector leftParameter leftOp leftTail leftDeclaration leftPlug leftInterface leftReceipt)) (candidateSteps (inventory decls src graphs tests) (outputQuestion licence rightSector rightParameter rightOp rightTail rightDeclaration rightPlug rightInterface rightReceipt))
            operations tailTransport) answer)) ∧
    (reported (compositeStatuses M) (outputQuestion licence leftSector leftParameter leftOp leftTail leftDeclaration leftPlug leftInterface leftReceipt) (Quotient.mk _ a) ↔
      reported (compositeStatuses M) (outputQuestion licence rightSector rightParameter rightOp rightTail rightDeclaration rightPlug rightInterface rightReceipt) (Quotient.mk _ b)) := by
  constructor
  · exact original_question_boundary_covariance (inventory decls src graphs tests) (compositeStatuses M)
      (originalGraftQuestionComparison licence graphs tests M F leftSector rightSector
        leftParameter rightParameter leftOp rightOp leftTail rightTail leftDeclaration
        rightDeclaration leftPlug rightPlug leftInterface rightInterface leftReceipt
        rightReceipt arrow operations tailTransport) answer
  · exact source_primitive_diagnostic_covariance M F arrow graphs tests span

end OriginalQuestions
end AASC.SMOriginalDirectGraft
