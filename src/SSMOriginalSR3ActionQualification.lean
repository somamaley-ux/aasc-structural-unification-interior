import SSMOriginalSR3NativeObservation

/-! PSM3 Def4.2, Eq(3)--(5), Th6.1/Th13.1; SR3 Def8.1 Kact.

The counted Action family below is CONSTRUCTED from the actual retained
original action operands. Its algebraic operator is the original RawActions
component at that exact source use, not an independent rho or a finished
compatibility field. Source authority and the earlier qualified PSM1/PSM3
interpretation remain original conditional inputs. In particular these
argument sorts do not certify a Group/Lie structure by their names.

The rest of the original inventory, product incidence, C/Z/V and preparation
are retained on the same source. No qualification is transferred from an old
native point. This unit derives the fixed ACTION clause on its constructed
source image; the other fifteen clauses, full comparison and fresh S3 remain
open. No output-alpha lift, result selector or universal operation license is
introduced.
-/
namespace AASC.SMOriginalSR3ActionQualification
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMContextAlgebraicReader
  AASC.SMOriginalSR3CarrierIncidence AASC.SMOriginalSR3SourceExtraction
  AASC.SMOriginalSR3OperationObservation AASC.SMOriginalSR3NativeObservation
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R) (x : AlgRefInput p)

inductive ActionKind where
  | transition | transport | loop

/-- Before-result original operands, including the unchanged neutral request.
The native use retains the A1 arrow, A2 TransportCall or A3 standing residue. -/
structure OriginalActionSlot where
  input : SourceSite (programme p)
  target : SourceSite (programme p)
  inputContext : ClassifiedContext k input.val.1 input.val.2
  outputContext : ClassifiedContext k target.val.1 target.val.2
  use : AASC.SMOriginalPSM3ActionBinding.OriginalUse p input target
  role : LedgerRole
  query : p.AD role

def OriginalActionSlot.kind (u : OriginalActionSlot p) : ActionKind :=
  let classify {input target : SourceSite (programme p)}
      (use : AASC.SMOriginalPSM3ActionBinding.OriginalUse p input target) : ActionKind :=
    match use with
    | .transition _ _ _ => .transition
    | .transport _ _ _ => .transport
    | .loop _ => .loop
  classify u.use

/-- The counted native operation is formed from the original action use.
There is no independently supplied OperationDeclaration or algebraic action. -/
def actionDeclaration (a : x.carriers.AlgebraIndex) (u : OriginalActionSlot p) :
    OperationDeclaration p x a where
  input := u.input
  target := u.target
  inputContext := u.inputContext
  outputContext := u.outputContext
  role := u.role
  query := u.query
  use := .action u.use

def originalOperator (a : x.carriers.AlgebraIndex) (u : OriginalActionSlot p) :=
  x.actions.operation a u.input u.inputContext u.target u.use u.outputContext

theorem counted_operator_is_original_component
    (a : x.carriers.AlgebraIndex) (u : OriginalActionSlot p) :
    OperationDeclaration.algebraic p x a (actionDeclaration p x a u) =
      originalOperator p x a u := rfl

/-- The actual retained source operation carries its ORIGINAL algebraic
licence before filtering. This is raw source data, not a Kact proof. It imposes
neither per-input availability nor native success/output-alpha existence. -/
structure LicensedActionSlot (a : x.carriers.AlgebraIndex) where
  slot : OriginalActionSlot p
  licence : (originalOperator p x a slot).License

/-- The original qualified PSM1 arguments interpreted by the retained PSM3
operator AND its actual licence. Uninvoked families can remain empty. -/
structure OriginalActionArguments (a : x.carriers.AlgebraIndex) where
  TransitionArgument : Type
  transition : TransitionArgument →
    {u : LicensedActionSlot p x a // u.slot.kind = .transition}
  FirstOrderArgument : Type
  firstOrder : FirstOrderArgument →
    {u : LicensedActionSlot p x a // u.slot.kind = .transport}
  HolonomyArgument : Type
  holonomy : HolonomyArgument →
    {u : LicensedActionSlot p x a // u.slot.kind = .loop}

def ActionCode (a : x.carriers.AlgebraIndex) (args : OriginalActionArguments p x a) : Type :=
  Sum args.TransitionArgument (Sum args.FirstOrderArgument args.HolonomyArgument)

def actionSlot (a : x.carriers.AlgebraIndex) (args : OriginalActionArguments p x a) :
    ActionCode p x a args → OriginalActionSlot p
  | .inl z => (args.transition z).val.slot
  | .inr (.inl z) => (args.firstOrder z).val.slot
  | .inr (.inr z) => (args.holonomy z).val.slot

/-- Literal original licence of the SAME counted operator/argument, not a new
arbitrary licence supplied later to a conditional realization theorem. -/
def countedLicence (a : x.carriers.AlgebraIndex) (args : OriginalActionArguments p x a)
    (code : ActionCode p x a args) : (originalOperator p x a (actionSlot p x a args code)).License :=
  match code with
  | .inl z => (args.transition z).val.licence
  | .inr (.inl z) => (args.firstOrder z).val.licence
  | .inr (.inr z) => (args.holonomy z).val.licence

/-- Fixed original action realization condition at the actual invocation.
All original neutral queries, native domain/result graphs and the computed
algebraic value are retained. This is a definition, not a received flag. -/
def ActionAtLicence (a : x.carriers.AlgebraIndex) (o : OperationDeclaration p x a)
    (license : (OperationDeclaration.algebraic p x a o).License) : Prop :=
  ∀ (e : R.E o.input.val.1 o.input.val.2) (value : x.carriers.V a o.input),
    x.carriers.alpha a o.input e value →
    ((OperationDeclaration.algebraic p x a o).domain license value ↔
      Nonempty (Σ result : R.E o.target.val.1 o.target.val.2,
        actionGraph R (ownedCall p x o.use) e result)) ∧
    (∀ available result, actionGraph R (ownedCall p x o.use) e result →
      ∀ r q, (replyEq p r q).r
        (read p ⟨o.target.val.1,o.target.val.2,o.outputContext,result⟩ r q)
        ((OperationDeclaration.algebraic p x a o).WV license
          ((OperationDeclaration.algebraic p x a o).action license value available) r q))

/-- The earlier generic per-licence law is retained separately. The counted
source condition below uses the actual original countedLicence instead. -/
def ActionRealizes (a : x.carriers.AlgebraIndex) (o : OperationDeclaration p x a) : Prop :=
  ∀ licence, ActionAtLicence p x a o licence

theorem original_action_laws_derive_fixed_condition
    (a : x.carriers.AlgebraIndex) (u : OriginalActionSlot p) :
    ActionRealizes p x a (actionDeclaration p x a u) := by
  intro license e value alpha
  refine ⟨x.actionLaws.domain a u.input u.inputContext u.target u.use
    u.outputContext license e value alpha, ?_⟩
  intro available result graph r q
  exact x.actionLaws.witness a u.input u.inputContext u.target u.use
    u.outputContext license e value alpha available result graph r q

/-- Native availability is a relation; no native result is selected and no
realization of every possible result is manufactured. -/
theorem admitted_action_has_original_result_relation
    (a : x.carriers.AlgebraIndex) (u : OriginalActionSlot p)
    (license : (originalOperator p x a u).License)
    (e : R.E u.input.val.1 u.input.val.2) (value : x.carriers.V a u.input)
    (alpha : x.carriers.alpha a u.input e value)
    (available : (originalOperator p x a u).domain license value) :
    Nonempty (Σ result : R.E u.target.val.1 u.target.val.2,
      actionGraph R (AASC.SMOriginalPSM3ActionBinding.nativeCall p u.inputContext u.use)
        e result) :=
  ((original_action_laws_derive_fixed_condition p x a u license e value alpha).1).mp available

def algebraicResultProfile (a : x.carriers.AlgebraIndex) (u : OriginalActionSlot p)
    (license : (originalOperator p x a u).License) (value : x.carriers.V a u.input)
    (available : (originalOperator p x a u).domain license value) :=
  fun (r : LedgerRole) (q : p.AD r) => Quotient.mk (replyEq p r q)
    ((originalOperator p x a u).WV license
      ((originalOperator p x a u).action license value available) r q)

theorem every_actual_action_result_has_computed_witness
    (a : x.carriers.AlgebraIndex) (u : OriginalActionSlot p)
    (license : (originalOperator p x a u).License)
    (e : R.E u.input.val.1 u.input.val.2) (value : x.carriers.V a u.input)
    (alpha : x.carriers.alpha a u.input e value)
    (available : (originalOperator p x a u).domain license value)
    (result : R.E u.target.val.1 u.target.val.2)
    (graph : actionGraph R
      (AASC.SMOriginalPSM3ActionBinding.nativeCall p u.inputContext u.use) e result) :
    nativeProfile p ⟨u.target.val.1,u.target.val.2,u.outputContext,result⟩ =
      algebraicResultProfile p x a u license value available := by
  funext r q
  exact Quotient.sound
    ((original_action_laws_derive_fixed_condition p x a u license e value alpha).2
      available result graph r q)

variable (g : SourceContext x.carriers)
  {Z : Type} {C : AbelianRefinement (SourceChargeSite p x g)}
  {F : OriginalResidualCarriers (sourcePreparation g) Z}
  {full : OriginalFullV (sourcePreparation g) Z F}

/-- Remaining raw original families. No Action field is received here: the
actual counted Action family is constructed from OriginalActionArguments.
These unchanged raw families do NOT certify the other SR3 clauses. -/
structure NonActionInventory (a : x.carriers.AlgebraIndex)
    (schema : OriginalZSchema p x g C Z) where
  Sub : Type
  sub : Sub → SubcarrierDeclaration p x a
  Sum : Type
  sum : Sum → SumDeclaration p x a
  Tensor : Type
  tensor : Tensor → TensorDeclaration p x a
  Dual : Type
  dual : Dual → DualDeclaration p x a
  Asymmetric : Type
  asymmetric : Asymmetric → AsymmetricDeclaration p x a
  Dimension : Type
  dimension : Dimension → DimensionDeclaration p x a
  Multiplicity : Type
  multiplicity : Multiplicity → MultiplicityDeclaration p (x.carriers.CarrierAt a)
  Charge : Type
  charge : Charge → ChargeDeclaration p x g a C
  Anomaly : Type
  anomaly : Anomaly → AnomalyDeclaration p x g C schema full.sourceZ
  Residual : Type
  residual : Residual → ResidualDeclaration p x g
  Vacuum : Type
  vacuum : Vacuum → VacuumDeclaration p x g
  Deformation : Type
  deformation : Deformation → DeformationDeclaration p x g
  Parameter : Type
  parameter : Parameter → ParameterDeclaration p x g

def sourceDeclarations (a : x.carriers.AlgebraIndex)
    (args : OriginalActionArguments p x a) {schema : OriginalZSchema p x g C Z}
    (rest : NonActionInventory p x g (full := full) a schema) :
    Declarations p x a g C schema full.sourceZ where
  Action := ActionCode p x a args
  action := fun code => actionDeclaration p x a (actionSlot p x a args code)
  Sub := rest.Sub
  sub := rest.sub
  Sum := rest.Sum
  sum := rest.sum
  Tensor := rest.Tensor
  tensor := rest.tensor
  Dual := rest.Dual
  dual := rest.dual
  Asymmetric := rest.Asymmetric
  asymmetric := rest.asymmetric
  Dimension := rest.Dimension
  dimension := rest.dimension
  Multiplicity := rest.Multiplicity
  multiplicity := rest.multiplicity
  Charge := rest.Charge
  charge := rest.charge
  Anomaly := rest.Anomaly
  anomaly := rest.anomaly
  Residual := rest.Residual
  residual := rest.residual
  Vacuum := rest.Vacuum
  vacuum := rest.vacuum
  Deformation := rest.Deformation
  deformation := rest.deformation
  Parameter := rest.Parameter
  parameter := rest.parameter

/-- Original raw same-source inventory and product incidence BEFORE filtering.
No FullSource, Kact, fresh native point or comparison equation is received. -/
structure OriginalSourceInventory where
  earlier : EarlierInputs p x g
  anomalySchema : OriginalZSchema p x g C Z
  arguments : (a : x.carriers.AlgebraIndex) → OriginalActionArguments p x a
  remaining : (a : x.carriers.AlgebraIndex) →
    NonActionInventory p x g (full := full) a anomalySchema
  ProductIncident : (sector : earlier.SectorLedger) →
    (product : earlier.ProductStatus sector) →
    (coupled : earlier.CoupledLedger sector) → (a : x.carriers.AlgebraIndex) →
    Feature p x a g (sourceDeclarations p x g a (arguments a) (remaining a)) →
    earlier.ProductRole sector product coupled → Type

variable (source : OriginalSourceInventory p x g (C := C) (full := full))

def nativeFullSource : FullSource p x g C full where
  earlier := source.earlier
  anomalySchema := source.anomalySchema
  declarations := fun a => sourceDeclarations p x g a (source.arguments a) (source.remaining a)
  ProductIncident := source.ProductIncident

theorem counted_action_family_is_entire_original_operand_sum (a : x.carriers.AlgebraIndex) :
    ((nativeFullSource p x g source).declarations a).Action =
      ActionCode p x a (source.arguments a) := rfl

theorem counted_action_is_literal_source_use (a : x.carriers.AlgebraIndex)
    (code : ActionCode p x a (source.arguments a)) :
    ((nativeFullSource p x g source).declarations a).action code =
      actionDeclaration p x a (actionSlot p x a (source.arguments a) code) := rfl

/-- Fixed Kact on the actual constructed, complete counted Action family.
Its condition is extensional in all actual original domains and witnesses. -/
def fixedKact (a : x.carriers.AlgebraIndex) : Prop :=
  ∀ code : ((nativeFullSource p x g source).declarations a).Action,
    ActionAtLicence p x a (((nativeFullSource p x g source).declarations a).action code)
      (countedLicence p x a (source.arguments a) code)

theorem constructed_source_satisfies_fixed_Kact (a : x.carriers.AlgebraIndex) :
    fixedKact p x g source a := by
  intro code
  exact original_action_laws_derive_fixed_condition p x a
    (actionSlot p x a (source.arguments a) code)
    (countedLicence p x a (source.arguments a) code)

/-- This is the original receiving predicate ONLY on this recorded source
image. It is not the whole fifteen-clause OriginalQualifications family. -/
def imageKact
    (b : ProductData (sourceModules (nativeFullSource p x g source)))
    (r : RepresentationData (sourceModules (nativeFullSource p x g source))) : Prop :=
  r = projectRepresentation (sourceModules (nativeFullSource p x g source)) b ∧
    fixedKact p x g source b.A.val

theorem original_action_clause_holds_on_constructed_image
    (b : ProductData (sourceModules (nativeFullSource p x g source))) :
    imageKact p x g source b
      (projectRepresentation (sourceModules (nativeFullSource p x g source)) b) :=
  ⟨rfl,constructed_source_satisfies_fixed_Kact p x g source b.A.val⟩

theorem action_clause_does_not_qualify_off_image
    (b : ProductData (sourceModules (nativeFullSource p x g source)))
    (r : RepresentationData (sourceModules (nativeFullSource p x g source)))
    (h : imageKact p x g source b r) :
    r = projectRepresentation (sourceModules (nativeFullSource p x g source)) b := h.1

end AASC.SMOriginalSR3ActionQualification
