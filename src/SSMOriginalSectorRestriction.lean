import SSMOriginalSR3ConsumerBinding
import SSMOriginalContinuationSite
import SSMOriginalNativeSourceBinding

/-!
Applied original PSM1/native-A1 common-interface restriction.
A1 Defs3.7--3.11, Props5.6/6.3; PSM1 Def4.1/Th10.5; PSM2 Def4.1.
Actual original PSM1 arrows and original native restriction receipts are
received, not created by an existence/selector assumption. Accepted687
computes the restricted preservation; this component binds its invocation
to the actual677 operand and the two original raw-transition incidences.
The target seven-tuple square is derived, not supplied.
No old BoundaryWitness is filled from the constructed source-site omega.
No raw transition equality, full probe inventory, Ksec/Kquot or S2 is claimed.
-/
namespace AASC.SMOriginalSectorRestriction
open AASC.SMA5 AASC.SMOriginalNativeSourceBinding AASC.SMOriginalContinuationSite
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}

/-- One actual original PSM1 restriction use at a recorded common interface.
The target arrow retains its ORIGINAL old witness fibre. The native ResD
receipt belongs to these source and target presentation operands. Interface,
continuation and transition-representation laws are original operation-level
fidelity inputs; they do not contain a target comparison square.
Original source interpretation, PSM1 qualification and ResD admission remain
conditional upstream inputs. No arbitrary old arrow/restriction is inhabited.
-/
structure OriginalRestrictionUse (L : PSM1Operand y)
    (o : NativeOperations (originalSiteInput y.a1))
    {U V : y.roles.Domain} (common : y.a1.Interface U V)
    (kappa : y.roles.continuation U V) where
  sourceU : y.roles.Domain
  sourceV : y.roles.Domain
  sourceLeft : L.Representative L.value sourceU
  sourceRight : L.Representative L.value sourceV
  sourceArrow : L.Arrow sourceLeft sourceRight
  targetLeft : L.Representative L.value U
  targetRight : L.Representative L.value V
  targetArrow : L.Arrow targetLeft targetRight
  native : o.ResD (L.sourceArrow sourceArrow).interface
    (L.sourceArrow sourceArrow).continuation
    (L.presentation sourceU sourceLeft) (L.presentation sourceV sourceRight)
    common kappa (L.presentation U targetLeft) (L.presentation V targetRight)
  targetInterface : (L.sourceArrow targetArrow).interface = common
  targetContinuation : (L.sourceArrow targetArrow).continuation = kappa
  rawTransition : y.roles.transition U V
  represents : y.transitionRepresents (L.sourceArrow targetArrow) rawTransition

variable {L : PSM1Operand y} {o : NativeOperations (originalSiteInput y.a1)}
  {U V : y.roles.Domain} {common : y.a1.Interface U V}
  {kappa : y.roles.continuation U V}

def originalSourceArrow (u : OriginalRestrictionUse L o common kappa) :=
  L.sourceArrow u.sourceArrow

def originalRestrictedArrow (u : OriginalRestrictionUse L o common kappa) :=
  L.sourceArrow u.targetArrow

/-- This has687's SOURCE-DEFINED omega fibre, not the old arbitrary fibre. -/
def computedRestriction (u : OriginalRestrictionUse L o common kappa) :=
  restrictArrow o (receiveOriginalArrow y.a1 (originalSourceArrow u)) u.native

def sourceReadingAt (u : OriginalRestrictionUse L o common kappa) :=
  y.a1.sourceReading common (L.presentation U u.targetLeft)

def targetReadingAt (u : OriginalRestrictionUse L o common kappa) :=
  y.a1.targetReading common (L.presentation V u.targetRight)

theorem computed_restriction_has_recorded_interface
    (u : OriginalRestrictionUse L o common kappa) :
    (computedRestriction u).interface = common ∧
      (computedRestriction u).continuation = kappa := ⟨rfl, rfl⟩

theorem original_restriction_has_recorded_interface
    (u : OriginalRestrictionUse L o common kappa) :
    (originalRestrictedArrow u).interface = common ∧
      (originalRestrictedArrow u).continuation = kappa :=
  ⟨u.targetInterface, u.targetContinuation⟩

/-- Reuse687's restriction theorem at THIS actual L.sourceArrow and THIS
native ResD receipt, rather than supply the final preservation as a field. -/
theorem invoked_original_restriction_preserves
    (u : OriginalRestrictionUse L o common kappa) :
    A1Preserves (y.a1.values common) (sourceReadingAt u) (targetReadingAt u) := by
  let view := o.restrictionView u.native
  exact restricted_preservation view.components view.source_occurrence
    view.target_occurrence (originalSourceArrow u).preserves

theorem computed_restriction_is_original_preservation
    (u : OriginalRestrictionUse L o common kappa) :
    A1Preserves (y.a1.values common) (sourceReadingAt u) (targetReadingAt u) :=
  (computedRestriction u).preserves

/-- Symmetry of the ORIGINAL five quotient comparisons and two strict
comparisons; no raw arrow/representative equality follows from these. -/
theorem original_invariants_are_symmetric (v : A1RoleValues)
    {a b : A1Reading v} (h : A1Preserves v a b) : A1Preserves v b a :=
  ⟨v.fieldEq.symm h.1, v.particleEq.symm h.2.1,
   v.quotientEq.symm h.2.2.1, v.transportEq.symm h.2.2.2.1,
   v.boundaryEq.symm h.2.2.2.2.1,
   h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.symm⟩

/-- Two actual original restriction invocations at the SAME common interface
and kappa. The alignment concerns original SOURCE readings after restriction,
as in A1's compatible-interface antecedent. It is not a target square.
Both actual raw-transition representation receipts remain in the invocations.
-/
structure CommonInvocation (L : PSM1Operand y)
    (o : NativeOperations (originalSiteInput y.a1))
    {U V : y.roles.Domain} (common : y.a1.Interface U V)
    (kappa : y.roles.continuation U V) where
  left : OriginalRestrictionUse L o common kappa
  right : OriginalRestrictionUse L o common kappa
  sourceAlignment : A1Preserves (y.a1.values common) (sourceReadingAt left) (sourceReadingAt right)

/-- A1 Prop6.3 applied at the original source: left preservation reversed,
original source alignment, then right preservation. All seven components
are derived, retaining the original strict classification/standing entries.
-/
theorem actual_common_interface_target_square
    (use : CommonInvocation L o common kappa) :
    A1Preserves (y.a1.values common) (targetReadingAt use.left) (targetReadingAt use.right) := by
  have left := invoked_original_restriction_preserves use.left
  have right := invoked_original_restriction_preserves use.right
  exact original_invariants_are_transitive _ _ _ _
    (original_invariants_are_transitive _ _ _ _
      (original_invariants_are_symmetric _ left) use.sourceAlignment) right

/-- The actual unselected-transition receiving conjunction. It keeps both
source-produced old arrows, raw transitions, representation witnesses and
the common continuation. The new target comparison is proved above; it is
never received as a new equality/compatibility hypothesis.
-/
def BackgroundTransitionSquare (use : CommonInvocation L o common kappa) : Prop :=
  (originalRestrictedArrow use.left).interface = common ∧
  (originalRestrictedArrow use.right).interface = common ∧
  (originalRestrictedArrow use.left).continuation = kappa ∧
  (originalRestrictedArrow use.right).continuation = kappa ∧
  y.transitionRepresents (originalRestrictedArrow use.left) use.left.rawTransition ∧
  y.transitionRepresents (originalRestrictedArrow use.right) use.right.rawTransition ∧
  A1Preserves (y.a1.values common) (targetReadingAt use.left) (targetReadingAt use.right)

theorem original_invocations_bind_background_transition
    (use : CommonInvocation L o common kappa) : BackgroundTransitionSquare use :=
  ⟨use.left.targetInterface, use.right.targetInterface,
   use.left.targetContinuation, use.right.targetContinuation,
   use.left.represents, use.right.represents, actual_common_interface_target_square use⟩

end AASC.SMOriginalSectorRestriction
