import SSMGenerationPacketInvertibility

/-! A parameter-family matrix sub-repertoire for Primitive-generation Prop.4.5.
Actual up/down/lepton matrices, intrinsic projectors and a common neutral response
are fixed by z. Weinberg and propagation leaves still take their own parameters;
the later FixedPacketUses receiver binds those parameters jointly. Source/target mismatches, bad parameter
domains and failed inverse tests are retained. Tensor/representation generators
and their field covariance remain separate receiving duties. -/

noncomputable section
namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

inductive FamilySpace where
  | quarkLeft | upRight | downRight | leptonLeft | chargedRight | leptonDual
  deriving DecidableEq, Repr

inductive FamilyValue (I : Type*) where
  | arrow (source target : FamilySpace) (matrix : Matrix I I ℂ)
  | scalar (value : ℂ)

inductive FamilyFailure where
  | parameterDomain | sourceTargetMismatch | expectedArrow | expectedEndomorphism
  | noninvertible
  deriving DecidableEq, Repr

inductive FamilyGenerator (I : Type*) [Fintype I] [DecidableEq I] where
  | up | down | chargedLepton
  | weinberg (μ v : ℝ)
  | quarkProjection (root : QuarkRoot I)
  | leptonProjection (endpoint : LeptonEndpoint I)
  | propagation (μ L E : ℝ)
  | pair (i j : I)
  | triangle (i j k : I)

abbrev FamilyResult (I : Type*) := Except FamilyFailure (FamilyValue I)

def evalFamilyGenerator (z : EdgePhases I) : FamilyGenerator I → FamilyResult I
  | .up => .ok (.arrow .upRight .quarkLeft upYukawa)
  | .down => .ok (.arrow .downRight .quarkLeft (uniformChargedFactor z))
  | .chargedLepton => .ok (.arrow .chargedRight .leptonLeft leptonYukawa)
  | .weinberg μ v => if 0 < μ ∧ 0 < v then
      .ok (.arrow .leptonLeft .leptonDual (neutralWeinbergTensor μ v))
      else .error .parameterDomain
  | .quarkProjection p => .ok (.arrow .quarkLeft .quarkLeft p.projector)
  | .leptonProjection p => .ok (.arrow .leptonLeft .leptonLeft p.projector)
  | .propagation μ L E => if 0 < μ ∧ 0 < E then
      .ok (.arrow .leptonLeft .leptonLeft (neutralFlow (boundaryTime μ L E)))
      else .error .parameterDomain
  | .pair i j => .ok (.scalar ((lineProjector i * uniformChargedResponse z *
      lineProjector j * uniformChargedResponse z).trace))
  | .triangle i j k => .ok (.scalar ((lineProjector i * uniformChargedResponse z *
      lineProjector j * uniformChargedResponse z * lineProjector k *
      uniformChargedResponse z).trace))

/-- The written left expression is tested first, then the right expression,
then their shared incidence. No failure is replaced by a downstream value. -/
def composeFamilyValues : FamilyValue I → FamilyValue I → FamilyResult I
  | .arrow s t M, .arrow r q N => if q = s then .ok (.arrow r t (M * N))
      else .error .sourceTargetMismatch
  | _, _ => .error .expectedArrow

def adjointFamilyValue : FamilyValue I → FamilyValue I
  | .arrow s t M => .arrow t s (star M)
  | .scalar c => .scalar (star c)

def traceFamilyValue : FamilyValue I → FamilyResult I
  | .arrow s t M => if s = t then .ok (.scalar M.trace)
      else .error .expectedEndomorphism
  | .scalar _ => .error .expectedArrow

def inverseFamilyValue : FamilyValue I → FamilyResult I
  | .arrow s t M => if IsUnit M then .ok (.arrow t s (Ring.inverse M))
      else .error .noninvertible
  | .scalar c => if IsUnit c then .ok (.scalar (Ring.inverse c))
      else .error .noninvertible

inductive FamilyUse (I : Type*) [Fintype I] [DecidableEq I] where
  | generator (g : FamilyGenerator I)
  | compose (left right : FamilyUse I)
  | adjoint (body : FamilyUse I)
  | trace (body : FamilyUse I)
  | inverse (body : FamilyUse I)

def evalFamilyUse (z : EdgePhases I) : FamilyUse I → FamilyResult I
  | .generator g => evalFamilyGenerator z g
  | .compose left right => match evalFamilyUse z left with
      | .error f => .error f
      | .ok l => match evalFamilyUse z right with
          | .error f => .error f
          | .ok r => composeFamilyValues l r
  | .adjoint body => match evalFamilyUse z body with
      | .error f => .error f
      | .ok value => .ok (adjointFamilyValue value)
  | .trace body => match evalFamilyUse z body with
      | .error f => .error f
      | .ok value => traceFamilyValue value
  | .inverse body => match evalFamilyUse z body with
      | .error f => .error f
      | .ok value => inverseFamilyValue value

theorem compose_first_failure (z : EdgePhases I) (left right : FamilyUse I)
    (failure : FamilyFailure) (h : evalFamilyUse z left = .error failure) :
    evalFamilyUse z (.compose left right) = .error failure := by
  simp [evalFamilyUse, h]

theorem compose_second_failure (z : EdgePhases I) (left right : FamilyUse I)
    (value : FamilyValue I) (failure : FamilyFailure)
    (hl : evalFamilyUse z left = .ok value)
    (hr : evalFamilyUse z right = .error failure) :
    evalFamilyUse z (.compose left right) = .error failure := by
  simp [evalFamilyUse, hl, hr]

theorem propagation_domain (z : EdgePhases I) (μ L E : ℝ) :
    evalFamilyGenerator z (.propagation μ L E) = .error .parameterDomain ↔
      ¬(0 < μ ∧ 0 < E) := by
  simp [evalFamilyGenerator]

theorem weinberg_domain (z : EdgePhases I) (μ v : ℝ) :
    evalFamilyGenerator z (.weinberg μ v) = .error .parameterDomain ↔
      ¬(0 < μ ∧ 0 < v) := by
  simp [evalFamilyGenerator]

theorem actual_up_inverse_success (z : EdgePhases I) :
    evalFamilyUse z (.inverse (.generator .up)) =
      .ok (.arrow .quarkLeft .upRight (Ring.inverse (upYukawa (I := I)))) := by
  simp [evalFamilyUse, evalFamilyGenerator, inverseFamilyValue, upYukawa_isUnit]

theorem actual_down_inverse_success (z : EdgePhases I) :
    evalFamilyUse z (.inverse (.generator .down)) =
      .ok (.arrow .quarkLeft .downRight (Ring.inverse (uniformChargedFactor z))) := by
  simp [evalFamilyUse, evalFamilyGenerator, inverseFamilyValue, uniformChargedFactor_isUnit]

theorem actual_neutral_channel_readout (z : EdgePhases I) (μ L E : ℝ)
    (hμ : 0 < μ) (hE : 0 < E) (i j : I) :
    evalFamilyUse z (.trace (.compose
      (.compose (.compose
        (.generator (.leptonProjection (leptonEndpointEquiv j)))
        (.generator (.propagation μ L E)))
        (.generator (.leptonProjection (leptonEndpointEquiv i))))
      (.adjoint (.generator (.propagation μ L E))))) =
      .ok (.scalar (neutralTransferProbability (boundaryTime μ L E) i j : ℂ)) := by
  simp only [evalFamilyUse, evalFamilyGenerator, hμ, hE, and_self, ↓reduceIte,
    composeFamilyValues, adjointFamilyValue, traceFamilyValue]
  rw [neutralTransferProbability_readout]

structure FamilyEvent (I : Type*) [Fintype I] [DecidableEq I] where
  expression : FamilyUse I
  outcome : FamilyResult I

def evaluateFamilyEvent (z : EdgePhases I) (e : FamilyUse I) : FamilyEvent I :=
  ⟨e, evalFamilyUse z e⟩

def appendFamilyEvent (history : List (FamilyEvent I)) (z : EdgePhases I)
    (e : FamilyUse I) : List (FamilyEvent I) := history ++ [evaluateFamilyEvent z e]

theorem appendFamilyEvent_prefix (history : List (FamilyEvent I)) (z : EdgePhases I)
    (e : FamilyUse I) : history.IsPrefix (appendFamilyEvent history z e) :=
  ⟨[evaluateFamilyEvent z e], rfl⟩

theorem appendFamilyEvent_preserves_old (history : List (FamilyEvent I))
    (z : EdgePhases I) (e : FamilyUse I) (index : Fin history.length) :
    (appendFamilyEvent history z e)[index.val]? = history[index.val]? := by
  simp [appendFamilyEvent, index.isLt]

end AASCKleinGordon.StructuralSM.GenerationPacket
