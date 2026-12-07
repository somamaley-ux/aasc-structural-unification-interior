import SSMOriginalBoundaryProgram212

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalNeutralField213

open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.GradedGauge
open AASC.SMOriginalNetworkCoverage AASC.SMOriginalNeutralContextTransport
open AASC.SMOriginalNeutralMixedHistory AASC.SMOriginalNeutralField
open AASC.SMOriginalNeutralReceipt AASC.SMOriginalNeutralSourceInputs
open AASC.SMA5 AASC.SMOriginalNeutralCanonicalCore

variable {I : Type} [Fintype I] [DecidableEq I]
variable (z : EdgePhases I) (p : OriginalFamilyParameters)

private theorem stepSuccess {out : SourceSort} {Γ : List SourceSort} {g : SourceName I}
    (ports : (i : Fin (sourceInputs g).length) →
      Operand (sourceInventory z p) Γ ((sourceInputs g).get i))
    (next : Program (sourceInventory z p) out (sourceOutput g :: Γ))
    (env : Environment (sourceInventory z p) Γ)
    (value : SourceValue z p (sourceOutput g))
    (success : sourceResult z p g (fun i => readOperand (ports i) env) = .ok value) :
    evaluateProgram (sourceInventory z p) (.call g ports next) env =
      advanceFailure (evaluateProgram (sourceInventory z p) next (value, env)) := by
  classical
  let J := sourceInventory z p
  let args : SourceArgs z p g := fun i => readOperand (ports i) env
  have domain : J.Domain g args := ⟨value, success⟩
  have output : J.output g args domain = value :=
    Except.ok.inj ((resultValue_readback _ domain).symm.trans success)
  change (if dom : J.Domain g args then
    advanceFailure (evaluateProgram J next (J.output g args dom, env))
    else .inl (0, ⟨g, J.diagnostic g args dom⟩)) = _
  rw [dif_pos domain, output]

def neutralFieldLawProgram : Program (sourceInventory z p) .law [] :=
  .call .neutralLaw (fun i => Fin.elim0 i) (.done (.reference .here))

theorem neutral_field_law_program_exact :
    evaluateProgram (sourceInventory z p) (out := SourceSort.law) (neutralFieldLawProgram z p) () =
      .inr (neutralField p) := by
  unfold neutralFieldLawProgram
  erw [stepSuccess z p (out := .law) (Γ := []) (g := .neutralLaw)
    (fun i => Fin.elim0 i) _ () (neutralField p) rfl]
  rfl

private def projectionPorts :
    (k : Fin (sourceInputs (.lawProjection : SourceName I)).length) →
      Operand (sourceInventory z p) [.law] ((sourceInputs (.lawProjection : SourceName I)).get k) :=
  fun k => Fin.cases (.reference .here) (fun j => Fin.elim0 j) k

private def backgroundPorts :
    (k : Fin (sourceInputs (.backgroundEvaluation : SourceName I)).length) →
      Operand (sourceInventory z p) [.law, .law]
        ((sourceInputs (.backgroundEvaluation : SourceName I)).get k) :=
  fun k => Fin.cases (.reference .here) (fun j => Fin.elim0 j) k

private def probePorts (i j : I) :
    (k : Fin (sourceInputs (.massProbe i j)).length) →
      Operand (sourceInventory z p) [.background, .law, .law]
        ((sourceInputs (.massProbe i j)).get k) :=
  fun k => Fin.cases (.reference .here) (fun l => Fin.elim0 l) k

/-- The original field response, evaluated at an arbitrary pair of native mass
indices. Each stage reads the actual result of its predecessor. -/
def neutralFieldMassProgram (i j : I) : Program (sourceInventory z p) .scalar [] :=
  .call .neutralLaw (fun k => Fin.elim0 k)
    (.call .lawProjection (projectionPorts z p)
      (.call .backgroundEvaluation (backgroundPorts z p)
        (.call (.massProbe i j) (probePorts z p i j) (.done (.reference .here)))))

theorem neutral_field_mass_program_exact (i j : I) :
    evaluateProgram (sourceInventory z p) (out := SourceSort.scalar)
      (neutralFieldMassProgram z p i j) () = .inr (recoveredMass z p i j) := by
  let law := neutralField (I := I) p
  let projected := originalOddProjection I law
  let background := fieldBackground (I := I) p
  unfold neutralFieldMassProgram
  erw [stepSuccess z p (out := .scalar) (Γ := []) (g := .neutralLaw)
    (fun k => Fin.elim0 k) _ () law rfl]
  erw [stepSuccess z p (out := .scalar) (Γ := [.law]) (g := .lawProjection)
    (projectionPorts z p) _ (law, ()) projected rfl]
  erw [stepSuccess z p (out := .scalar) (Γ := [.law, .law]) (g := .backgroundEvaluation)
    (backgroundPorts z p) _ (projected, law, ()) background rfl]
  erw [stepSuccess z p (out := .scalar) (Γ := [.background, .law, .law]) (g := .massProbe i j)
    (probePorts z p i j) _ (background, projected, law, ())
    (neutralMassProbe I i j background) rfl]
  change Sum.inr (neutralMassProbe I i j background) = Sum.inr (recoveredMass z p i j)
  simp only [recoveredMass, rootedObservedMass, AASC.SMOriginalNeutralComparison.root_index_apply, background]

private theorem appendSuccessfulEvent (a : Permissions.{0,0,0,0,0} z p)
    (xs : List (Event z p a)) (event : Event z p a)
    (success : eventFailure z p a event = none) (pos : Nat) :
    firstFailureFrom z p a pos (xs ++ [event]) = firstFailureFrom z p a pos xs := by
  induction xs generalizing pos with
  | nil => simp only [List.nil_append, firstFailureFrom, success]
  | cons head tail ih =>
    cases h : eventFailure z p a head with
    | none => simpa only [List.cons_append, firstFailureFrom, h] using ih (pos + 1)
    | some f => simp only [List.cons_append, firstFailureFrom, h]

variable {U : Type} {D : U} {y : OriginalYD U D} {owner : y.a1.Presentation y.target}

/-- Issue the event solely through the original finite-copy field gate at its
own packet and inherited owner. -/
def formedNeutralFieldCall (entry : SourceEntry y owner) (formed : entry.CopyDomain I z p) :
    NativeCall z p (permissions entry.inherited z p) :=
  .field (entry.fieldFormation I z p formed)

def formedNeutralFieldAuthority (entry : SourceEntry y owner) (formed : entry.CopyDomain I z p) :
    programAuthority (sourceInventory z p)
      (sourcePermission z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p))
      (neutralFieldLawProgram z p) () := by
  classical
  unfold neutralFieldLawProgram
  rw [programAuthority]
  refine ⟨entry.fieldFormation I z p formed, ?_⟩
  split <;> exact ()

theorem formed_neutral_field_response_exact (entry : SourceEntry y owner)
    (formed : entry.CopyDomain I z p) (prior : History z p (permissions entry.inherited z p)) :
    let permission := entry.fieldFormation I z p formed
    let response := evaluateField z p permission
    entries z p (permissions entry.inherited z p)
      (.append prior (formedNeutralFieldCall z p entry formed)) =
      entries z p (permissions entry.inherited z p) prior ++ [.field response] ∧
    response.permission = permission ∧
    evaluateProgram (sourceInventory z p) (out := SourceSort.law) (neutralFieldLawProgram z p) () =
      .inr response.law ∧
    (∀ i j, evaluateProgram (sourceInventory z p) (out := SourceSort.scalar)
      (neutralFieldMassProgram z p i j) () = .inr (response.mass i j)) ∧
    response.mass = neutralMajoranaMass p.massScale ∧
    firstFailureFrom z p (permissions entry.inherited z p) 0
      (entries z p (permissions entry.inherited z p)
        (.append prior (formedNeutralFieldCall z p entry formed))) =
      firstFailureFrom z p (permissions entry.inherited z p) 0
        (entries z p (permissions entry.inherited z p) prior) := by
  dsimp only
  refine ⟨rfl, rfl, neutral_field_law_program_exact z p, neutral_field_mass_program_exact z p,
    entire_mass_recovered z p, ?_⟩
  exact appendSuccessfulEvent z p _ _ _ rfl 0

end AASC.SMOriginalNeutralField213

#check AASC.SMOriginalNeutralField213.neutralFieldLawProgram
#print axioms AASC.SMOriginalNeutralField213.neutralFieldLawProgram
#check AASC.SMOriginalNeutralField213.neutral_field_law_program_exact
#print axioms AASC.SMOriginalNeutralField213.neutral_field_law_program_exact
#check AASC.SMOriginalNeutralField213.neutralFieldMassProgram
#print axioms AASC.SMOriginalNeutralField213.neutralFieldMassProgram
#check AASC.SMOriginalNeutralField213.neutral_field_mass_program_exact
#print axioms AASC.SMOriginalNeutralField213.neutral_field_mass_program_exact
#check AASC.SMOriginalNeutralField213.formedNeutralFieldCall
#print axioms AASC.SMOriginalNeutralField213.formedNeutralFieldCall
#check AASC.SMOriginalNeutralField213.formedNeutralFieldAuthority
#print axioms AASC.SMOriginalNeutralField213.formedNeutralFieldAuthority
#check AASC.SMOriginalNeutralField213.formed_neutral_field_response_exact
#print axioms AASC.SMOriginalNeutralField213.formed_neutral_field_response_exact
