import SSMGenerationTransportedHistories

/-! Original Prop.4.5 family-use reception with mass/vacuum parameters fixed
jointly for the entire packet. Unlike the parameter-family syntax, there is no
constructor that can supply a new mass scale or Higgs vacuum at a leaf. -/

noncomputable section
namespace AASCKleinGordon.StructuralSM.GenerationPacket

variable {I : Type*} [Fintype I] [DecidableEq I]

structure OriginalFamilyParameters where
  massScale : ℝ
  vacuum : ℝ
  massScale_pos : 0 < massScale
  vacuum_pos : 0 < vacuum

inductive OriginalFamilyGenerator (I : Type*) [Fintype I] [DecidableEq I] where
  | up | down | chargedLepton | weinberg
  | quarkProjection (root : QuarkRoot I)
  | leptonProjection (endpoint : LeptonEndpoint I)
  | propagation (L E : ℝ)
  | pair (i j : I)
  | triangle (i j k : I)

def originalGeneratorFamily (p : OriginalFamilyParameters) :
    OriginalFamilyGenerator I → FamilyGenerator I
  | .up => .up
  | .down => .down
  | .chargedLepton => .chargedLepton
  | .weinberg => .weinberg p.massScale p.vacuum
  | .quarkProjection r => .quarkProjection r
  | .leptonProjection r => .leptonProjection r
  | .propagation L E => .propagation p.massScale L E
  | .pair i j => .pair i j
  | .triangle i j k => .triangle i j k

inductive OriginalFamilyUse (I : Type*) [Fintype I] [DecidableEq I] where
  | generator (g : OriginalFamilyGenerator I)
  | compose (left right : OriginalFamilyUse I)
  | adjoint (body : OriginalFamilyUse I)
  | trace (body : OriginalFamilyUse I)
  | inverse (body : OriginalFamilyUse I)

def originalUseFamily (p : OriginalFamilyParameters) : OriginalFamilyUse I → FamilyUse I
  | .generator g => .generator (originalGeneratorFamily p g)
  | .compose left right => .compose (originalUseFamily p left) (originalUseFamily p right)
  | .adjoint body => .adjoint (originalUseFamily p body)
  | .trace body => .trace (originalUseFamily p body)
  | .inverse body => .inverse (originalUseFamily p body)

def familyGeneratorParameters (p : OriginalFamilyParameters) : FamilyGenerator I → Prop
  | .weinberg μ v => μ = p.massScale ∧ v = p.vacuum
  | .propagation μ _ _ => μ = p.massScale
  | _ => True

def familyUseGenerators : FamilyUse I → List (FamilyGenerator I)
  | .generator g => [g]
  | .compose left right => familyUseGenerators left ++ familyUseGenerators right
  | .adjoint body => familyUseGenerators body
  | .trace body => familyUseGenerators body
  | .inverse body => familyUseGenerators body

theorem originalGenerator_same_parameters (p : OriginalFamilyParameters)
    (g : OriginalFamilyGenerator I) :
    familyGeneratorParameters p (originalGeneratorFamily p g) := by
  cases g <;> simp [familyGeneratorParameters, originalGeneratorFamily]

theorem originalUse_all_leaves_same_parameters (p : OriginalFamilyParameters)
    (e : OriginalFamilyUse I) :
    ∀ g ∈ familyUseGenerators (originalUseFamily p e), familyGeneratorParameters p g := by
  induction e with
  | generator g =>
    simpa [originalUseFamily, familyUseGenerators] using originalGenerator_same_parameters p g
  | compose left right hl hr =>
    intro g hg
    simp only [originalUseFamily, familyUseGenerators, List.mem_append] at hg
    exact hg.elim (hl g) (hr g)
  | adjoint body h => exact h
  | trace body h => exact h
  | inverse body h => exact h

def evalOriginalFamilyUse (z : EdgePhases I) (p : OriginalFamilyParameters)
    (e : OriginalFamilyUse I) : FamilyResult I := evalFamilyUse z (originalUseFamily p e)

def evalOriginalFamilyUseInBasis (z : EdgePhases I) (p : OriginalFamilyParameters)
    (F : FamilyBasis I) (e : OriginalFamilyUse I) : FamilyResult I :=
  evalFamilyUseInBasis z F (originalUseFamily p e)

theorem original_family_coordinate_covariance (z : EdgePhases I)
    (p : OriginalFamilyParameters) (F : FamilyBasis I) (e : OriginalFamilyUse I) :
    evalOriginalFamilyUseInBasis z p F e = reexpressFamilyResult F (evalOriginalFamilyUse z p e) :=
  generated_family_coordinate_covariance z F (originalUseFamily p e)

theorem original_propagation_energy_domain (z : EdgePhases I)
    (p : OriginalFamilyParameters) (L E : ℝ) :
    evalOriginalFamilyUse z p (.generator (.propagation L E)) = .error .parameterDomain ↔
      E ≤ 0 := by
  simp [evalOriginalFamilyUse, originalUseFamily, originalGeneratorFamily,
    evalFamilyUse, evalFamilyGenerator, p.massScale_pos, not_lt]

structure OriginalFamilyEvent (I : Type*) [Fintype I] [DecidableEq I] where
  expression : OriginalFamilyUse I
  outcome : FamilyResult I

def evaluateOriginalFamilyEvent (z : EdgePhases I) (p : OriginalFamilyParameters)
    (e : OriginalFamilyUse I) : OriginalFamilyEvent I := ⟨e, evalOriginalFamilyUse z p e⟩

inductive OriginalFamilyHistory (z : EdgePhases I) (p : OriginalFamilyParameters) where
  | empty
  | append (previous : OriginalFamilyHistory z p) (expression : OriginalFamilyUse I)

def originalFamilyEntries (z : EdgePhases I) (p : OriginalFamilyParameters) :
    OriginalFamilyHistory z p → List (OriginalFamilyEvent I)
  | .empty => []
  | .append previous e => originalFamilyEntries z p previous ++ [evaluateOriginalFamilyEvent z p e]

theorem originalFamilyHistory_append_prefix (z : EdgePhases I)
    (p : OriginalFamilyParameters) (history : OriginalFamilyHistory z p) (e : OriginalFamilyUse I) :
    (originalFamilyEntries z p history).IsPrefix
      (originalFamilyEntries z p (.append history e)) := ⟨[evaluateOriginalFamilyEvent z p e], rfl⟩

theorem originalFamilyHistory_all_leaves_same_parameters (z : EdgePhases I)
    (p : OriginalFamilyParameters) (history : OriginalFamilyHistory z p)
    (event : OriginalFamilyEvent I) (_h : event ∈ originalFamilyEntries z p history) :
    ∀ g ∈ familyUseGenerators (originalUseFamily p event.expression),
      familyGeneratorParameters p g := originalUse_all_leaves_same_parameters p event.expression

theorem originalFamilyHistory_every_outcome_actual (z : EdgePhases I)
    (p : OriginalFamilyParameters) (history : OriginalFamilyHistory z p)
    (event : OriginalFamilyEvent I) (h : event ∈ originalFamilyEntries z p history) :
    event.outcome = evalOriginalFamilyUse z p event.expression := by
  induction history with
  | empty => simp [originalFamilyEntries] at h
  | append previous e ih =>
    simp only [originalFamilyEntries, List.mem_append, List.mem_singleton] at h
    rcases h with hp | he
    · exact ih hp
    · subst event
      rfl

end AASCKleinGordon.StructuralSM.GenerationPacket
