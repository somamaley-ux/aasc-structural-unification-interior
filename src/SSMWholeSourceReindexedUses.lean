import SSMAnonymousNeutralRoot
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Actual change of family alphabet for ONE FIXED original packet. Every matrix
is pulled along the marking; no uniform packet is recomputed using a different
enumeration of its new alphabet. Composition, adjoint, trace, partial inversion,
their source/target tests and their first failures use the actual transported
operands. This is the declared matrix grammar, not a full source admission. -/

noncomputable section
namespace AASCKleinGordon.StructuralSM.WholeSource
open GenerationPacket Matrix Classical
open scoped BigOperators
variable {I J K : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def matrixMap (mark : I ≃ J) : Matrix I I ℂ ≃ₐ[ℂ] Matrix J J ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ mark

@[simp] theorem matrixMap_entry (mark : I ≃ J) (M : Matrix I I ℂ) (i j : I) :
    matrixMap mark M (mark i) (mark j) = M i j := by simp [matrixMap]

theorem matrixMap_star (mark : I ≃ J) (M : Matrix I I ℂ) :
    star (matrixMap mark M) = matrixMap mark (star M) := rfl

theorem matrixMap_trace (mark : I ≃ J) (M : Matrix I I ℂ) :
    (matrixMap mark M).trace = M.trace := by
  unfold Matrix.trace
  exact Equiv.sum_comp mark.symm (fun i => M i i)

theorem matrixMap_isUnit (mark : I ≃ J) (M : Matrix I I ℂ) :
    IsUnit (matrixMap mark M) ↔ IsUnit M :=
  MulEquiv.isUnit_map (matrixMap mark)

theorem matrixMap_inverse (mark : I ≃ J) (M : Matrix I I ℂ) (h : IsUnit M) :
    Ring.inverse (matrixMap mark M) = matrixMap mark (Ring.inverse M) := by
  have hx := (matrixMap_isUnit mark M).mpr h
  have hp : matrixMap mark M * matrixMap mark (Ring.inverse M) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel M h, map_one]
  calc
    Ring.inverse (matrixMap mark M) = Ring.inverse (matrixMap mark M) * 1 := (mul_one _).symm
    _ = Ring.inverse (matrixMap mark M) *
        (matrixMap mark M * matrixMap mark (Ring.inverse M)) := congrArg _ hp.symm
    _ = _ := Ring.inverse_mul_cancel_left _ _ hx

def valueMap (mark : I ≃ J) : FamilyValue I → FamilyValue J
  | .arrow s t M => .arrow s t (matrixMap mark M)
  | .scalar c => .scalar c

def resultMap (mark : I ≃ J) : FamilyResult I → FamilyResult J
  | .error f => .error f
  | .ok v => .ok (valueMap mark v)

theorem valueMap_compose (mark : I ≃ J) (left right : FamilyValue I) :
    composeFamilyValues (valueMap mark left) (valueMap mark right) =
      resultMap mark (composeFamilyValues left right) := by
  cases left with
  | scalar c => cases right <;> rfl
  | arrow s t M =>
    cases right with
    | scalar c => rfl
    | arrow r q N =>
      by_cases h : q = s <;>
        simp [composeFamilyValues, valueMap, resultMap, h, map_mul]

theorem valueMap_adjoint (mark : I ≃ J) (v : FamilyValue I) :
    adjointFamilyValue (valueMap mark v) = valueMap mark (adjointFamilyValue v) := by
  cases v <;> simp [adjointFamilyValue, valueMap, matrixMap_star]

theorem valueMap_trace (mark : I ≃ J) (v : FamilyValue I) :
    traceFamilyValue (valueMap mark v) = resultMap mark (traceFamilyValue v) := by
  cases v with
  | scalar c => rfl
  | arrow s t M =>
    by_cases h : s = t
    · subst t
      simp [traceFamilyValue, valueMap, resultMap]
    · simp [traceFamilyValue, valueMap, resultMap, h]

theorem valueMap_inverse (mark : I ≃ J) (v : FamilyValue I) :
    inverseFamilyValue (valueMap mark v) = resultMap mark (inverseFamilyValue v) := by
  cases v with
  | scalar c =>
    by_cases h : c = 0 <;> simp [inverseFamilyValue, valueMap, resultMap, h]
  | arrow s t M =>
    by_cases h : IsUnit M
    · simp [inverseFamilyValue, valueMap, resultMap, h, matrixMap_inverse mark M h]
    · simp [inverseFamilyValue, valueMap, resultMap, h]

/-- Evaluate after transporting every actual generator matrix, then perform
the operations on the NEW alphabet. The global mass/vacuum packet is unchanged. -/
def evalMarked (mark : I ≃ J) (z : EdgePhases I) (p : OriginalFamilyParameters) :
    OriginalFamilyUse I → FamilyResult J
  | .generator g => resultMap mark (evalOriginalFamilyUse z p (.generator g))
  | .compose left right => match evalMarked mark z p left with
      | .error f => .error f
      | .ok l => match evalMarked mark z p right with
          | .error f => .error f
          | .ok r => composeFamilyValues l r
  | .adjoint body => match evalMarked mark z p body with
      | .error f => .error f
      | .ok v => .ok (adjointFamilyValue v)
  | .trace body => match evalMarked mark z p body with
      | .error f => .error f
      | .ok v => traceFamilyValue v
  | .inverse body => match evalMarked mark z p body with
      | .error f => .error f
      | .ok v => inverseFamilyValue v

theorem actual_generated_marking_square (mark : I ≃ J) (z : EdgePhases I)
    (p : OriginalFamilyParameters) (e : OriginalFamilyUse I) :
    evalMarked mark z p e = resultMap mark (evalOriginalFamilyUse z p e) := by
  induction e with
  | generator g => rfl
  | compose left right hl hr =>
    simp only [evalMarked, hl, hr, evalOriginalFamilyUse, originalUseFamily, evalFamilyUse]
    cases hv : evalFamilyUse z (originalUseFamily p left) with
    | error f => rfl
    | ok l =>
      cases hw : evalFamilyUse z (originalUseFamily p right) with
      | error f => rfl
      | ok r => exact valueMap_compose mark l r
  | adjoint body h =>
    simp only [evalMarked, h, evalOriginalFamilyUse, originalUseFamily, evalFamilyUse]
    cases hv : evalFamilyUse z (originalUseFamily p body) with
    | error f => rfl
    | ok v => exact congrArg Except.ok (valueMap_adjoint mark v)
  | trace body h =>
    simp only [evalMarked, h, evalOriginalFamilyUse, originalUseFamily, evalFamilyUse]
    cases hv : evalFamilyUse z (originalUseFamily p body) with
    | error f => rfl
    | ok v => exact valueMap_trace mark v
  | inverse body h =>
    simp only [evalMarked, h, evalOriginalFamilyUse, originalUseFamily, evalFamilyUse]
    cases hv : evalFamilyUse z (originalUseFamily p body) with
    | error f => rfl
    | ok v => exact valueMap_inverse mark v

theorem actual_failure_preserved_and_reflected (mark : I ≃ J) (z : EdgePhases I)
    (p : OriginalFamilyParameters) (e : OriginalFamilyUse I) (f : FamilyFailure) :
    evalMarked mark z p e = .error f ↔ evalOriginalFamilyUse z p e = .error f := by
  rw [actual_generated_marking_square]
  cases evalOriginalFamilyUse z p e <;> simp [resultMap]

theorem matrixMap_identity (M : Matrix I I ℂ) : matrixMap (Equiv.refl I) M = M := rfl

theorem matrixMap_composition (mark : I ≃ J) (next : J ≃ K) (M : Matrix I I ℂ) :
    matrixMap next (matrixMap mark M) = matrixMap (mark.trans next) M := rfl

theorem resultMap_composition (mark : I ≃ J) (next : J ≃ K) (r : FamilyResult I) :
    resultMap next (resultMap mark r) = resultMap (mark.trans next) r := by
  cases r with
  | error f => rfl
  | ok v => cases v <;> rfl

theorem resultMap_inverse (mark : I ≃ J) (r : FamilyResult I) :
    resultMap mark.symm (resultMap mark r) = r := by
  cases r with
  | error f => rfl
  | ok v =>
    cases v with
    | scalar c => rfl
    | arrow s t M =>
      have hm : matrixMap mark.symm (matrixMap mark M) = M := by
        ext i j
        simp [matrixMap]
      exact congrArg (fun N => Except.ok (FamilyValue.arrow s t N)) hm

theorem marked_results_equal_iff (mark : I ≃ J) (left right : FamilyResult I) :
    resultMap mark left = resultMap mark right ↔ left = right := by
  constructor
  · intro h
    simpa only [resultMap_inverse] using congrArg (resultMap mark.symm) h
  · rintro rfl; rfl

end AASCKleinGordon.StructuralSM.WholeSource
