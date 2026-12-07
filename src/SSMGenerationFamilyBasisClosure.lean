import SSMGenerationDeclaredUses

/-! Unitary coordinate re-expression of the declared family-arrow repertoire.
The equations use the actual source and target basis maps, not conjugation for
all Yukawas. This is coordinate closure of this fixed matrix repertoire; the
same-field Weinberg polynomial, representation tensors and their contractions
are additional generators whose physical law-action square is not supplied here. -/

noncomputable section
namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev FamilyBasis (I : Type*) [Fintype I] [DecidableEq I] :=
  FamilySpace → unitary (Matrix I I ℂ)

def reexpressFamilyArrow (F : FamilyBasis I) (s t : FamilySpace)
    (M : Matrix I I ℂ) : Matrix I I ℂ :=
  (F t : Matrix I I ℂ) * M * star (F s : Matrix I I ℂ)

def reexpressFamilyValue (F : FamilyBasis I) : FamilyValue I → FamilyValue I
  | .arrow s t M => .arrow s t (reexpressFamilyArrow F s t M)
  | .scalar c => .scalar c

def reexpressFamilyResult (F : FamilyBasis I) : FamilyResult I → FamilyResult I
  | .error f => .error f
  | .ok value => .ok (reexpressFamilyValue F value)

@[simp] theorem familyBasis_star_mul (F : FamilyBasis I) (s : FamilySpace) :
    star (F s : Matrix I I ℂ) * (F s : Matrix I I ℂ) = 1 :=
  Unitary.coe_star_mul_self (F s)

@[simp] theorem familyBasis_mul_star (F : FamilyBasis I) (s : FamilySpace) :
    (F s : Matrix I I ℂ) * star (F s : Matrix I I ℂ) = 1 :=
  Unitary.coe_mul_star_self (F s)

theorem reexpressFamilyArrow_mul (F : FamilyBasis I) (r s t : FamilySpace)
    (M N : Matrix I I ℂ) :
    reexpressFamilyArrow F s t M * reexpressFamilyArrow F r s N =
      reexpressFamilyArrow F r t (M * N) := by
  unfold reexpressFamilyArrow
  calc
    _ = (F t : Matrix I I ℂ) * M *
        (star (F s : Matrix I I ℂ) * (F s : Matrix I I ℂ)) * N *
        star (F r : Matrix I I ℂ) := by noncomm_ring
    _ = _ := by simp [mul_assoc]

theorem reexpressFamilyArrow_star (F : FamilyBasis I) (s t : FamilySpace)
    (M : Matrix I I ℂ) :
    star (reexpressFamilyArrow F s t M) = reexpressFamilyArrow F t s (star M) := by
  simp [reexpressFamilyArrow, StarMul.star_mul, mul_assoc]

theorem reexpressFamilyArrow_trace (F : FamilyBasis I) (s : FamilySpace)
    (M : Matrix I I ℂ) : (reexpressFamilyArrow F s s M).trace = M.trace := by
  rw [reexpressFamilyArrow, Matrix.trace_mul_cycle]
  simp

theorem reexpressFamilyArrow_isUnit (F : FamilyBasis I) (s t : FamilySpace)
    (M : Matrix I I ℂ) : IsUnit (reexpressFamilyArrow F s t M) ↔ IsUnit M := by
  constructor
  · intro h
    have hl : IsUnit (star (F t : Matrix I I ℂ)) :=
      Unitary.isUnit_coe (U := star (F t))
    have hr : IsUnit (F s : Matrix I I ℂ) := Unitary.isUnit_coe
    have hh := (hl.mul h).mul hr
    have undo : star (F t : Matrix I I ℂ) * reexpressFamilyArrow F s t M *
        (F s : Matrix I I ℂ) = M := by
      unfold reexpressFamilyArrow
      calc
        _ = (star (F t : Matrix I I ℂ) * (F t : Matrix I I ℂ)) * M *
            (star (F s : Matrix I I ℂ) * (F s : Matrix I I ℂ)) := by noncomm_ring
        _ = M := by simp
    rw [undo] at hh
    exact hh
  · intro h
    have ht : IsUnit (F t : Matrix I I ℂ) := Unitary.isUnit_coe
    have hs : IsUnit (star (F s : Matrix I I ℂ)) :=
      Unitary.isUnit_coe (U := star (F s))
    exact (ht.mul h).mul hs

theorem reexpressFamilyArrow_inverse (F : FamilyBasis I) (s t : FamilySpace)
    (M : Matrix I I ℂ) (h : IsUnit M) :
    Ring.inverse (reexpressFamilyArrow F s t M) =
      reexpressFamilyArrow F t s (Ring.inverse M) := by
  have hx := (reexpressFamilyArrow_isUnit F s t M).mpr h
  have hprod : reexpressFamilyArrow F s t M *
      reexpressFamilyArrow F t s (Ring.inverse M) = 1 := by
    rw [reexpressFamilyArrow_mul]
    simp [reexpressFamilyArrow, Ring.mul_inverse_cancel M h]
  calc
    Ring.inverse (reexpressFamilyArrow F s t M) =
        Ring.inverse (reexpressFamilyArrow F s t M) * 1 := (mul_one _).symm
    _ = Ring.inverse (reexpressFamilyArrow F s t M) *
        (reexpressFamilyArrow F s t M * reexpressFamilyArrow F t s (Ring.inverse M)) :=
      congrArg (fun X => Ring.inverse (reexpressFamilyArrow F s t M) * X) hprod.symm
    _ = reexpressFamilyArrow F t s (Ring.inverse M) :=
      Ring.inverse_mul_cancel_left _ _ hx

theorem reexpressFamilyValue_compose (F : FamilyBasis I) (left right : FamilyValue I) :
    composeFamilyValues (reexpressFamilyValue F left) (reexpressFamilyValue F right) =
      reexpressFamilyResult F (composeFamilyValues left right) := by
  cases left with
  | scalar c => cases right <;> rfl
  | arrow s t M =>
    cases right with
    | scalar c => rfl
    | arrow r q N =>
      by_cases h : q = s
      · subst q
        simp [composeFamilyValues, reexpressFamilyValue, reexpressFamilyResult,
          reexpressFamilyArrow_mul]
      · simp [composeFamilyValues, reexpressFamilyValue, reexpressFamilyResult, h]

theorem reexpressFamilyValue_adjoint (F : FamilyBasis I) (value : FamilyValue I) :
    adjointFamilyValue (reexpressFamilyValue F value) =
      reexpressFamilyValue F (adjointFamilyValue value) := by
  cases value <;> simp [adjointFamilyValue, reexpressFamilyValue, reexpressFamilyArrow_star]

theorem reexpressFamilyValue_trace (F : FamilyBasis I) (value : FamilyValue I) :
    traceFamilyValue (reexpressFamilyValue F value) =
      reexpressFamilyResult F (traceFamilyValue value) := by
  cases value with
  | scalar c => rfl
  | arrow s t M =>
    by_cases h : s = t
    · subst t
      simp [traceFamilyValue, reexpressFamilyValue, reexpressFamilyResult,
        reexpressFamilyArrow_trace]
    · simp [traceFamilyValue, reexpressFamilyValue, reexpressFamilyResult, h]

theorem reexpressFamilyValue_inverse (F : FamilyBasis I) (value : FamilyValue I) :
    inverseFamilyValue (reexpressFamilyValue F value) =
      reexpressFamilyResult F (inverseFamilyValue value) := by
  cases value with
  | scalar c =>
    by_cases h : c = 0 <;>
      simp [inverseFamilyValue, reexpressFamilyValue, reexpressFamilyResult, h]
  | arrow s t M =>
    by_cases h : IsUnit M
    · simp [inverseFamilyValue, reexpressFamilyValue, reexpressFamilyResult, h,
        (reexpressFamilyArrow_isUnit F s t M).mpr h, reexpressFamilyArrow_inverse F s t M h]
    · simp [inverseFamilyValue, reexpressFamilyValue, reexpressFamilyResult, h,
        (reexpressFamilyArrow_isUnit F s t M).not.mpr h]

def evalFamilyUseInBasis (z : EdgePhases I) (F : FamilyBasis I) :
    FamilyUse I → FamilyResult I
  | .generator g => reexpressFamilyResult F (evalFamilyGenerator z g)
  | .compose left right => match evalFamilyUseInBasis z F left with
      | .error f => .error f
      | .ok l => match evalFamilyUseInBasis z F right with
          | .error f => .error f
          | .ok r => composeFamilyValues l r
  | .adjoint body => match evalFamilyUseInBasis z F body with
      | .error f => .error f
      | .ok value => .ok (adjointFamilyValue value)
  | .trace body => match evalFamilyUseInBasis z F body with
      | .error f => .error f
      | .ok value => traceFamilyValue value
  | .inverse body => match evalFamilyUseInBasis z F body with
      | .error f => .error f
      | .ok value => inverseFamilyValue value

theorem generated_family_coordinate_covariance (z : EdgePhases I)
    (F : FamilyBasis I) (e : FamilyUse I) :
    evalFamilyUseInBasis z F e = reexpressFamilyResult F (evalFamilyUse z e) := by
  induction e with
  | generator g => rfl
  | compose left right hl hr =>
    simp only [evalFamilyUseInBasis, hl, hr, evalFamilyUse]
    cases hleft : evalFamilyUse z left with
    | error f => rfl
    | ok l =>
      cases hright : evalFamilyUse z right with
      | error f => rfl
      | ok r => exact reexpressFamilyValue_compose F l r
  | adjoint body h =>
    simp only [evalFamilyUseInBasis, h, evalFamilyUse]
    cases hv : evalFamilyUse z body with
    | error f => rfl
    | ok value => exact congrArg Except.ok (reexpressFamilyValue_adjoint F value)
  | trace body h =>
    simp only [evalFamilyUseInBasis, h, evalFamilyUse]
    cases hv : evalFamilyUse z body with
    | error f => rfl
    | ok value => exact reexpressFamilyValue_trace F value
  | inverse body h =>
    simp only [evalFamilyUseInBasis, h, evalFamilyUse]
    cases hv : evalFamilyUse z body with
    | error f => rfl
    | ok value => exact reexpressFamilyValue_inverse F value

theorem generated_family_failure_iff (z : EdgePhases I) (F : FamilyBasis I)
    (e : FamilyUse I) (failure : FamilyFailure) :
    evalFamilyUseInBasis z F e = .error failure ↔ evalFamilyUse z e = .error failure := by
  rw [generated_family_coordinate_covariance]
  cases evalFamilyUse z e <;> simp [reexpressFamilyResult]

end AASCKleinGordon.StructuralSM.GenerationPacket
