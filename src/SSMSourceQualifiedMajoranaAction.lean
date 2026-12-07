import SSMSourceQualifiedNeutralStabilizer
import SSMComplexTraceConjugation

/-! The actual charged/Majorana U(I)_L × U(I)_e coefficient action.
The neutral target leg is the computed dual of the SAME left transformation.
The complex-symmetric target is proved invariant. This neighboring EFT target
is distinct from a Dirac pair and from any full original physical source. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open Matrix
open AASCKleinGordon.StructuralSM Flavor MatrixGram
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem entry_conjugation_star (X : Mat I) :
    TraceSeparation.entryConj (star X) = star (TraceSeparation.entryConj X) := by
  ext i j
  simp [TraceSeparation.entryConj, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]

def linkedDual (U : unitary (Mat I)) : unitary (Mat I) :=
  ⟨TraceSeparation.entryConj U, by
    constructor
    · have h := congrArg TraceSeparation.entryConj U.prop.1
      simpa only [TraceSeparation.entryConj_mul, entry_conjugation_star,
        TraceSeparation.entryConj_one] using h
    · have h := congrArg TraceSeparation.entryConj U.prop.2
      simpa only [TraceSeparation.entryConj_mul, entry_conjugation_star,
        TraceSeparation.entryConj_one] using h⟩

theorem linkedDual_coe (U : unitary (Mat I)) :
    (linkedDual U : Mat I) = (star (U : Mat I)).transpose := by
  ext i j
  simp [linkedDual, TraceSeparation.entryConj]

@[simp] theorem linkedDual_one : linkedDual (1 : unitary (Mat I)) = 1 := by
  apply Subtype.ext
  exact TraceSeparation.entryConj_one

theorem linkedDual_mul (U V : unitary (Mat I)) : linkedDual (U * V) = linkedDual U * linkedDual V := by
  apply Subtype.ext
  exact TraceSeparation.entryConj_mul (U : Mat I) (V : Mat I)

def neutralCongruence (U : unitary (Mat I)) (K : Mat I) : Mat I :=
  (linkedDual U : Mat I) * K * star (U : Mat I)

theorem neutralCongruence_symmetric (U : unitary (Mat I)) (K : Mat I)
    (symmetric : K.IsSymm) : (neutralCongruence U K).IsSymm := by
  unfold neutralCongruence
  rw [linkedDual_coe]
  change ((star (U : Mat I)).transpose * K * star (U : Mat I)).transpose = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, symmetric]
  simp only [mul_assoc]

@[ext] structure MajoranaPair (I : Type*) where
  charged : Mat I
  neutral : Mat I

abbrev MajoranaGroup (I : Type*) [Fintype I] [DecidableEq I] :=
  unitary (Mat I) × unitary (Mat I)

def majoranaAct (g : MajoranaGroup I) (Y : MajoranaPair I) : MajoranaPair I :=
  ⟨(g.1 : Mat I) * Y.charged * star (g.2 : Mat I), neutralCongruence g.1 Y.neutral⟩

theorem majoranaAct_one (Y : MajoranaPair I) : majoranaAct 1 Y = Y := by
  cases Y
  simp [majoranaAct, neutralCongruence]

theorem majoranaAct_mul (g h : MajoranaGroup I) (Y : MajoranaPair I) :
    majoranaAct (g * h) Y = majoranaAct g (majoranaAct h Y) := by
  cases Y
  simp [majoranaAct, neutralCongruence, linkedDual_mul, Matrix.star_mul, mul_assoc]

instance : MulAction (MajoranaGroup I) (MajoranaPair I) where
  smul := majoranaAct
  one_smul := majoranaAct_one
  mul_smul := majoranaAct_mul

abbrev SymmetricMajoranaSpace (I : Type*) [Fintype I] [DecidableEq I] :=
  {Y : MajoranaPair I // Y.neutral.IsSymm}

instance : MulAction (MajoranaGroup I) (SymmetricMajoranaSpace I) where
  smul g Y := ⟨g • Y.val, neutralCongruence_symmetric g.1 Y.val.neutral Y.property⟩
  one_smul Y := Subtype.ext (majoranaAct_one Y.val)
  mul_smul g h Y := Subtype.ext (majoranaAct_mul g h Y.val)

theorem scalar_congruence_iff_phase_square (K : Mat I) (nonzero : K ≠ 0)
    (phase : unitary ℂ) :
    neutralCongruence (scalarPhase phase) K = K ↔ (phase : ℂ) ^ 2 = 1 := by
  have hd : (linkedDual (scalarPhase (I := I) phase) : Mat I) =
      diagonal (fun _ => star (phase : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [linkedDual, scalarPhase, TraceSeparation.entryConj]
    · simp [linkedDual, scalarPhase, TraceSeparation.entryConj, h]
  have hs : star (scalarPhase (I := I) phase : Mat I) =
      diagonal (fun _ => star (phase : ℂ)) := by
    rw [scalarPhase, Matrix.star_eq_conjTranspose, diagonal_conjTranspose]
    rfl
  rw [neutralCongruence, hd, hs]
  constructor
  · exact nonzero_congruence_tensor_forces_phase_square_one K nonzero phase
  · intro h
    have hh : star (phase : ℂ) * star (phase : ℂ) = 1 := by
      simpa only [star_pow, StarMul.star_mul, star_one, pow_two] using congrArg star h
    ext i j
    simp only [diagonal_mul, mul_diagonal]
    calc
      star (phase : ℂ) * K i j * star (phase : ℂ) =
          (star (phase : ℂ) * star (phase : ℂ)) * K i j := by ring
      _ = K i j := by rw [hh, one_mul]

theorem simple_linked_majorana_stabilizer [Nonempty I]
    (Y : SymmetricMajoranaSpace I) (d : I → ℂ) (simple : Function.Injective d)
    (anchor : Y.val.charged * star Y.val.charged = diagonal d)
    (linked : ∀ i j, i ≠ j → (star Y.val.neutral * Y.val.neutral) i j ≠ 0)
    (fullRank : IsUnit Y.val.charged) (nonzero : Y.val.neutral ≠ 0)
    (g : MajoranaGroup I) :
    g • Y = Y ↔ ∃ phase : unitary ℂ,
      g = (scalarPhase phase, scalarPhase phase) ∧ (phase : ℂ) ^ 2 = 1 := by
  constructor
  · intro fixed
    have raw : majoranaAct g Y.val = Y.val := congrArg Subtype.val fixed
    have hc := congrArg MajoranaPair.charged raw
    have hn := congrArg MajoranaPair.neutral raw
    obtain ⟨phase, hl, hr⟩ := simple_charged_linked_neutral_forces_common_scalar
      Y.val.charged Y.val.neutral d simple anchor linked fullRank g.1 g.2 (linkedDual g.1) hc hn
    have hphase : (phase : ℂ) ^ 2 = 1 := by
      apply (scalar_congruence_iff_phase_square Y.val.neutral nonzero phase).mp
      change neutralCongruence g.1 Y.val.neutral = Y.val.neutral at hn
      simpa only [hl] using hn
    exact ⟨phase, Prod.ext hl hr, hphase⟩
  · rintro ⟨phase, rfl, hphase⟩
    apply Subtype.ext
    apply MajoranaPair.ext
    · exact scalar_phase_fixes_matrix phase Y.val.charged
    · exact (scalar_congruence_iff_phase_square Y.val.neutral nonzero phase).mpr hphase

end AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
