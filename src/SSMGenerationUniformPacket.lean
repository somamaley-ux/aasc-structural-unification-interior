import SSMGenerationSimpleSpectrum

/-! A constructive all-finite, all-phase charged-response family. The temporary
enumeration only constructs a witness; it is not an occurrence selector or a
generation-count premise. Source: Primitive generation, Theorem 4.2, PDF pp.14–16. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix
open scoped ComplexOrder MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def occurrenceNumber (i : I) : ℝ := ((Fintype.equivFin I i).val : ℝ) + 1

theorem occurrenceNumber_one_le (i : I) : 1 ≤ occurrenceNumber i := by
  unfold occurrenceNumber
  have h : (0 : ℝ) ≤ ((Fintype.equivFin I i).val : ℝ) := Nat.cast_nonneg _
  linarith

theorem occurrenceNumber_gap {i j : I} (h : i ≠ j) :
    1 ≤ |occurrenceNumber i - occurrenceNumber j| := by
  have hval : (Fintype.equivFin I i).val ≠ (Fintype.equivFin I j).val := by
    intro he
    exact h ((Fintype.equivFin I).injective (Fin.ext he))
  unfold occurrenceNumber
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hc : ((Fintype.equivFin I i).val : ℝ) + 1 ≤
        ((Fintype.equivFin I j).val : ℝ) := by exact_mod_cast hlt
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hc : ((Fintype.equivFin I j).val : ℝ) + 1 ≤
        ((Fintype.equivFin I i).val : ℝ) := by exact_mod_cast hgt
    rw [abs_of_nonneg (by linarith)]
    linarith

def rowRadius (I : Type*) [Fintype I] : ℝ := ((Fintype.card I - 1 : ℕ) : ℝ)

noncomputable def separatedDiagonal (i : I) : ℝ :=
  (2 * rowRadius I + 1) * occurrenceNumber i

theorem separatedDiagonal_dominates (i : I) : rowRadius I < separatedDiagonal i := by
  have hr : 0 ≤ rowRadius I := by unfold rowRadius; positivity
  have ho := occurrenceNumber_one_le i
  unfold separatedDiagonal
  nlinarith

theorem separatedDiagonal_gap {i j : I} (h : i ≠ j) :
    2 * rowRadius I < |separatedDiagonal i - separatedDiagonal j| := by
  have hr : 0 ≤ rowRadius I := by unfold rowRadius; positivity
  have hg := occurrenceNumber_gap h
  have hp : 0 < 2 * rowRadius I + 1 := by linarith
  unfold separatedDiagonal
  rw [show (2 * rowRadius I + 1) * occurrenceNumber i -
      (2 * rowRadius I + 1) * occurrenceNumber j =
      (2 * rowRadius I + 1) * (occurrenceNumber i - occurrenceNumber j) by ring,
    abs_mul, abs_of_pos hp]
  nlinarith

noncomputable def uniformChargedResponse (z : EdgePhases I) : Matrix I I ℂ :=
  phaseResponse z separatedDiagonal

theorem uniformChargedResponse_posDef (z : EdgePhases I) :
    (uniformChargedResponse z).PosDef :=
  phaseResponse_posDef z _ separatedDiagonal_dominates

theorem uniformChargedResponse_simpleSpectrum (z : EdgePhases I) :
    Function.Injective (phaseResponse_isHermitian z (separatedDiagonal (I := I))).eigenvalues :=
  phaseResponse_simpleSpectrum z _ (fun _ _ h => separatedDiagonal_gap h)

/-- An actual Yukawa factor, constructed from the positive response rather than
provided as a bridge assumption. -/
noncomputable def uniformChargedFactor (z : EdgePhases I) : Matrix I I ℂ :=
  CFC.sqrt (uniformChargedResponse z)

theorem uniformChargedFactor_receipt (z : EdgePhases I) :
    uniformChargedFactor z * star (uniformChargedFactor z) = uniformChargedResponse z := by
  have hs : star (CFC.sqrt (uniformChargedResponse z)) =
      CFC.sqrt (uniformChargedResponse z) :=
    (CFC.sqrt_nonneg (uniformChargedResponse z)).isSelfAdjoint
  unfold uniformChargedFactor
  rw [hs]
  exact CFC.sqrt_mul_sqrt_self _ (uniformChargedResponse_posDef z).posSemidef.nonneg

/-- Every direct off-diagonal response exists and is nonzero for every phase
assignment; this is not a few selected numerical witnesses. -/
theorem uniformChargedResponse_off_ne_zero (z : EdgePhases I) {i j : I} (h : i ≠ j) :
    uniformChargedResponse z i j ≠ 0 := by
  rw [uniformChargedResponse, phaseResponse_off z _ h]
  intro hz
  have := z.unit_norm i j
  simp [hz] at this

theorem uniformChargedResponse_off_norm (z : EdgePhases I) {i j : I} (h : i ≠ j) :
    ‖uniformChargedResponse z i j‖ = 1 := by
  rw [uniformChargedResponse, phaseResponse_off z _ h, z.unit_norm]

end AASCKleinGordon.StructuralSM.GenerationPacket
