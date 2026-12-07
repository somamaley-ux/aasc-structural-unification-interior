import SSMGenerationWeakCPResponse
import SSMGenerationUniformJointReceipt

/-! The actual full U(I)_Q × U(I)_u × U(I)_d coefficient action is used below.
Weak CP is an orbit equation on constructed Dirac Yukawas, and its equivalence
to the response criterion is proved from positive-factor uniqueness. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix
open scoped ComplexOrder MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def uniformDiracPair (z : EdgePhases I) : Flavor.YukawaPair I :=
  ⟨upYukawa, uniformChargedFactor z⟩

def conjugateDiracPair (Y : Flavor.YukawaPair I) : Flavor.YukawaPair I :=
  ⟨TraceSeparation.entryConj Y.up, TraceSeparation.entryConj Y.down⟩

def YukawaWeakCP (Y : Flavor.YukawaPair I) : Prop :=
  ∃ g : Flavor.FlavorGroup I, g • Y = conjugateDiracPair Y

theorem entryConj_star (X : Matrix I I ℂ) :
    TraceSeparation.entryConj (star X) = star (TraceSeparation.entryConj X) := by
  ext i j
  simp [TraceSeparation.entryConj, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]

theorem conjugateDiracPair_grams (Y : Flavor.YukawaPair I) (b : Bool) :
    Flavor.leftGrams (conjugateDiracPair Y) b = TraceSeparation.entryConj (Flavor.leftGrams Y b) := by
  cases b <;> simp only [Flavor.leftGrams, conjugateDiracPair,
    TraceSeparation.entryConj_mul, entryConj_star]

theorem conjugate_positive_factor (U : unitary (Matrix I I ℂ)) (X Z : Matrix I I ℂ)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (h : Flavor.conjugate U (X * star X) = Z * star Z) : Flavor.conjugate U X = Z := by
  have hc : 0 ≤ Flavor.conjugate U X :=
    (hX.posSemidef.mul_mul_conjTranspose_same (U : Matrix I I ℂ)).nonneg
  have hsX : star X = X := hX.isSelfAdjoint
  have hsZ : star Z = Z := hZ.isSelfAdjoint
  apply (CFC.mul_self_eq_mul_self_iff (Flavor.conjugate U X) Z hc hZ).mp
  rw [← Flavor.conjugate_mul]
  simpa only [hsX, hsZ] using h

theorem entryConj_nonneg (X : Matrix I I ℂ) (hX : 0 ≤ X) :
    0 ≤ TraceSeparation.entryConj X := by
  rw [TraceSeparation.entryConj_eq_transpose_of_hermitian hX.posSemidef.isHermitian]
  exact hX.posSemidef.transpose.nonneg

theorem positive_yukawa_weakCP_iff_grams (Y : Flavor.YukawaPair I)
    (hup : 0 ≤ Y.up) (hdown : 0 ≤ Y.down) :
    YukawaWeakCP Y ↔ ∃ U : unitary (Matrix I I ℂ), ∀ b,
      Flavor.conjugate U (Flavor.leftGrams Y b) = TraceSeparation.entryConj (Flavor.leftGrams Y b) := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.1, fun b => ?_⟩
    rw [← Flavor.acted_left_gram, hg, conjugateDiracPair_grams]
  · rintro ⟨U, hU⟩
    have hu : Flavor.conjugate U Y.up = TraceSeparation.entryConj Y.up := by
      apply conjugate_positive_factor U _ _ hup (entryConj_nonneg _ hup)
      simpa only [Flavor.leftGrams, TraceSeparation.entryConj_mul, entryConj_star] using hU true
    have hd : Flavor.conjugate U Y.down = TraceSeparation.entryConj Y.down := by
      apply conjugate_positive_factor U _ _ hdown (entryConj_nonneg _ hdown)
      simpa only [Flavor.leftGrams, TraceSeparation.entryConj_mul, entryConj_star] using hU false
    refine ⟨(U, U, U), ?_⟩
    change Flavor.act (U, U, U) Y = _
    cases Y
    exact congrArg₂ Flavor.YukawaPair.mk hu hd

theorem upYukawa_nonneg : 0 ≤ upYukawa (I := I) := by
  apply Matrix.PosSemidef.nonneg
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ (occurrenceNumber i : ℂ)
  have hp : (0 : ℝ) ≤ occurrenceNumber i := le_trans zero_le_one (occurrenceNumber_one_le i)
  exact_mod_cast hp

theorem uniformDiracPair_weakCP_iff_response (z : EdgePhases I) :
    YukawaWeakCP (uniformDiracPair z) ↔ ResponseWeakCP z := by
  rw [positive_yukawa_weakCP_iff_grams _ upYukawa_nonneg
    (CFC.sqrt_nonneg (uniformChargedResponse z))]
  constructor
  · rintro ⟨U, h⟩
    refine ⟨U, ?_, ?_⟩
    · simpa only [uniformDiracPair, Flavor.leftGrams, upYukawa_receipt] using h true
    · simpa only [uniformDiracPair, Flavor.leftGrams, uniformChargedFactor_receipt] using h false
  · rintro ⟨U, hA, hB⟩
    refine ⟨U, fun b => ?_⟩
    cases b
    · simpa only [uniformDiracPair, Flavor.leftGrams, uniformChargedFactor_receipt] using hB
    · simpa only [uniformDiracPair, Flavor.leftGrams, upYukawa_receipt] using hA

theorem accepted_live_iff_actual_yukawa_weakCP_violation [Nonempty I]
    (a : ComparisonCochain I PhaseAdditive) :
    ¬a.doubled.IsGradient ↔ ¬YukawaWeakCP (uniformDiracPair (cochainPhases a)) := by
  rw [uniformDiracPair_weakCP_iff_response]
  exact accepted_live_iff_response_weakCP_violation a

end AASCKleinGordon.StructuralSM.GenerationPacket
