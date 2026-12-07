import SSMGenerationUniformPacket
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Intrinsic charged-response roots and their actual comparison readouts.
The root predicate is rank-one Hermitian idempotent commuting with a simple
positive charged response; it is not an arbitrary labelled occurrence type. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

def lineProjector (i : I) : Matrix I I ℂ := Matrix.single i i 1

theorem lineProjector_eq_diagonal (i : I) :
    lineProjector i = Matrix.diagonal (Pi.single i (1 : ℂ)) := by
  ext j k
  by_cases h : j = k
  · subst k; simp [lineProjector, Matrix.single, Pi.single_apply, eq_comm]
  · simp [lineProjector, Matrix.single, Matrix.diagonal, h, Ne.symm h]
    intro hij hik
    exact h (hij.symm.trans hik)

def IntrinsicRoot (A P : Matrix I I ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P ∧ P.rank = 1 ∧ Commute P A

theorem lineProjector_intrinsic (d : I → ℂ) (i : I) :
    IntrinsicRoot (Matrix.diagonal d) (lineProjector i) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext j k
    simp [conjTranspose_apply, lineProjector, Matrix.single, and_comm]
  · simp [lineProjector]
  · rw [lineProjector_eq_diagonal, Matrix.rank_diagonal]
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨i, by simp⟩, ?_⟩
    intro j
    apply Subtype.ext
    by_contra h
    exact j.property (by simp [Pi.single_apply, h])
  · rw [lineProjector_eq_diagonal]
    show Matrix.diagonal (Pi.single i (1 : ℂ)) * Matrix.diagonal d =
      Matrix.diagonal d * Matrix.diagonal (Pi.single i (1 : ℂ))
    simp [Matrix.diagonal_mul_diagonal, mul_comm]

/-- Every intrinsic root is exactly one spectral line projector. Rank one and
complete occupation are consequences of the constructed simple response. -/
theorem intrinsicRoot_diagonal_iff (d : I → ℂ) (hd : Function.Injective d)
    (P : Matrix I I ℂ) :
    IntrinsicRoot (Matrix.diagonal d) P ↔ ∃ i, P = lineProjector i := by
  classical
  constructor
  · rintro ⟨_hH, hId, hRank, hComm⟩
    have hoff {i j : I} (h : i ≠ j) : P i j = 0 := by
      have hc := congrArg (fun M : Matrix I I ℂ => M i j) hComm.eq
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
      have hmul : (d j - d i) * P i j = 0 := by linear_combination hc
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hd.ne h.symm))
    have hp : P = Matrix.diagonal (fun i => P i i) := by
      ext i j
      by_cases h : i = j
      · subst j; simp
      · simp [Matrix.diagonal, h, hoff h]
    have hc : Fintype.card {i : I // P i i ≠ 0} = 1 := by
      rw [hp, Matrix.rank_diagonal] at hRank
      simpa using hRank
    obtain ⟨⟨i, hi0⟩, hi⟩ := Fintype.card_eq_one_iff.mp hc
    have hother (j : I) (hji : j ≠ i) : P j j = 0 := by
      by_contra hn
      have he := congrArg Subtype.val (hi ⟨j, hn⟩)
      exact hji he
    have hone : P i i = 1 := by
      have hh := congrArg (fun M : Matrix I I ℂ => M i i) hId
      rw [hp, Matrix.diagonal_mul_diagonal] at hh
      simp only [Matrix.diagonal_apply_eq] at hh
      have hm : P i i * (P i i - 1) = 0 := by linear_combination hh
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hi0)
    refine ⟨i, ?_⟩
    rw [hp, lineProjector_eq_diagonal]
    congr 1
    funext j
    by_cases h : j = i
    · subst j; simp [hone]
    · simp [Pi.single_apply, h, hother j h]
  · rintro ⟨i, rfl⟩
    exact lineProjector_intrinsic d i

theorem lineProjector_injective : Function.Injective (lineProjector (I := I)) := by
  intro i j h
  by_contra hn
  have hh := congrArg (fun M : Matrix I I ℂ => M i i) h
  simpa [lineProjector, Matrix.single, hn, Ne.symm hn] using hh

/-- The source-root map is a bijection onto the intrinsic inventory, proved from
the simple diagonal response rather than supplied as a matching certificate. -/
noncomputable def intrinsicRootEquiv (d : I → ℂ) (hd : Function.Injective d) :
    I ≃ {P : Matrix I I ℂ // IntrinsicRoot (Matrix.diagonal d) P} :=
  Equiv.ofBijective (fun i => ⟨lineProjector i, lineProjector_intrinsic d i⟩) (by
    constructor
    · intro i j h
      exact lineProjector_injective (congrArg Subtype.val h)
    · intro P
      obtain ⟨i, hi⟩ := (intrinsicRoot_diagonal_iff d hd P.val).mp P.property
      exact ⟨i, Subtype.ext hi.symm⟩)

theorem lineProjector_pair_readout (B : Matrix I I ℂ) (i j : I) :
    (lineProjector i * B * lineProjector j * B).trace = B i j * B j i := by
  rw [lineProjector, lineProjector, Matrix.single_mul_mul_single, Matrix.trace_single_mul]
  simp

theorem lineProjector_triangle_readout (B : Matrix I I ℂ) (i j k : I) :
    (lineProjector i * B * lineProjector j * B * lineProjector k * B).trace =
      B i j * B j k * B k i := by
  rw [lineProjector, lineProjector, lineProjector,
    Matrix.single_mul_mul_single, Matrix.single_mul_mul_single, Matrix.trace_single_mul]
  simp [mul_assoc]

theorem uniform_pair_readout (z : EdgePhases I) {i j : I} (h : i ≠ j) :
    (lineProjector i * uniformChargedResponse z * lineProjector j *
      uniformChargedResponse z).trace = 1 := by
  rw [lineProjector_pair_readout, uniformChargedResponse,
    phaseResponse_off z _ h, phaseResponse_off z _ h.symm, z.reversal i j]
  have hn := Complex.mul_conj (z.value i j)
  rw [Complex.normSq_eq_norm_sq, z.unit_norm] at hn
  simpa using hn

theorem uniform_triangle_readout (z : EdgePhases I) {i j k : I}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    (lineProjector i * uniformChargedResponse z * lineProjector j *
      uniformChargedResponse z * lineProjector k * uniformChargedResponse z).trace =
      z.value i j * z.value j k * z.value k i := by
  rw [lineProjector_triangle_readout]
  simp only [uniformChargedResponse, phaseResponse_off z _ hij,
    phaseResponse_off z _ hjk, phaseResponse_off z _ hki]

end AASCKleinGordon.StructuralSM.GenerationPacket
