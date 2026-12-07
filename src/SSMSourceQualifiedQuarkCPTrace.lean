import SSMFullFlavorOrbit
import SSMSourceQualifiedMajoranaAction

/-! Exact all-rank classical quark generalized-CP coefficient equations.
SYM5 T12 uses existence of compatible unitary maps, not apparent reality of
entries. A complete complex trace package supplies such maps on every rank
stratum. This does not identify a generic Jarlskog formula on singular strata,
prove an invariant-ring presentation, or license quantum/anomaly/theta fields.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.CPReflection
open Matrix MatrixGram FiniteWords Flavor TraceSeparation Stabilizer
variable {I : Type*} [Fintype I] [DecidableEq I]

def conjugateQuarkCoefficients (Y : YukawaPair I) : YukawaPair I :=
  ⟨entryConj Y.up,entryConj Y.down⟩

omit [DecidableEq I] in
theorem actual_conjugated_left_grams (Y : YukawaPair I) :
    leftGrams (conjugateQuarkCoefficients Y) = fun b => entryConj (leftGrams Y b) := by
  funext b
  cases b <;>
    simp only [leftGrams,conjugateQuarkCoefficients,entryConj_mul,entry_conjugation_star]

theorem actual_complex_trace_fixed_iff_conjugate_pair_signature
    (Y : YukawaPair I) (L : ℕ) :
    (∀ w : List Bool,w.length ≤ L →
      Matrix.trace (word (leftGrams Y) w) = star (Matrix.trace (word (leftGrams Y) w))) ↔
    TraceWordsEqual (leftGrams Y) (leftGrams (conjugateQuarkCoefficients Y)) L := by
  rw [actual_conjugated_left_grams]
  constructor
  · intro h w hw
    rw [word_entryConj,trace_entryConj]
    exact h w hw
  · intro h w hw
    have value := h w hw
    rw [word_entryConj,trace_entryConj] at value
    exact value

theorem full_complex_trace_cp_iff_actual_generalized_cp_equations
    (N : ℕ) (positive : 0<N) (Y : YukawaPair (Fin N)) :
    (∀ w : List Bool,w.length ≤ 2*N*N-1 →
      Matrix.trace (word (leftGrams Y) w) = star (Matrix.trace (word (leftGrams Y) w))) ↔
    ∃ Q u d : unitary (Mat (Fin N)),
      (Q : Mat (Fin N))*Y.up*star (u : Mat (Fin N)) = entryConj Y.up ∧
      (Q : Mat (Fin N))*Y.down*star (d : Mat (Fin N)) = entryConj Y.down := by
  rw [actual_complex_trace_fixed_iff_conjugate_pair_signature,
    finite_mixed_traces_iff_full_flavor_orbit N positive]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g.1,g.2.1,g.2.2,congrArg YukawaPair.up hg,congrArg YukawaPair.down hg⟩
  · rintro ⟨Q,u,d,hup,hdown⟩
    refine ⟨(Q,u,d),?_⟩
    change YukawaPair.mk _ _ = YukawaPair.mk _ _
    congr 1

end AASCKleinGordon.StructuralSM.SourceQualified.CPReflection
