import SSMGenerationAdditivePhaseBridge
import SSMGenerationChargedInventory
import SSMUnitaryFlavorAction
import SSMComplexTraceConjugation

/-! Actual simultaneous-unitary weak-CP criterion of the constructed Dirac
response pair. The full simple-anchor stabilizer is derived to be diagonal. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix
open scoped ComplexOrder MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

def conjugatePhases (z : EdgePhases I) : EdgePhases I where
  value i j := star (z.value i j)
  unit_norm i j := by simp [z.unit_norm]
  reversal i j := congrArg star (z.reversal i j)

theorem conjugatePhases_triangle (z : EdgePhases I) (i j k : I) :
    trianglePhase (conjugatePhases z) i j k = star (trianglePhase z i j k) := by
  simp only [trianglePhase, conjugatePhases, StarMul.star_mul]
  ring

theorem unitary_commuting_diagonal (d : I → ℂ) (hd : Function.Injective d)
    (U : unitary (Matrix I I ℂ))
    (h : Flavor.conjugate U (Matrix.diagonal d) = Matrix.diagonal d) :
    (U : Matrix I I ℂ) = Matrix.diagonal (fun i => (U : Matrix I I ℂ) i i) := by
  have hc := congrArg (fun M : Matrix I I ℂ => M * (U : Matrix I I ℂ)) h
  simp only [Flavor.conjugate, Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one] at hc
  ext i j
  by_cases hij : i = j
  · subst j; simp
  · have hh := congrArg (fun M : Matrix I I ℂ => M i j) hc
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hh
    have hm : (d j - d i) * (U : Matrix I I ℂ) i j = 0 := by linear_combination hh
    have hz := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (hd.ne (Ne.symm hij)))
    simp [Matrix.diagonal, hij, hz]

theorem diagonal_unitary_vertex_norm (U : unitary (Matrix I I ℂ))
    (h : (U : Matrix I I ℂ) = Matrix.diagonal (fun i => (U : Matrix I I ℂ) i i)) (i : I) :
    ‖(U : Matrix I I ℂ) i i‖ = 1 := by
  have hh := congrArg (fun M : Matrix I I ℂ => M i i) (Unitary.coe_mul_star_self U)
  simp only [Unitary.coe_star, Matrix.one_apply_eq] at hh
  rw [h] at hh
  change (Matrix.diagonal (fun i => (U : Matrix I I ℂ) i i) *
    (Matrix.diagonal (fun i => (U : Matrix I I ℂ) i i))ᴴ) i i = 1 at hh
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] at hh
  simp only [Matrix.diagonal_apply_eq, Pi.mul_apply, Pi.star_apply] at hh
  have hn := congrArg norm hh
  simp only [norm_mul, norm_star, norm_one] at hn
  have hp := norm_nonneg ((U : Matrix I I ℂ) i i)
  nlinarith

theorem uniformResponse_conjugatePhases (z : EdgePhases I) :
    uniformChargedResponse (conjugatePhases z) =
      TraceSeparation.entryConj (uniformChargedResponse z) := by
  ext i j
  by_cases h : i = j
  · subst j; simp [uniformChargedResponse, TraceSeparation.entryConj]
  · simp [uniformChargedResponse, phaseResponse, conjugatePhases, TraceSeparation.entryConj, h]

theorem upResponse_entryConj : TraceSeparation.entryConj (upResponse (I := I)) = upResponse := by
  ext i j
  by_cases h : i = j
  · subst j; simp [upResponse, TraceSeparation.entryConj]
  · simp [upResponse, TraceSeparation.entryConj, Matrix.diagonal, h]

def ResponseWeakCP (z : EdgePhases I) : Prop :=
  ∃ U : unitary (Matrix I I ℂ),
    Flavor.conjugate U upResponse = TraceSeparation.entryConj upResponse ∧
    Flavor.conjugate U (uniformChargedResponse z) =
      TraceSeparation.entryConj (uniformChargedResponse z)

theorem responseWeakCP_iff_vertexGauge (z : EdgePhases I) (hz : ∀ i, z.value i i = 1) :
    ResponseWeakCP z ↔ VertexGaugeEquivalent z (conjugatePhases z) := by
  constructor
  · rintro ⟨U, hA, hB⟩
    rw [upResponse_entryConj] at hA
    have hd : Function.Injective (fun i : I => (upEigenvalue i : ℂ)) :=
      fun _ _ h => upEigenvalue_injective (Complex.ofReal_injective h)
    have hU := unitary_commuting_diagonal _ hd U hA
    let u : VertexPhases I :=
      { value := fun i => (U : Matrix I I ℂ) i i
        unit_norm := diagonal_unitary_vertex_norm U hU }
    refine ⟨u, ?_⟩
    apply edgePhases_ext
    funext i j
    by_cases hij : i = j
    · subst j
      simp [conjugatePhases, rephase, hz, complex_mul_conj_eq_one (u.unit_norm i)]
    · have he : phaseResponse (rephase z u) separatedDiagonal =
          uniformChargedResponse (conjugatePhases z) := by
        rw [phaseResponse_rephase]
        change Flavor.conjugate ⟨vertexUnitaryMatrix u, vertexUnitaryMatrix_unitary u⟩
          (uniformChargedResponse z) = _
        have hu : vertexUnitaryMatrix u = (U : Matrix I I ℂ) := hU.symm
        change vertexUnitaryMatrix u * _ * star (vertexUnitaryMatrix u) = _
        rw [hu]
        exact hB.trans (uniformResponse_conjugatePhases z).symm
      have hh := congrArg (fun M : Matrix I I ℂ => M i j) he
      simpa only [phaseResponse_off _ _ hij, uniformChargedResponse] using hh.symm
  · rintro ⟨u, hu⟩
    let U : unitary (Matrix I I ℂ) := ⟨vertexUnitaryMatrix u, vertexUnitaryMatrix_unitary u⟩
    refine ⟨U, ?_, ?_⟩
    · rw [upResponse_entryConj]
      change Matrix.diagonal u.value * Matrix.diagonal _ * (Matrix.diagonal u.value)ᴴ = _
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst j
        simp only [Matrix.diagonal_apply_eq, Pi.mul_apply, Pi.star_apply]
        have hnorm := complex_mul_star_eq_one (u.unit_norm i)
        calc _ = (upEigenvalue i : ℂ) * (u.value i * star (u.value i)) := by ring
             _ = _ := by rw [hnorm, mul_one]; simp [upResponse]
      · simp [upResponse, Matrix.diagonal, hij]
    · rw [← uniformResponse_conjugatePhases, hu]
      exact (phaseResponse_rephase z u separatedDiagonal).symm

theorem responseWeakCP_iff_real_triangles [Nonempty I]
    (z : EdgePhases I) (hz : ∀ i, z.value i i = 1) :
    ResponseWeakCP z ↔ ∀ i j k, (trianglePhase z i j k).im = 0 := by
  rw [responseWeakCP_iff_vertexGauge z hz, vertexGauge_iff_triangles]
  simp only [conjugatePhases_triangle]
  constructor
  · intro h i j k
    have hh := congrArg Complex.im (h i j k)
    simp only [Complex.star_def, Complex.conj_im] at hh
    linarith
  · intro h i j k
    apply Complex.ext <;> simp [Complex.star_def, h i j k]

theorem accepted_live_iff_response_weakCP_violation [Nonempty I]
    (a : ComparisonCochain I PhaseAdditive) :
    ¬a.doubled.IsGradient ↔ ¬ResponseWeakCP (cochainPhases a) := by
  rw [responseWeakCP_iff_real_triangles _ (cochainPhases_diagonal a),
    doubled_not_gradient_iff_nonreal_triangle]
  push_neg
  rfl

end AASCKleinGordon.StructuralSM.GenerationPacket
