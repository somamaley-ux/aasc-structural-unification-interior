import SSMGenerationPhaseGaugeTransport

/-! Exact reception of normalized multiplicative comparison cochains modulo
vertex phases. Triangle phases are actual response traces on distinct triples;
no preferred vertex is retained in the equivalence relation. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

variable {I : Type*} [Fintype I] [DecidableEq I]

def trianglePhase (z : EdgePhases I) (i j k : I) : ℂ := z.value i j * z.value j k * z.value k i

theorem edge_reverse_product (z : EdgePhases I) (i j : I) : z.value i j * z.value j i = 1 := by
  rw [z.reversal i j]
  exact complex_mul_star_eq_one (z.unit_norm i j)

def VertexGaugeEquivalent (z w : EdgePhases I) : Prop := ∃ u : VertexPhases I, w = rephase z u

theorem edgePhases_ext {z w : EdgePhases I} (h : z.value = w.value) : z = w := by
  cases z; cases w; cases h; rfl

theorem vertexGauge_preserves_triangles {z w : EdgePhases I}
    (h : VertexGaugeEquivalent z w) : ∀ i j k, trianglePhase z i j k = trianglePhase w i j k := by
  obtain ⟨u, rfl⟩ := h
  exact fun i j k => (rephase_triangle_invariant z u i j k).symm

theorem triangles_receive_vertexGauge [Nonempty I] {z w : EdgePhases I}
    (htri : ∀ i j k, trianglePhase z i j k = trianglePhase w i j k) :
    VertexGaugeEquivalent z w := by
  classical
  let r : I := Classical.choice inferInstance
  let u : VertexPhases I :=
    { value := fun i => w.value i r * z.value r i
      unit_norm := fun i => by simp [norm_mul, w.unit_norm, z.unit_norm] }
  refine ⟨u, ?_⟩
  cases w with
  | mk wv wn wr =>
    apply edgePhases_ext
    funext i j
    change wv i j = (wv i r * z.value r i) * z.value i j * star (wv j r * z.value r j)
    have hw : ∀ p q, wv p q * wv q p = 1 := edge_reverse_product ⟨wv, wn, wr⟩
    have hh := htri i j r
    change z.value i j * z.value j r * z.value r i = wv i j * wv j r * wv r i at hh
    rw [StarMul.star_mul, ← z.reversal r j, ← wr j r]
    symm
    calc
      _ = (wv i r * wv r j) * (z.value i j * z.value j r * z.value r i) := by ring
      _ = (wv i r * wv r j) * (wv i j * wv j r * wv r i) := by rw [hh]
      _ = wv i j * (wv i r * wv r i) * (wv r j * wv j r) := by ring
      _ = _ := by rw [hw, hw]; ring

theorem vertexGauge_iff_triangles [Nonempty I] (z w : EdgePhases I) :
    VertexGaugeEquivalent z w ↔ ∀ i j k, trianglePhase z i j k = trianglePhase w i j k :=
  ⟨vertexGauge_preserves_triangles, triangles_receive_vertexGauge⟩

theorem all_triangles_of_distinct {z w : EdgePhases I}
    (hz : ∀ i, z.value i i = 1) (hw : ∀ i, w.value i i = 1)
    (h : ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
      trianglePhase z i j k = trianglePhase w i j k) :
    ∀ i j k, trianglePhase z i j k = trianglePhase w i j k := by
  intro i j k
  by_cases hij : i = j
  · subst j
    simp only [trianglePhase, hz, hw, one_mul, edge_reverse_product]
  by_cases hjk : j = k
  · subst k
    simp only [trianglePhase, hz, hw, mul_one, edge_reverse_product]
  by_cases hki : k = i
  · subst k
    simp only [trianglePhase, hz, hw, mul_one, edge_reverse_product]
  exact h i j k hij hjk hki

theorem vertexGauge_iff_actual_triangle_readouts [Nonempty I] (z w : EdgePhases I)
    (hz : ∀ i, z.value i i = 1) (hw : ∀ i, w.value i i = 1) :
    VertexGaugeEquivalent z w ↔ ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
      (lineProjector i * uniformChargedResponse z * lineProjector j *
        uniformChargedResponse z * lineProjector k * uniformChargedResponse z).trace =
      (lineProjector i * uniformChargedResponse w * lineProjector j *
        uniformChargedResponse w * lineProjector k * uniformChargedResponse w).trace := by
  rw [vertexGauge_iff_triangles]
  constructor
  · intro h i j k hij hjk hki
    rw [uniform_triangle_readout z hij hjk hki, uniform_triangle_readout w hij hjk hki]
    exact h i j k
  · intro h
    apply all_triangles_of_distinct hz hw
    intro i j k hij hjk hki
    simpa only [uniform_triangle_readout z hij hjk hki,
      uniform_triangle_readout w hij hjk hki, trianglePhase] using h i j k hij hjk hki

end AASCKleinGordon.StructuralSM.GenerationPacket
