import SSMGenerationPhaseClassReception

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open scoped ComplexOrder MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def NormalizedComparison (I : Type*) := {z : EdgePhases I // ∀ i, z.value i i = 1}

def comparisonSetoid : Setoid (NormalizedComparison I) where
  r z w := VertexGaugeEquivalent z.val w.val
  iseqv :=
    { refl := fun z => (vertexGauge_iff_triangles z.val z.val).mpr (fun _ _ _ => rfl)
      symm := fun {z w} h => (vertexGauge_iff_triangles w.val z.val).mpr
        (fun i j k => (vertexGauge_preserves_triangles h i j k).symm)
      trans := fun {z w u} hzw hwu => (vertexGauge_iff_triangles z.val u.val).mpr
        (fun i j k => (vertexGauge_preserves_triangles hzw i j k).trans
          (vertexGauge_preserves_triangles hwu i j k)) }

def ComparisonPhaseClass (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :=
  Quotient (comparisonSetoid (I := I))

/-- Every phase class is received by a constructed positive simple response.
No preferred representative is selected or added to retained physical data. -/
theorem every_phase_class_has_positive_simple_response (q : ComparisonPhaseClass I) :
    ∃ z : NormalizedComparison I, Quotient.mk comparisonSetoid z = q ∧
      (uniformChargedResponse z.val).PosDef ∧
      Function.Injective (phaseResponse_isHermitian z.val (separatedDiagonal (I := I))).eigenvalues := by
  refine Quotient.inductionOn q ?_
  intro z
  exact ⟨z, rfl, uniformChargedResponse_posDef z.val, uniformChargedResponse_simpleSpectrum z.val⟩

/-- Equal comparison classes receive actually unitarily conjugate responses,
using the proved diagonal unitary, not an assumed unitary bridge. -/
theorem same_phase_class_responses_unitary (z w : NormalizedComparison I)
    (h : Quotient.mk comparisonSetoid z = Quotient.mk comparisonSetoid w) :
    ∃ U : Matrix.unitaryGroup I ℂ,
      uniformChargedResponse w.val =
        (U : Matrix I I ℂ) * uniformChargedResponse z.val * star (U : Matrix I I ℂ) := by
  obtain ⟨u, hu⟩ := Quotient.exact h
  refine ⟨⟨vertexUnitaryMatrix u, vertexUnitaryMatrix_unitary u⟩, ?_⟩
  change phaseResponse w.val separatedDiagonal = _
  rw [hu, phaseResponse_rephase]
  rfl

end AASCKleinGordon.StructuralSM.GenerationPacket
