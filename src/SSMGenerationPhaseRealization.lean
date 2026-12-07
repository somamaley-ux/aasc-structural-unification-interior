import SSMGenerationIntrinsicRoots

/-! Uniform phase-rich actual charged responses: each unit complex triangle
holonomy is received by a positive simple-spectrum response on the whole finite
carrier. A chosen edge only constructs a witness; it is not a retained selector. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open scoped ComplexOrder MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

def singleEdgePhases (i j : I) (hij : i ≠ j) (w : ℂ) (hw : ‖w‖ = 1) : EdgePhases I where
  value p q := if p = i ∧ q = j then w else if p = j ∧ q = i then star w else 1
  unit_norm p q := by
    split_ifs <;> simp [hw]
  reversal p q := by
    by_cases hpi : p = i <;> by_cases hpj : p = j <;>
      by_cases hqi : q = i <;> by_cases hqj : q = j <;>
      simp_all [and_comm]

theorem singleEdgePhases_triangle (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (w : ℂ) (hw : ‖w‖ = 1) :
    (singleEdgePhases i j hij w hw).value i j *
      (singleEdgePhases i j hij w hw).value j k *
      (singleEdgePhases i j hij w hw).value k i = w := by
  simp [singleEdgePhases, hij, hij.symm, hjk, hjk.symm, hki, hki.symm]

theorem every_unit_triangle_phase_realized (i j k : I)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (w : ℂ) (hw : ‖w‖ = 1) :
    ∃ z : EdgePhases I,
      (uniformChargedResponse z).PosDef ∧
      Function.Injective (phaseResponse_isHermitian z (separatedDiagonal (I := I))).eigenvalues ∧
      (lineProjector i * uniformChargedResponse z * lineProjector j *
        uniformChargedResponse z * lineProjector k * uniformChargedResponse z).trace = w := by
  let z := singleEdgePhases i j hij w hw
  refine ⟨z, uniformChargedResponse_posDef z, uniformChargedResponse_simpleSpectrum z, ?_⟩
  rw [uniform_triangle_readout z hij hjk hki]
  exact singleEdgePhases_triangle i j k hij hjk hki w hw

end AASCKleinGordon.StructuralSM.GenerationPacket
