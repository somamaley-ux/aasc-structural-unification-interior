import SSMGenerationIntrinsicRoots
import SSMGenerationNeutralResponse

/-! Positive simple charged anchors and their intrinsic spectral inventories.
Quark and charged-lepton endpoints are separate typed receivers; their shared
temporary presentation does not assert a physical quark/lepton pairing. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix
open scoped ComplexOrder MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def upEigenvalue (i : I) : ℝ := occurrenceNumber i ^ 2
noncomputable def leptonEigenvalue (i : I) : ℝ := (2 * occurrenceNumber i - 1) ^ 2

theorem upEigenvalue_pos (i : I) : 0 < upEigenvalue i := by
  have := occurrenceNumber_one_le i
  unfold upEigenvalue
  positivity

theorem leptonEigenvalue_pos (i : I) : 0 < leptonEigenvalue i := by
  have := occurrenceNumber_one_le i
  unfold leptonEigenvalue
  have : 0 < 2 * occurrenceNumber i - 1 := by linarith
  positivity

theorem upEigenvalue_injective : Function.Injective (upEigenvalue (I := I)) := by
  intro i j h
  apply occurrenceNumber_injective
  have hi := occurrenceNumber_one_le i
  have hj := occurrenceNumber_one_le j
  unfold upEigenvalue at h
  nlinarith

theorem leptonEigenvalue_injective : Function.Injective (leptonEigenvalue (I := I)) := by
  intro i j h
  apply occurrenceNumber_injective
  have hi := occurrenceNumber_one_le i
  have hj := occurrenceNumber_one_le j
  unfold leptonEigenvalue at h
  nlinarith

noncomputable def upResponse : Matrix I I ℂ := Matrix.diagonal (fun i => (upEigenvalue i : ℂ))
noncomputable def leptonResponse : Matrix I I ℂ := Matrix.diagonal (fun i => (leptonEigenvalue i : ℂ))

theorem upResponse_posDef : (upResponse (I := I)).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  exact_mod_cast upEigenvalue_pos i

theorem leptonResponse_posDef : (leptonResponse (I := I)).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  exact_mod_cast leptonEigenvalue_pos i

structure QuarkRoot (I : Type*) [Fintype I] [DecidableEq I] where
  projector : Matrix I I ℂ
  intrinsic : IntrinsicRoot upResponse projector

structure LeptonEndpoint (I : Type*) [Fintype I] [DecidableEq I] where
  projector : Matrix I I ℂ
  intrinsic : IntrinsicRoot leptonResponse projector

noncomputable def quarkRootEquiv : I ≃ QuarkRoot I :=
  (intrinsicRootEquiv (fun i => (upEigenvalue i : ℂ))
    (fun _ _ h => upEigenvalue_injective (Complex.ofReal_injective h))).trans
  { toFun := fun p => ⟨p.val, p.property⟩
    invFun := fun p => ⟨p.projector, p.intrinsic⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

noncomputable def leptonEndpointEquiv : I ≃ LeptonEndpoint I :=
  (intrinsicRootEquiv (fun i => (leptonEigenvalue i : ℂ))
    (fun _ _ h => leptonEigenvalue_injective (Complex.ofReal_injective h))).trans
  { toFun := fun p => ⟨p.val, p.property⟩
    invFun := fun p => ⟨p.projector, p.intrinsic⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

@[simp] theorem quarkRootEquiv_projector (i : I) :
    (quarkRootEquiv i).projector = lineProjector i := rfl

@[simp] theorem leptonEndpointEquiv_projector (i : I) :
    (leptonEndpointEquiv i).projector = lineProjector i := rfl

end AASCKleinGordon.StructuralSM.GenerationPacket
