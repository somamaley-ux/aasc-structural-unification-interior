import SSMGradedGaugeFaithfulExtraction
import SSMSpecialUnitaryCommonKernel

/-! The fixed nonempty chiral family profile detects the retained actual
common kernel. This is a receiving fact for that branch, not a derivation of
the branch or a quantum anomaly calculation. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open ActualGauge
universe u

theorem transport_representation_identity_iff {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : G →* (V ≃ₗ[ℂ] V)) (e : V ≃ₗ[ℂ] W) (g : G) :
    transportRepresentation ρ e g=1 ↔ ρ g=1 := by
  constructor
  · intro h
    apply LinearEquiv.ext
    intro x
    apply e.injective
    have hh := congrArg (fun U : W ≃ₗ[ℂ] W => U (e x)) h
    simpa [transportRepresentation] using hh
  · intro h
    ext x
    simp [transportRepresentation,h]

variable (I : Type u) [Nonempty I]

theorem physical_odd_identity_forces_common_kernel (g : SMGroup)
    (h : physicalOddRepresentation I g=1) : g∈smCommonKernel := by
  classical
  let i : I := Classical.choice inferInstance
  have hp : productRepresentation (fieldTupleRepresentation I)
      (conjugateFieldTupleRepresentation I) g=1 :=
    (transport_representation_identity_iff _ (oddComponentCoordinates I).symm g).mp h
  have hf : fieldTupleRepresentation I g=1 := by
    apply LinearEquiv.ext
    intro x
    exact congrArg (fun U : (FieldTuple I×FieldTuple I) ≃ₗ[ℂ] (FieldTuple I×FieldTuple I) =>
      (U (x,0)).1) hp
  have hd : componentDown g=1 := by
    apply LinearEquiv.ext
    intro x
    exact congrArg (fun U : FieldTuple I ≃ₗ[ℂ] FieldTuple I =>
      (U (0,0,0,(fun _ => x),0)).2.2.2.1 (i,0)) hf
  have hl : componentLepton g=1 := by
    apply LinearEquiv.ext
    intro x
    exact congrArg (fun U : FieldTuple I ≃ₗ[ℂ] FieldTuple I =>
      (U (0,(fun _ => x),0,0,0)).2.1 (i,0)) hf
  have he : componentCharged g=1 := by
    apply LinearEquiv.ext
    intro x
    exact congrArg (fun U : FieldTuple I ≃ₗ[ℂ] FieldTuple I =>
      (U (0,0,0,0,(fun _ => x))).2.2.2.2 (i,0)) hf
  have hd' : smDown g=1 :=
    (transport_representation_identity_iff smDown (dualCoordinates (Fin 3)) g).mp hd
  have hh := three_carriers_compute_common_kernel (ambientInclusion g) hd' hl he
  exact (commonKernel_iff (ambientInclusion g)).mpr hh

end AASCKleinGordon.StructuralSM.GradedGauge
