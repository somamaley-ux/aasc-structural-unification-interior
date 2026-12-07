import SSMCustodialFieldDerivatives

/-! The ordinary scalar density is computed from the same old potential
and the actual ordinary derivative pairing. This is the scalar target only. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialScalar

def ordinaryScalarDensity {ι : Type*} [Fintype ι]
    (G : ι → ι → ℝ) (lam v : ℝ) (H : Higgs) (dH : ι → Higgs) : ℝ :=
  -ordinaryKinetic G dH-LocalLaw.Higgs.potential lam v H

theorem actual_ordinary_scalar_density_invariant {ι : Type*} [Fintype ι]
    (L R : SU2) (G : ι → ι → ℝ) (lam v : ℝ) (H : Higgs) (dH : ι → Higgs) :
    ordinaryScalarDensity G lam v (action L R H) (fun i => action L R (dH i)) =
      ordinaryScalarDensity G lam v H dH := by
  rw [ordinaryScalarDensity,ordinaryScalarDensity,action_ordinaryKinetic,action_old_potential]

theorem actual_differentiated_scalar_density_invariant {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (L R : SU2) (G : ι → ι → ℝ) (lam v : ℝ) (F : E → Higgs)
    (D : E →L[ℝ] Higgs) (directions : ι → E) (p : E)
    (hF : HasFDerivAt F D p) :
    HasFDerivAt (fun x => action L R (F x)) ((actionContinuousLinear L R).comp D) p ∧
    ordinaryScalarDensity G lam v (action L R (F p))
      (fun i => ((actionContinuousLinear L R).comp D) (directions i)) =
        ordinaryScalarDensity G lam v (F p) (fun i => D (directions i)) := by
  exact ⟨actual_field_derivative L R F D p hF,
    actual_ordinary_scalar_density_invariant L R G lam v (F p) (fun i => D (directions i))⟩

end AASCKleinGordon.StructuralSM.CustodialScalar
