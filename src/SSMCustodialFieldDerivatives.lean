import SSMCustodialScalarInvariants

/-! Constant custodial transformations act on actual ordinary field
derivatives by the proved real-linear map. Raw jet invariance is thereby
connected to a genuine derivative, without assuming an invariant jet. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialScalar

def actionContinuousLinear (L R : SU2) : Higgs →L[ℝ] Higgs :=
  (actionRealLinear L R).toContinuousLinearMap

theorem actual_field_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L R : SU2) (F : E → Higgs) (D : E →L[ℝ] Higgs) (p : E)
    (hF : HasFDerivAt F D p) :
    HasFDerivAt (fun x => action L R (F x)) ((actionContinuousLinear L R).comp D) p :=
  (actionContinuousLinear L R).hasFDerivAt.comp p hF

theorem actual_field_directional_kinetic {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (L R : SU2) (D : E →L[ℝ] Higgs) (directions : ι → E) (G : ι → ι → ℝ) :
    ordinaryKinetic G (fun i => ((actionContinuousLinear L R).comp D) (directions i)) =
      ordinaryKinetic G (fun i => D (directions i)) :=
  action_ordinaryKinetic L R G (fun i => D (directions i))

end AASCKleinGordon.StructuralSM.CustodialScalar
