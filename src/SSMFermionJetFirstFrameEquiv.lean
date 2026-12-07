import SSMFermionJetFirstFrame

/-! Constructed inverse for the full triangular first-jet operation.
No endpoint profile is identified and no preservation certificate is used. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u v
variable (R : Type v) [CommRing R] (K : Type u)

def fermionJetFirstInverseDerivative (f : (K →₀ R) ≃ₗ[R] (K →₀ R))
    (c : Fin 4 → (K →₀ R) →ₗ[R] (K →₀ R)) (mu : Fin 4) :
    (K →₀ R) →ₗ[R] (K →₀ R) :=
  -((f.symm.toLinearMap.comp (c mu)).comp f.symm.toLinearMap)

theorem fermion_jet_first_inverse_left_derivative (f : (K →₀ R) ≃ₗ[R] (K →₀ R))
    (c : Fin 4 → (K →₀ R) →ₗ[R] (K →₀ R)) :
    (fun mu => (fermionJetFirstInverseDerivative R K f c mu).comp f.toLinearMap+
      f.symm.toLinearMap.comp (c mu))=(fun _ => 0) := by
  funext mu
  ext x
  simp [fermionJetFirstInverseDerivative]

theorem fermion_jet_first_inverse_right_derivative (f : (K →₀ R) ≃ₗ[R] (K →₀ R))
    (c : Fin 4 → (K →₀ R) →ₗ[R] (K →₀ R)) :
    (fun mu => (c mu).comp f.symm.toLinearMap+
      f.toLinearMap.comp (fermionJetFirstInverseDerivative R K f c mu))=(fun _ => 0) := by
  funext mu
  ext x
  simp [fermionJetFirstInverseDerivative]

def fermionJetFirstEquiv (f : (K →₀ R) ≃ₗ[R] (K →₀ R))
    (c : Fin 4 → (K →₀ R) →ₗ[R] (K →₀ R)) :
    (FermionJetIndex K →₀ R) ≃ₗ[R] (FermionJetIndex K →₀ R) where
  toLinearMap := fermionJetFirstMap R K f.toLinearMap c
  invFun := fermionJetFirstMap R K f.symm.toLinearMap (fermionJetFirstInverseDerivative R K f c)
  left_inv := by
    intro x
    have h := fermion_jet_first_map_composition R K f.symm.toLinearMap f.toLinearMap
      (fermionJetFirstInverseDerivative R K f c) c
    rw [LinearEquiv.symm_comp,fermion_jet_first_inverse_left_derivative,
      fermion_jet_first_map_identity] at h
    exact DFunLike.congr_fun h x
  right_inv := by
    intro x
    have h := fermion_jet_first_map_composition R K f.toLinearMap f.symm.toLinearMap
      c (fermionJetFirstInverseDerivative R K f c)
    rw [LinearEquiv.comp_symm,fermion_jet_first_inverse_right_derivative,
      fermion_jet_first_map_identity] at h
    exact DFunLike.congr_fun h x

theorem fermion_jet_first_equiv_value (f : (K →₀ R) ≃ₗ[R] (K →₀ R))
    (c : Fin 4 → (K →₀ R) →ₗ[R] (K →₀ R)) (x : K →₀ R) :
    fermionJetFirstEquiv R K f c (fermionJetInsert R K none x)=
      fermionJetInsert R K none (f x) := fermion_jet_first_map_value R K _ _ _

theorem fermion_jet_first_equiv_derivative (f : (K →₀ R) ≃ₗ[R] (K →₀ R))
    (c : Fin 4 → (K →₀ R) →ₗ[R] (K →₀ R)) (mu : Fin 4) (x : K →₀ R) :
    fermionJetFirstEquiv R K f c (fermionJetInsert R K (some mu) x)=
      fermionJetInsert R K (some mu) (f x)+fermionJetInsert R K none (c mu x) :=
  fermion_jet_first_map_derivative R K _ _ _ _

end AASCKleinGordon.StructuralSM.GradedGauge
