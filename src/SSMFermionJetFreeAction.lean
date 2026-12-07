import SSMFermionJetConservative

/-! Actual independent extension of linear operations to every first-jet
slot. No covariance conclusion is assumed: composition and the original
value-slot square follow from the free construction. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u v
variable (R : Type v) [CommRing R] (K : Type u)

def fermionJetFreeMap (f : (K →₀ R) →ₗ[R] (K →₀ R)) :
    (FermionJetIndex K →₀ R) →ₗ[R] (FermionJetIndex K →₀ R) :=
  Finsupp.lsum R (fun k => (fermionJetInsert R K k.2).comp (f.comp (Finsupp.lsingle k.1)))

@[simp] theorem fermion_jet_free_map_single
    (f : (K →₀ R) →ₗ[R] (K →₀ R)) (k : K) (j : FermionJetSlot) (r : R) :
    fermionJetFreeMap R K f (Finsupp.single (k,j) r)=
      fermionJetInsert R K j (f (Finsupp.single k r)) := by
  simp [fermionJetFreeMap]

theorem fermion_jet_free_map_insert
    (f : (K →₀ R) →ₗ[R] (K →₀ R)) (j : FermionJetSlot) (x : K →₀ R) :
    fermionJetFreeMap R K f (fermionJetInsert R K j x)=fermionJetInsert R K j (f x) := by
  have h : (fermionJetFreeMap R K f).comp (fermionJetInsert R K j)=
      (fermionJetInsert R K j).comp f := by
    apply Finsupp.lhom_ext
    intro k r
    simp
  exact DFunLike.congr_fun h x

theorem fermion_jet_free_map_id :
    fermionJetFreeMap R K LinearMap.id=LinearMap.id := by
  apply Finsupp.lhom_ext
  rintro ⟨k,j⟩ r
  simp

theorem fermion_jet_free_map_comp
    (f g : (K →₀ R) →ₗ[R] (K →₀ R)) :
    (fermionJetFreeMap R K g).comp (fermionJetFreeMap R K f)=
      fermionJetFreeMap R K (g.comp f) := by
  apply Finsupp.lhom_ext
  rintro ⟨k,j⟩ r
  simp only [LinearMap.comp_apply,fermion_jet_free_map_single,fermion_jet_free_map_insert]

def fermionJetFreeEquiv (e : (K →₀ R) ≃ₗ[R] (K →₀ R)) :
    (FermionJetIndex K →₀ R) ≃ₗ[R] (FermionJetIndex K →₀ R) where
  toLinearMap := fermionJetFreeMap R K e.toLinearMap
  invFun := fermionJetFreeMap R K e.symm.toLinearMap
  left_inv := by
    intro x
    have h := DFunLike.congr_fun (fermion_jet_free_map_comp R K e.toLinearMap e.symm.toLinearMap) x
    simpa only [LinearMap.comp_apply,LinearEquiv.symm_comp,fermion_jet_free_map_id,
      LinearMap.id_apply] using h
  right_inv := by
    intro x
    have h := DFunLike.congr_fun (fermion_jet_free_map_comp R K e.symm.toLinearMap e.toLinearMap) x
    simpa only [LinearMap.comp_apply,LinearEquiv.comp_symm,fermion_jet_free_map_id,
      LinearMap.id_apply] using h

@[simp] theorem fermion_jet_free_equiv_apply
    (e : (K →₀ R) ≃ₗ[R] (K →₀ R)) (x : FermionJetIndex K →₀ R) :
    fermionJetFreeEquiv R K e x=fermionJetFreeMap R K e.toLinearMap x := rfl

def fermionJetFreeRepresentation {G : Type*} [Group G]
    (rho : G →* ((K →₀ R) ≃ₗ[R] (K →₀ R))) :
    G →* ((FermionJetIndex K →₀ R) ≃ₗ[R] (FermionJetIndex K →₀ R)) where
  toFun g := fermionJetFreeEquiv R K (rho g)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change fermionJetFreeMap R K (rho 1).toLinearMap x=x
    rw [map_one]
    exact DFunLike.congr_fun (fermion_jet_free_map_id R K) x
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    change fermionJetFreeMap R K (rho (g*h)).toLinearMap x=
      fermionJetFreeMap R K (rho g).toLinearMap
        (fermionJetFreeMap R K (rho h).toLinearMap x)
    rw [map_mul]
    exact (DFunLike.congr_fun
      (fermion_jet_free_map_comp R K (rho h).toLinearMap (rho g).toLinearMap) x).symm

theorem fermion_jet_representation_original_square {G : Type*} [Group G]
    (rho : G →* ((K →₀ R) ≃ₗ[R] (K →₀ R))) (g : G) (x : K →₀ R) :
    fermionJetFreeRepresentation R K rho g (fermionJetInsert R K none x)=
      fermionJetInsert R K none (rho g x) :=
  fermion_jet_free_map_insert R K (rho g).toLinearMap none x

end AASCKleinGordon.StructuralSM.GradedGauge
