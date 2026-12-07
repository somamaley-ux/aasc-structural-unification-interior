import SSMFermionJetFreeAction

/-! Actual triangular first-jet substitution. The value and derivative
slots remain independent generators. A nonconstant frame has both its
value f and first derivative c; its composition obeys the product rule.
This algebraic construction does not assume a kinetic covariance square. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u v
variable (R : Type v) [CommRing R] (K : Type u)

def fermionJetFirstCorrection (c : Fin 4 → (K →₀ R) →ₗ[R] (K →₀ R)) :
    (FermionJetIndex K →₀ R) →ₗ[R] (FermionJetIndex K →₀ R) :=
  (fermionJetInsert R K none).comp
    (∑ mu : Fin 4,(c mu).comp (fermionJetProject R K (some mu)))

def fermionJetFirstMap (f : (K →₀ R) →ₗ[R] (K →₀ R))
    (c : Fin 4 → (K →₀ R) →ₗ[R] (K →₀ R)) :
    (FermionJetIndex K →₀ R) →ₗ[R] (FermionJetIndex K →₀ R) :=
  fermionJetFreeMap R K f+fermionJetFirstCorrection R K c

theorem fermion_jet_first_map_value (f : (K →₀ R) →ₗ[R] (K →₀ R))
    (c : Fin 4 → (K →₀ R) →ₗ[R] (K →₀ R)) (x : K →₀ R) :
    fermionJetFirstMap R K f c (fermionJetInsert R K none x)=fermionJetInsert R K none (f x) := by
  classical
  simp only [fermionJetFirstMap,LinearMap.add_apply,fermion_jet_free_map_insert,
    fermionJetFirstCorrection,LinearMap.comp_apply,LinearMap.sum_apply]
  have zero : ∀ mu : Fin 4,fermionJetProject R K (some mu) (fermionJetInsert R K none x)=0 := by
    intro mu
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy,add_zero]
    | single k r => simp
  simp [zero]

theorem fermion_jet_first_map_derivative (f : (K →₀ R) →ₗ[R] (K →₀ R))
    (c : Fin 4 → (K →₀ R) →ₗ[R] (K →₀ R)) (mu : Fin 4) (x : K →₀ R) :
    fermionJetFirstMap R K f c (fermionJetInsert R K (some mu) x)=
      fermionJetInsert R K (some mu) (f x)+fermionJetInsert R K none (c mu x) := by
  classical
  simp only [fermionJetFirstMap,LinearMap.add_apply,fermion_jet_free_map_insert,
    fermionJetFirstCorrection,LinearMap.comp_apply,LinearMap.sum_apply]
  have proj (nu : Fin 4) :
      fermionJetProject R K (some nu) (fermionJetInsert R K (some mu) x)=if mu=nu then x else 0 := by
    by_cases h : mu=nu
    · subst nu;simpa using fermion_jet_project_insert R K (some mu) x
    · induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add,hx,hy];simp [h]
      | single k r => simp [h]
  simp only [proj]
  rw [Finset.sum_eq_single mu]
  · simp
  · intro nu _ h;simp [Ne.symm h]
  · intro h;exact False.elim (h (Finset.mem_univ mu))

theorem fermion_jet_first_map_composition
    (f g : (K →₀ R) →ₗ[R] (K →₀ R))
    (c d : Fin 4 → (K →₀ R) →ₗ[R] (K →₀ R)) :
    (fermionJetFirstMap R K f c).comp (fermionJetFirstMap R K g d)=
      fermionJetFirstMap R K (f.comp g) (fun mu => (c mu).comp g+f.comp (d mu)) := by
  apply Finsupp.lhom_ext
  intro k r
  rcases k with ⟨k,j⟩
  have ins (j : FermionJetSlot) : Finsupp.single (k,j) r=
      fermionJetInsert R K j (Finsupp.single k r) := (fermion_jet_insert_single R K j k r).symm
  rw [ins]
  cases j with
  | none => simp only [LinearMap.comp_apply,fermion_jet_first_map_value]
  | some mu =>
    simp only [LinearMap.comp_apply,fermion_jet_first_map_derivative,map_add,
      fermion_jet_first_map_value,LinearMap.add_apply]
    exact add_assoc _ _ _

theorem fermion_jet_first_map_identity :
    fermionJetFirstMap R K LinearMap.id (fun _ => 0)=LinearMap.id := by
  apply Finsupp.lhom_ext
  rintro ⟨k,j⟩ r
  have ins : Finsupp.single (k,j) r=fermionJetInsert R K j (Finsupp.single k r) :=
    (fermion_jet_insert_single R K j k r).symm
  rw [ins]
  cases j with
  | none => rw [fermion_jet_first_map_value];rfl
  | some mu =>
    rw [fermion_jet_first_map_derivative]
    simp only [LinearMap.id_apply,LinearMap.zero_apply,map_zero,add_zero]

end AASCKleinGordon.StructuralSM.GradedGauge
