import SSMSourceQualifiedQuarkHermitian

/-! Actual conjugate-index involutions and equivariant paired profiles for
the frozen physical SM action. Independent dual coordinates remain independent
generators. No field is identified with its conjugate; this is an involutive
coordinate transformation commuting with the actual representation. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge

open ActualGauge
universe u

def evenConjugateIndex : ChargedSM.EvenIndex → ChargedSM.EvenIndex
  | .inl k => .inr k
  | .inr k => .inl k

def oddConjugateIndex (I : Type u) : OddIndex I → OddIndex I
  | .inl (k,b) => .inl (k,!b)
  | .inr (k,b) => .inr (k,!b)

theorem evenConjugateIndex_involutive : Function.Involutive evenConjugateIndex := by
  intro k
  cases k <;> rfl

theorem oddConjugateIndex_involutive (I : Type u) : Function.Involutive (oddConjugateIndex I) := by
  intro k
  rcases k with (⟨k,b⟩ | ⟨k,b⟩) <;> cases b <;> rfl

def conjugateProfile {K : Type u} (σ : K → K) (x : K → ℂ) : K → ℂ :=
  fun k => star (x (σ k))

theorem conjugateProfile_involutive {K : Type u} (σ : K → K)
    (involutive : Function.Involutive σ) : Function.Involutive (conjugateProfile σ) := by
  intro x
  ext k
  simp [conjugateProfile, involutive k]

theorem coordinate_dual_conjugate_reverse
    {G : Type*} [Group G] (K : Type u) [Fintype K]
    (ρ : G →* ((K → ℂ) ≃ₗ[ℂ] (K → ℂ))) (g : G)
    (preserves : ∀ x y, standardHermitian (ρ g x) (ρ g y) = standardHermitian x y)
    (x : K → ℂ) :
    ρ g (fun k => star (x k)) = fun k => star (coordinateDualRepresentation K ρ g x k) := by
  have h := coordinate_dual_of_actual_hermitian_preservation K ρ g preserves
    (fun k => star (x k))
  have hh := congrArg (fun f : K → ℂ => fun k => star (f k)) h
  simpa only [star_star] using hh.symm

theorem scalar_dual_of_actual_preservation {G : Type*} [Group G]
    (ρ : G →* (ℂ ≃ₗ[ℂ] ℂ)) (g : G)
    (preserves : ∀ x y, star (ρ g x) * ρ g y = star x * y) (x : ℂ) :
    transportRepresentation (contragredient.comp ρ) scalarDualCoordinates g (star x) =
      star (ρ g x) := by
  change ((ρ g).symm 1) * star x = _
  have hp := preserves x ((ρ g).symm 1)
  simpa [mul_comm] using hp.symm

def conjugateFieldTuple {I : Type u} (x : FieldTuple I) : FieldTuple I :=
  (fun p k => star (x.1 p k),
   fun p k => star (x.2.1 p k),
   fun p k => star (x.2.2.1 p k),
   fun p k => star (x.2.2.2.1 p k),
   fun p => star (x.2.2.2.2 p))

theorem conjugateFieldTuple_involutive (I : Type u) :
    Function.Involutive (conjugateFieldTuple (I := I)) := by
  intro x
  rcases x with ⟨q,l,u,d,e⟩
  simp [conjugateFieldTuple]

theorem actual_conjugate_field_tuple_square (I : Type u) (g : SMGroup) (x : FieldTuple I) :
    conjugateFieldTupleRepresentation I g (conjugateFieldTuple x) =
      conjugateFieldTuple (fieldTupleRepresentation I g x) := by
  rcases x with ⟨q,l,u,d,e⟩
  apply Prod.ext
  · funext p
    exact coordinate_dual_of_actual_hermitian_preservation _ componentQuark g
      (actual_quark_preserves_standardHermitian g) (q p)
  · apply Prod.ext
    · funext p
      exact coordinate_dual_of_actual_hermitian_preservation _ componentLepton g
        (actual_lepton_preserves_standardHermitian g) (l p)
    · apply Prod.ext
      · funext p
        exact coordinate_dual_of_actual_hermitian_preservation _ componentUp g
          (actual_up_preserves_standardHermitian g) (u p)
      · apply Prod.ext
        · funext p
          exact coordinate_dual_of_actual_hermitian_preservation _ componentDown g
            (actual_down_preserves_standardHermitian g) (d p)
        · funext p
          exact scalar_dual_of_actual_preservation componentCharged g
            (actual_charged_preserves_scalarHermitian g) (e p)

theorem actual_original_field_tuple_square (I : Type u) (g : SMGroup) (x : FieldTuple I) :
    fieldTupleRepresentation I g (conjugateFieldTuple x) =
      conjugateFieldTuple (conjugateFieldTupleRepresentation I g x) := by
  have h := actual_conjugate_field_tuple_square I g (conjugateFieldTuple x)
  have hh := congrArg conjugateFieldTuple h
  rw [(conjugateFieldTuple_involutive I) x,
    (conjugateFieldTuple_involutive I) (fieldTupleRepresentation I g (conjugateFieldTuple x))] at hh
  exact hh.symm

theorem odd_conjugate_profile_coordinates (I : Type u) (x : OddIndex I → ℂ) :
    oddComponentCoordinates I (conjugateProfile (oddConjugateIndex I) x) =
      (conjugateFieldTuple ((oddComponentCoordinates I x).2),
       conjugateFieldTuple ((oddComponentCoordinates I x).1)) := rfl

theorem actual_odd_profile_coordinates (I : Type u) (g : SMGroup) (x : OddIndex I → ℂ) :
    oddComponentCoordinates I (physicalOddRepresentation I g x) =
      (fieldTupleRepresentation I g ((oddComponentCoordinates I x).1),
       conjugateFieldTupleRepresentation I g ((oddComponentCoordinates I x).2)) := by
  simp [physicalOddRepresentation, transportRepresentation, productRepresentation]

theorem actual_odd_conjugate_profile_commutes (I : Type u) (g : SMGroup) (x : OddIndex I → ℂ) :
    physicalOddRepresentation I g (conjugateProfile (oddConjugateIndex I) x) =
      conjugateProfile (oddConjugateIndex I) (physicalOddRepresentation I g x) := by
  apply (oddComponentCoordinates I).injective
  rw [actual_odd_profile_coordinates, odd_conjugate_profile_coordinates,
    odd_conjugate_profile_coordinates, actual_odd_profile_coordinates]
  apply Prod.ext
  · exact actual_original_field_tuple_square I g _
  · exact actual_conjugate_field_tuple_square I g _

theorem actual_even_conjugate_profile_commutes (g : SMGroup) (x : ChargedSM.EvenIndex → ℂ) :
    physicalEvenRepresentation g (conjugateProfile evenConjugateIndex x) =
      conjugateProfile evenConjugateIndex (physicalEvenRepresentation g x) := by
  ext k
  cases k with
  | inl k =>
    exact congrFun (coordinate_dual_conjugate_reverse _ componentHiggs g
      (actual_higgs_preserves_standardHermitian g) (fun j => x (.inr j))) k
  | inr k =>
    exact congrFun (coordinate_dual_of_actual_hermitian_preservation _ componentHiggs g
      (actual_higgs_preserves_standardHermitian g) (fun j => x (.inl j))) k

end AASCKleinGordon.StructuralSM.GradedGauge
