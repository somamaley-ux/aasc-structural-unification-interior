import SSMSourceQualifiedImage

/-! The WHOLE implementing-map family for a retained source attachment.
`X` and `A` are genuine raw data with their actual actions. Projection to an
`X`-orbit does not erase `A`. A base implementation is not required to lift A;
the exact remaining obstruction is a computed stabilizer-action equation.
No desired source-classifier, chosen-unitary prescription or compatibility flag
is an input. A physical specialization must construct both actual actions. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.LiftFamily
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
variable {A : Type w} [MulAction G A]

def implementingMaps (x y : X) : Set G := {g | g • x = y}

def fullSourceComparison (x y : X) (a b : A) : Prop :=
  ∃ g : G, g ∈ implementingMaps x y ∧ g • a = b

theorem full_comparison_preserves_projected_orbit (x y : X) (a b : A)
    (h : fullSourceComparison (G := G) x y a b) : ∃ g : G, g • x = y := by
  obtain ⟨g, hg, _⟩ := h
  exact ⟨g, hg⟩

theorem whole_implementing_family_from_any_base_map (x y : X)
    (g₀ : G) (h₀ : g₀ • x = y) (g : G) :
    g ∈ implementingMaps x y ↔ ∃ s : G, s • x = x ∧ g = g₀ * s := by
  constructor
  · intro hg
    refine ⟨g₀⁻¹ * g, ?_, by simp⟩
    change (g₀⁻¹ * g) • x = x
    rw [mul_smul, hg, ← h₀]
    simp
  · rintro ⟨s, hs, rfl⟩
    change (g₀ * s) • x = y
    rw [mul_smul, hs, h₀]

theorem actual_full_source_lift_iff_stabilizer_equation (x y : X) (a b : A)
    (g₀ : G) (h₀ : g₀ • x = y) :
    fullSourceComparison (G := G) x y a b ↔
      ∃ s : G, s • x = x ∧ (g₀ * s) • a = b := by
  constructor
  · rintro ⟨g, hg, ha⟩
    obtain ⟨s, hs, hgs⟩ := (whole_implementing_family_from_any_base_map x y g₀ h₀ g).mp hg
    exact ⟨s, hs, hgs ▸ ha⟩
  · rintro ⟨s, hs, ha⟩
    exact ⟨g₀*s, (whole_implementing_family_from_any_base_map x y g₀ h₀ _).mpr
      ⟨s, hs, rfl⟩, ha⟩

theorem lift_condition_independent_of_chosen_base_map (x y : X) (a b : A)
    (g₀ g₁ : G) (h₀ : g₀ • x = y) (h₁ : g₁ • x = y) :
    (∃ s : G, s • x = x ∧ (g₀*s) • a = b) ↔
      (∃ s : G, s • x = x ∧ (g₁*s) • a = b) := by
  exact (actual_full_source_lift_iff_stabilizer_equation x y a b g₀ h₀).symm.trans
    (actual_full_source_lift_iff_stabilizer_equation x y a b g₁ h₁)

end AASCKleinGordon.StructuralSM.SourceQualified.LiftFamily
