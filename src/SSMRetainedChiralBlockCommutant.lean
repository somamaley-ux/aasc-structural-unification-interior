import SSMRetainedChiralSpeciesSeparation
import Mathlib.LinearAlgebra.Pi

/-! Species blocks of an arbitrary full gauge intertwiner are derived using
the actual five representations, not assumed as a classification premise.
The multiplicity index remains arbitrary and is not a generation-count seed.
This lemma does not yet identify the gauge-factor commutants in each block
or receive original physical source admission. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open LocalLaw ActualGauge

abbrev ChiralFamilyCarrier (I : Type) := (f : ChiralSpecies) → I → ChiralGaugeCarrier f

def chiralFamilyAction (I : Type) (g : SMGroup) :
    ChiralFamilyCarrier I →ₗ[ℂ] ChiralFamilyCarrier I where
  toFun x f i := chiralGaugeRepresentation f g (x f i)
  map_add' x y := by ext f i; exact map_add _ _ _
  map_smul' c x := by ext f i; exact map_smul _ _ _

def chiralFamilyInsert {I : Type} [DecidableEq I] (f : ChiralSpecies) (i : I) :
    ChiralGaugeCarrier f →ₗ[ℂ] ChiralFamilyCarrier I :=
  (LinearMap.single ℂ (fun g : ChiralSpecies => I → ChiralGaugeCarrier g) f).comp
    (LinearMap.single ℂ (fun _ : I => ChiralGaugeCarrier f) i)

def chiralFamilyExtract {I : Type} (f : ChiralSpecies) (i : I) :
    ChiralFamilyCarrier I →ₗ[ℂ] ChiralGaugeCarrier f where
  toFun x := x f i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def chiralFamilyBlock {I : Type} [DecidableEq I]
    (M : ChiralFamilyCarrier I →ₗ[ℂ] ChiralFamilyCarrier I)
    (f g : ChiralSpecies) (i j : I) : ChiralGaugeCarrier f →ₗ[ℂ] ChiralGaugeCarrier g :=
  (chiralFamilyExtract g j).comp (M.comp (chiralFamilyInsert f i))

theorem actual_species_insertion_gauge_square {I : Type} [DecidableEq I]
    (f : ChiralSpecies) (i : I) (g : SMGroup) (x : ChiralGaugeCarrier f) :
    chiralFamilyAction I g (chiralFamilyInsert f i x) =
      chiralFamilyInsert f i (chiralGaugeRepresentation f g x) := by
  ext h j
  by_cases same_species : h = f
  · subst h
    by_cases same_family : j = i
    · subst j
      simp [chiralFamilyAction,chiralFamilyInsert,LinearMap.coe_single]
    · simp [chiralFamilyAction,chiralFamilyInsert,LinearMap.coe_single,same_family]
  · simp [chiralFamilyAction,chiralFamilyInsert,LinearMap.coe_single,same_species]

theorem actual_species_extraction_gauge_square {I : Type}
    (f : ChiralSpecies) (i : I) (g : SMGroup) (x : ChiralFamilyCarrier I) :
    chiralFamilyExtract f i (chiralFamilyAction I g x) =
      chiralGaugeRepresentation f g (chiralFamilyExtract f i x) := rfl

theorem actual_full_gauge_intertwiner_has_no_cross_species {I : Type} [DecidableEq I]
    (M : ChiralFamilyCarrier I →ₗ[ℂ] ChiralFamilyCarrier I)
    (commutes : ∀ g : SMGroup,
      M.comp (chiralFamilyAction I g) = (chiralFamilyAction I g).comp M)
    (f g : ChiralSpecies) (different : f ≠ g) (i j : I) :
    chiralFamilyBlock M f g i j = 0 := by
  apply actual_inequivalent_species_intertwiner_zero f g different
  intro z x
  have equation := congrArg (fun L : ChiralFamilyCarrier I →ₗ[ℂ] ChiralFamilyCarrier I =>
    chiralFamilyExtract g j (L (chiralFamilyInsert f i x))) (commutes (1,1,z))
  simpa only [LinearMap.comp_apply,actual_species_insertion_gauge_square,
    actual_species_extraction_gauge_square,chiralFamilyBlock] using equation

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
