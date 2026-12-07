import SSMSpecialUnitaryRestriction
import SSMChargeAnomaly

/-! Actual inequivalence of the five received chiral gauge factors.
One proved unit-circle element separates their actual hypercharge characters.
Consequently no nonzero complex-linear intertwiner mixes different species.
The chiral inventory is the declared received branch, not derived here from
charge arithmetic; original standing and the full five-family commutant are
separate obligations. Right-handed singlets are represented by their actual
left-handed conjugate carriers in these formulas. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open LocalLaw ActualGauge InvariantTrilinears

def ChiralGaugeCarrier : ChiralSpecies → Type
  | .quarkDoublet => ActualGauge.Quark
  | .upConjugate | .downConjugate => ColorDual
  | .leptonDoublet => InvariantTrilinears.Doublet
  | .chargedConjugate => ℂ

instance (f : ChiralSpecies) : AddCommGroup (ChiralGaugeCarrier f) := by
  cases f <;> dsimp [ChiralGaugeCarrier] <;> infer_instance

instance (f : ChiralSpecies) : Module ℂ (ChiralGaugeCarrier f) := by
  cases f <;> dsimp [ChiralGaugeCarrier] <;> infer_instance

def chiralGaugeRepresentation (f : ChiralSpecies) :
    SMGroup →* (ChiralGaugeCarrier f ≃ₗ[ℂ] ChiralGaugeCarrier f) := by
  cases f
  · exact smQuark
  · exact smUp
  · exact smDown
  · exact smLepton
  · exact smCharged

def speciesSeparatingPhase : unitary ℂ := ⟨⟨(3/5:ℝ),(4/5:ℝ)⟩, by
  apply Unitary.mem_iff.mpr
  constructor <;> apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]⟩

def speciesSeparatingCharacter (f : ChiralSpecies) : ℂ :=
  (speciesSeparatingPhase : ℂ) ^ hypercharge f

theorem actual_species_hypercharge_characters_distinct :
    Function.Injective speciesSeparatingCharacter := by
  have hp2 : (speciesSeparatingPhase : ℂ)^2 = ⟨(-7/25:ℝ),(24/25:ℝ)⟩ := by
    apply Complex.ext <;> norm_num [speciesSeparatingPhase,pow_two,Complex.mul_re,Complex.mul_im]
  have hp3 : (speciesSeparatingPhase : ℂ)^3 = ⟨(-117/125:ℝ),(44/125:ℝ)⟩ := by
    rw [pow_succ,hp2]
    apply Complex.ext <;> norm_num [speciesSeparatingPhase,Complex.mul_re,Complex.mul_im]
  have hp4 : (speciesSeparatingPhase : ℂ)^4 = ⟨(-527/625:ℝ),(-336/625:ℝ)⟩ := by
    rw [pow_succ,hp3]
    apply Complex.ext <;> norm_num [speciesSeparatingPhase,Complex.mul_re,Complex.mul_im]
  have hp6 : (speciesSeparatingPhase : ℂ)^6 = ⟨(11753/15625:ℝ),(-10296/15625:ℝ)⟩ := by
    rw [show (6:ℕ)=3*2 by decide,pow_mul,hp3]
    apply Complex.ext <;> norm_num [pow_two,Complex.mul_re,Complex.mul_im]
  let values : ChiralSpecies → ℂ
    | .quarkDoublet => ⟨(3/5:ℝ),(4/5:ℝ)⟩
    | .upConjugate => ⟨(-527/625:ℝ),(336/625:ℝ)⟩
    | .downConjugate => ⟨(-7/25:ℝ),(24/25:ℝ)⟩
    | .leptonDoublet => ⟨(-117/125:ℝ),(-44/125:ℝ)⟩
    | .chargedConjugate => ⟨(11753/15625:ℝ),(-10296/15625:ℝ)⟩
  have computed (f : ChiralSpecies) : speciesSeparatingCharacter f = values f := by
    cases f
    · norm_num [speciesSeparatingCharacter,hypercharge,speciesSeparatingPhase,values]
    · change ((speciesSeparatingPhase : ℂ)^4)⁻¹ = _
      rw [hp4]
      apply Complex.ext <;> norm_num [values,Complex.inv_re,Complex.inv_im,Complex.normSq]
    · exact hp2
    · change ((speciesSeparatingPhase : ℂ)^3)⁻¹ = _
      rw [hp3]
      apply Complex.ext <;> norm_num [values,Complex.inv_re,Complex.inv_im,Complex.normSq]
    · exact hp6
  intro f g same
  have realPart := congrArg Complex.re same
  rw [computed f,computed g] at realPart
  cases f <;> cases g <;> (first | rfl | norm_num [values] at realPart)

theorem actual_pure_hypercharge_on_each_chiral (f : ChiralSpecies)
    (z : unitary ℂ) (x : ChiralGaugeCarrier f) :
    chiralGaugeRepresentation f (1,1,z) x = (z : ℂ) ^ hypercharge f • x := by
  have identity : TensorProduct.congr (1 : Color ≃ₗ[ℂ] Color)
      (1 : InvariantTrilinears.Doublet ≃ₗ[ℂ] InvariantTrilinears.Doublet) = 1 :=
    TensorProduct.congr_refl_refl
  cases f <;>
    simp [chiralGaugeRepresentation,ChiralGaugeCarrier,hypercharge,smQuark,smUp,smDown,smLepton,smCharged,
      MonoidHom.comp_apply,MonoidHom.coe_mk,ambientInclusion,
      quarkRepresentation,upRepresentation,downRepresentation,
      leptonRepresentation,chargedRepresentation,weighted_apply,hyperchargeCharacter,
      unweightedQuark,weakRepresentation,colorRepresentation,trivialRepresentation,
      contragredient]
  all_goals first | rfl | (rw [identity]; rfl)

theorem actual_inequivalent_species_intertwiner_zero (f g : ChiralSpecies)
    (different : f ≠ g) (T : ChiralGaugeCarrier f →ₗ[ℂ] ChiralGaugeCarrier g)
    (intertwines : ∀ (z : unitary ℂ) (x : ChiralGaugeCarrier f),
      T (chiralGaugeRepresentation f (1,1,z) x) = chiralGaugeRepresentation g (1,1,z) (T x)) :
    T = 0 := by
  have distinct : speciesSeparatingCharacter f ≠ speciesSeparatingCharacter g :=
    fun same => different (actual_species_hypercharge_characters_distinct same)
  ext x
  have equal : speciesSeparatingCharacter f • T x = speciesSeparatingCharacter g • T x := by
    simpa only [actual_pure_hypercharge_on_each_chiral,map_smul,speciesSeparatingCharacter]
      using intertwines speciesSeparatingPhase x
  have vanish : (speciesSeparatingCharacter f - speciesSeparatingCharacter g) • T x = 0 := by
    rw [sub_smul,equal,sub_self]
  exact (smul_eq_zero.mp vanish).resolve_left (sub_ne_zero.mpr distinct)

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
