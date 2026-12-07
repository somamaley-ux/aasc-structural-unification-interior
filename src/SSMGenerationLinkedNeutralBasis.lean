import SSMGenerationFixedPacketUses
import SSMGenerationWeakCPYukawa

/-! Actual linked dual basis and neutral receiving squares. A Weinberg/mass map
has type L→L*, so its propagation response is the RIGHT Gram on L. The left
Gram on L* is not substituted for that operator after a basis change. This
constructs finite matrix tensor congruence; the same-L,H field-polynomial
receiver remains a separate duty. -/

noncomputable section
namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix
open scoped Matrix.Norms.Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
@[simp] theorem entryConj_one :
    TraceSeparation.entryConj (1 : Matrix I I ℂ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [TraceSeparation.entryConj, Matrix.one_apply, h]

def dualBasisUnitary (U : unitary (Matrix I I ℂ)) : unitary (Matrix I I ℂ) :=
  ⟨TraceSeparation.entryConj U, by
    constructor
    · have h := congrArg TraceSeparation.entryConj (Unitary.coe_star_mul_self U)
      simpa only [TraceSeparation.entryConj_mul, entryConj_star, entryConj_one] using h
    · have h := congrArg TraceSeparation.entryConj (Unitary.coe_mul_star_self U)
      simpa only [TraceSeparation.entryConj_mul, entryConj_star, entryConj_one] using h⟩

theorem dualBasisUnitary_coe (U : unitary (Matrix I I ℂ)) :
    (dualBasisUnitary U : Matrix I I ℂ) = (star (U : Matrix I I ℂ))ᵀ := by
  ext i j
  simp [dualBasisUnitary, TraceSeparation.entryConj]

structure OriginalFamilyBasis (I : Type*) [Fintype I] [DecidableEq I] where
  quarkLeft : unitary (Matrix I I ℂ)
  upRight : unitary (Matrix I I ℂ)
  downRight : unitary (Matrix I I ℂ)
  leptonLeft : unitary (Matrix I I ℂ)
  chargedRight : unitary (Matrix I I ℂ)

def OriginalFamilyBasis.familyBasis (F : OriginalFamilyBasis I) : FamilyBasis I
  | .quarkLeft => F.quarkLeft
  | .upRight => F.upRight
  | .downRight => F.downRight
  | .leptonLeft => F.leptonLeft
  | .chargedRight => F.chargedRight
  | .leptonDual => dualBasisUnitary F.leptonLeft

def transformedNeutralMass (F : OriginalFamilyBasis I) (μ : ℝ) : Matrix I I ℂ :=
  reexpressFamilyArrow F.familyBasis .leptonLeft .leptonDual (neutralMajoranaMass μ)

def transformedWeinbergTensor (F : OriginalFamilyBasis I) (μ v : ℝ) : Matrix I I ℂ :=
  reexpressFamilyArrow F.familyBasis .leptonLeft .leptonDual (neutralWeinbergTensor μ v)

theorem transformedWeinbergTensor_congruence (F : OriginalFamilyBasis I) (μ v : ℝ) :
    transformedWeinbergTensor F μ v =
      (star (F.leptonLeft : Matrix I I ℂ))ᵀ * neutralWeinbergTensor μ v *
        star (F.leptonLeft : Matrix I I ℂ) := by
  simp [transformedWeinbergTensor, reexpressFamilyArrow, OriginalFamilyBasis.familyBasis,
    dualBasisUnitary_coe]

theorem transformedWeinbergTensor_symmetric (F : OriginalFamilyBasis I) (μ v : ℝ) :
    (transformedWeinbergTensor F μ v).IsSymm := by
  rw [transformedWeinbergTensor_congruence]
  change ((star (F.leptonLeft : Matrix I I ℂ))ᵀ * neutralWeinbergTensor μ v *
    star (F.leptonLeft : Matrix I I ℂ))ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    neutralWeinbergTensor_symmetric]
  simp only [mul_assoc]

theorem transformedWeinbergTensor_mass_receipt (F : OriginalFamilyBasis I)
    (μ v : ℝ) (hv : v ≠ 0) :
    (((v : ℂ) ^ 2) / 2) • transformedWeinbergTensor F μ v = transformedNeutralMass F μ := by
  unfold transformedWeinbergTensor transformedNeutralMass reexpressFamilyArrow
  calc
    _ = (F.familyBasis .leptonDual : Matrix I I ℂ) *
        ((((v : ℂ) ^ 2) / 2) • neutralWeinbergTensor μ v) *
          star (F.familyBasis .leptonLeft : Matrix I I ℂ) := by simp
    _ = _ := by rw [neutralWeinbergTensor_mass_receipt μ v hv]

theorem neutralMajoranaMass_star (μ : ℝ) :
    star (neutralMajoranaMass (I := I) μ) = neutralMajoranaMass μ := by
  simp [neutralMajoranaMass, StarModule.star_smul, neutralMajoranaFactor_star]

theorem neutralMajoranaMass_right_response (μ : ℝ) :
    star (neutralMajoranaMass (I := I) μ) * neutralMajoranaMass μ =
      (μ ^ 2 : ℝ) • neutralResponse := by
  simpa only [neutralMajoranaMass_star] using neutralMajoranaMass_response (I := I) μ

theorem transformedNeutralMass_right_response (F : OriginalFamilyBasis I) (μ : ℝ) :
    star (transformedNeutralMass F μ) * transformedNeutralMass F μ =
      (F.leptonLeft : Matrix I I ℂ) * ((μ ^ 2 : ℝ) • neutralResponse) *
        star (F.leptonLeft : Matrix I I ℂ) := by
  unfold transformedNeutralMass
  rw [reexpressFamilyArrow_source_gram, neutralMajoranaMass_right_response]
  rfl

/-- A mass map L→L* determines the propagation generator through its source
Gram on L, with the original energy and flight probe operands. -/
def neutralMassSourceFlow (M : Matrix I I ℂ) (L E : ℝ) : Matrix I I ℂ :=
  NormedSpace.exp ((L / (2 * E)) • ((-Complex.I) • (star M * M)))

theorem neutralMassSourceFlow_original (μ L E : ℝ) :
    neutralMassSourceFlow (neutralMajoranaMass (I := I) μ) L E =
      neutralFlow (boundaryTime μ L E) := by
  unfold neutralMassSourceFlow neutralFlow neutralGenerator
  rw [neutralMajoranaMass_right_response]
  congr 1
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul, boundaryTime]
  ring

theorem neutralMassSourceFlow_linked_basis (F : OriginalFamilyBasis I)
    (μ L E : ℝ) :
    neutralMassSourceFlow (transformedNeutralMass F μ) L E =
      (F.leptonLeft : Matrix I I ℂ) * neutralFlow (boundaryTime μ L E) *
        star (F.leptonLeft : Matrix I I ℂ) := by
  unfold neutralMassSourceFlow
  rw [transformedNeutralMass_right_response]
  have harg : (L / (2 * E)) •
      ((-Complex.I) • ((F.leptonLeft : Matrix I I ℂ) * ((μ ^ 2 : ℝ) • neutralResponse) *
        star (F.leptonLeft : Matrix I I ℂ))) =
      (F.leptonLeft : Matrix I I ℂ) *
        ((L / (2 * E)) • ((-Complex.I) • ((μ ^ 2 : ℝ) • neutralResponse))) *
          star (F.leptonLeft : Matrix I I ℂ) := by
    simp
  rw [harg]
  have hexp := NormedSpace.exp_units_conj (Unitary.toUnits F.leptonLeft)
    ((L / (2 * E)) • ((-Complex.I) • ((μ ^ 2 : ℝ) • neutralResponse)))
  change NormedSpace.exp ((F.leptonLeft : Matrix I I ℂ) * _ * star (F.leptonLeft : Matrix I I ℂ)) = _ at hexp
  rw [hexp]
  have hbase := neutralMassSourceFlow_original (I := I) μ L E
  unfold neutralMassSourceFlow at hbase
  rw [neutralMajoranaMass_right_response] at hbase
  rw [hbase]
  rfl

theorem original_generator_weinberg_receiving_square (z : EdgePhases I)
    (p : OriginalFamilyParameters) (F : OriginalFamilyBasis I) :
    evalOriginalFamilyUseInBasis z p F.familyBasis (.generator .weinberg) =
      .ok (.arrow .leptonLeft .leptonDual
        (transformedWeinbergTensor F p.massScale p.vacuum)) := by
  simp [evalOriginalFamilyUseInBasis, originalUseFamily, originalGeneratorFamily,
    evalFamilyUseInBasis, evalFamilyGenerator, p.massScale_pos, p.vacuum_pos,
    reexpressFamilyResult, reexpressFamilyValue, transformedWeinbergTensor]

theorem original_generator_propagation_receiving_square (z : EdgePhases I)
    (p : OriginalFamilyParameters) (F : OriginalFamilyBasis I) (L E : ℝ) (hE : 0 < E) :
    evalOriginalFamilyUseInBasis z p F.familyBasis (.generator (.propagation L E)) =
      .ok (.arrow .leptonLeft .leptonLeft
        (neutralMassSourceFlow (transformedNeutralMass F p.massScale) L E)) := by
  rw [neutralMassSourceFlow_linked_basis]
  simp [evalOriginalFamilyUseInBasis, originalUseFamily, originalGeneratorFamily,
    evalFamilyUseInBasis, evalFamilyGenerator, p.massScale_pos, hE,
    reexpressFamilyResult, reexpressFamilyValue, reexpressFamilyArrow,
    OriginalFamilyBasis.familyBasis]

def reexpressOriginalFamilyEvent (F : OriginalFamilyBasis I)
    (event : OriginalFamilyEvent I) : OriginalFamilyEvent I :=
  ⟨event.expression, reexpressFamilyResult F.familyBasis event.outcome⟩

def originalFamilyEntriesInBasis (z : EdgePhases I) (p : OriginalFamilyParameters)
    (F : OriginalFamilyBasis I) : OriginalFamilyHistory z p → List (OriginalFamilyEvent I)
  | .empty => []
  | .append previous e => originalFamilyEntriesInBasis z p F previous ++
      [⟨e, evalOriginalFamilyUseInBasis z p F.familyBasis e⟩]

theorem original_fixed_history_linked_coordinate_square (z : EdgePhases I)
    (p : OriginalFamilyParameters) (F : OriginalFamilyBasis I)
    (history : OriginalFamilyHistory z p) :
    originalFamilyEntriesInBasis z p F history =
      (originalFamilyEntries z p history).map (reexpressOriginalFamilyEvent F) := by
  induction history with
  | empty => rfl
  | append previous e ih =>
    simp [originalFamilyEntriesInBasis, originalFamilyEntries, ih,
      reexpressOriginalFamilyEvent, evaluateOriginalFamilyEvent,
      original_family_coordinate_covariance]

theorem original_fixed_history_failure_retained (z : EdgePhases I)
    (p : OriginalFamilyParameters) (history : OriginalFamilyHistory z p)
    (old : OriginalFamilyEvent I) (hold : old ∈ originalFamilyEntries z p history)
    (failure : FamilyFailure) (hf : old.outcome = .error failure) (next : OriginalFamilyUse I) :
    old ∈ originalFamilyEntries z p (.append history next) ∧ old.outcome = .error failure :=
  ⟨List.mem_append_left _ hold, hf⟩

end AASCKleinGordon.StructuralSM.GenerationPacket
