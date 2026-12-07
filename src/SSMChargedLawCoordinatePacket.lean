import SSMPreformedLawPacket
import SSMChargedSMOperations

/-! CSP-S 11.6 on the FREELY VARIABLE actual charged polynomial-law image.
The three operator kinds are up/down/charged-lepton, not a generation count.
No irredundancy is transferred to an independently restricted standing image. -/

noncomputable section
namespace AASCKleinGordon.StructuralSM.PreformedLaw

open Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

inductive ChargedOperator where
  | up | down | chargedLepton
  deriving DecidableEq, Fintype

abbrev ChargedCoordinate (I : Type*) := ChargedOperator × I × I
abbrev RealChargedCoordinate (I : Type*) := ChargedCoordinate I × Bool

def chargedCoordinate (Y : ChargedSM.YukawaParameters I) : ChargedCoordinate I → ℂ
  | (.up, i, j) => Y.up i j
  | (.down, i, j) => Y.down i j
  | (.chargedLepton, i, j) => Y.chargedLepton i j

def parametersFromCoordinates (f : ChargedCoordinate I → ℂ) : ChargedSM.YukawaParameters I :=
  ⟨fun i j => f (.up, i, j), fun i j => f (.down, i, j),
    fun i j => f (.chargedLepton, i, j)⟩

omit [Fintype I] [DecidableEq I] in
@[simp] theorem chargedCoordinate_from (f : ChargedCoordinate I → ℂ)
    (c : ChargedCoordinate I) : chargedCoordinate (parametersFromCoordinates f) c = f c := by
  rcases c with ⟨kind, i, j⟩
  cases kind <;> rfl

omit [Fintype I] [DecidableEq I] in
@[simp] theorem parametersFrom_chargedCoordinate (Y : ChargedSM.YukawaParameters I) :
    parametersFromCoordinates (chargedCoordinate Y) = Y := by cases Y; rfl

omit [DecidableEq I] in
theorem charged_coordinates_reconstruct_actual_operation (Y Z : ChargedSM.YukawaParameters I) :
    (∀ c, chargedCoordinate Y c = chargedCoordinate Z c) ↔
      ChargedSM.chargedOperation I Y = ChargedSM.chargedOperation I Z := by
  constructor
  · intro h
    have he : Y = Z := by
      rw [← parametersFrom_chargedCoordinate Y, ← parametersFrom_chargedCoordinate Z]
      exact congrArg parametersFromCoordinates (funext h)
    exact congrArg (ChargedSM.chargedOperation I) he
  · intro h c
    exact congrArg (fun Y => chargedCoordinate Y c)
      (ChargedSM.actual_charged_tensor_reconstruction I h)

def zeroChargedParameters : ChargedSM.YukawaParameters I := parametersFromCoordinates (fun _ => 0)

def singleChargedParameter (c : ChargedCoordinate I) (value : ℂ) : ChargedSM.YukawaParameters I :=
  parametersFromCoordinates (Pi.single c value)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem chargedCoordinate_zero (c : ChargedCoordinate I) :
    chargedCoordinate (zeroChargedParameters (I := I)) c = 0 := by
  simp [zeroChargedParameters]

omit [Fintype I] in
theorem chargedCoordinate_single (c d : ChargedCoordinate I) (value : ℂ) :
    chargedCoordinate (singleChargedParameter c value) d = if d = c then value else 0 := by
  simp [singleChargedParameter, Pi.single_apply, eq_comm]

omit [DecidableEq I] in
theorem different_coordinate_separates_actual_operation (Y Z : ChargedSM.YukawaParameters I)
    (c : ChargedCoordinate I) (h : chargedCoordinate Y c ≠ chargedCoordinate Z c) :
    ChargedSM.chargedOperation I Y ≠ ChargedSM.chargedOperation I Z := by
  intro he
  exact h ((charged_coordinates_reconstruct_actual_operation Y Z).mpr he c)

/-- Both witnesses are actual points of this freely variable polynomial-law chart.
No coefficient, sibling field or response target changes after deletion. -/
theorem every_complex_coordinate_has_deletion_pair (c : ChargedCoordinate I) :
    ∃ Y Z : ChargedSM.YukawaParameters I,
      (∀ d, d ≠ c → chargedCoordinate Y d = chargedCoordinate Z d) ∧
      ChargedSM.chargedOperation I Y ≠ ChargedSM.chargedOperation I Z := by
  refine ⟨zeroChargedParameters, singleChargedParameter c 1, ?_, ?_⟩
  · intro d hdc
    simp [chargedCoordinate_single, hdc]
  · apply different_coordinate_separates_actual_operation _ _ c
    simp [chargedCoordinate_single]

omit [DecidableEq I] in
theorem charged_full_packet_determines :
    Determines (ChargedSM.chargedOperation I)
      (fun c Y => chargedCoordinate Y c) Finset.univ := by
  intro Y Z h
  exact (charged_coordinates_reconstruct_actual_operation Y Z).mp (fun c => h c (Finset.mem_univ c))

theorem charged_coordinate_delete_fails (c : ChargedCoordinate I) :
    ¬ Determines (ChargedSM.chargedOperation I) (fun c Y => chargedCoordinate Y c)
      (Finset.univ.erase c) := by
  obtain ⟨Y, Z, hs, hd⟩ := every_complex_coordinate_has_deletion_pair c
  intro h
  apply hd (h Y Z ?_)
  intro d hd
  exact hs d (Finset.mem_erase.mp hd).1

theorem charged_coordinate_no_repair (c : ChargedCoordinate I) :
    ¬ ∃ F : Set.range (retainedData (fun c Y => chargedCoordinate Y c)
        (Finset.univ.erase c)) → ChargedSM.LawAlgebra I,
      ∀ Y, F ⟨retainedData (fun c Y => chargedCoordinate Y c) (Finset.univ.erase c) Y,
        Set.mem_range_self Y⟩ = ChargedSM.chargedOperation I Y := by
  rw [image_factorization_iff, ← determines_iff_kernel]
  exact charged_coordinate_delete_fails c

def realChargedCoordinate (Y : ChargedSM.YukawaParameters I) : RealChargedCoordinate I → ℝ
  | (c, false) => (chargedCoordinate Y c).re
  | (c, true) => (chargedCoordinate Y c).im

def parametersFromRealCoordinates (f : RealChargedCoordinate I → ℝ) : ChargedSM.YukawaParameters I :=
  parametersFromCoordinates (fun c => ⟨f (c, false), f (c, true)⟩)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem realChargedCoordinate_from (f : RealChargedCoordinate I → ℝ)
    (c : RealChargedCoordinate I) : realChargedCoordinate (parametersFromRealCoordinates f) c = f c := by
  rcases c with ⟨c, part⟩
  cases part <;> simp [realChargedCoordinate, parametersFromRealCoordinates]

omit [DecidableEq I] in
theorem real_charged_coordinates_reconstruct_actual_operation (Y Z : ChargedSM.YukawaParameters I) :
    (∀ c, realChargedCoordinate Y c = realChargedCoordinate Z c) ↔
      ChargedSM.chargedOperation I Y = ChargedSM.chargedOperation I Z := by
  constructor
  · intro h
    apply (charged_coordinates_reconstruct_actual_operation Y Z).mp
    intro c
    exact Complex.ext (h (c, false)) (h (c, true))
  · intro h c
    exact congrArg (fun Y => realChargedCoordinate Y c)
      (ChargedSM.actual_charged_tensor_reconstruction I h)

theorem every_real_coordinate_has_deletion_pair (c : RealChargedCoordinate I) :
    ∃ Y Z : ChargedSM.YukawaParameters I,
      (∀ d, d ≠ c → realChargedCoordinate Y d = realChargedCoordinate Z d) ∧
      ChargedSM.chargedOperation I Y ≠ ChargedSM.chargedOperation I Z := by
  refine ⟨parametersFromRealCoordinates (fun _ => 0),
    parametersFromRealCoordinates (Pi.single c 1), ?_, ?_⟩
  · intro d hdc
    simp [hdc]
  · intro h
    have hh := (real_charged_coordinates_reconstruct_actual_operation _ _).mpr h c
    simp at hh

theorem real_charged_coordinate_delete_fails (c : RealChargedCoordinate I) :
    ¬ Determines (ChargedSM.chargedOperation I) (fun c Y => realChargedCoordinate Y c)
      (Finset.univ.erase c) := by
  obtain ⟨Y, Z, hs, hd⟩ := every_real_coordinate_has_deletion_pair c
  intro h
  apply hd (h Y Z ?_)
  intro d hd
  exact hs d (Finset.mem_erase.mp hd).1

theorem charged_operator_card : Fintype.card ChargedOperator = 3 := rfl

omit [DecidableEq I] in
theorem complex_charged_coordinate_card :
    Fintype.card (ChargedCoordinate I) = 3 * Fintype.card I ^ 2 := by
  simp [ChargedCoordinate, charged_operator_card, Fintype.card_prod, pow_two]

omit [DecidableEq I] in
theorem real_charged_coordinate_card :
    Fintype.card (RealChargedCoordinate I) = 6 * Fintype.card I ^ 2 := by
  rw [Fintype.card_prod, complex_charged_coordinate_card, Fintype.card_bool]
  ring

end AASCKleinGordon.StructuralSM.PreformedLaw
