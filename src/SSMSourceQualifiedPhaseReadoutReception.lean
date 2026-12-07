import SSMSourceQualifiedChargedRootReception

/-! Actual pair and triangle reader transport follows from the SAME up/down
coefficient arrow and derived intrinsic projectors. The phase readouts are not
supplied as compatibility assumptions. Outside frozen14-module evidence.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open Matrix
open AASCKleinGordon.StructuralSM GenerationPacket
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem actual_conjugation_list_product (U : unitary (Matrix I I ℂ))
    (xs : List (Matrix I I ℂ)) :
    (xs.map (Flavor.conjugate U)).prod = Flavor.conjugate U xs.prod := by
  induction xs with
  | nil => exact (Flavor.conjugate_one U).symm
  | cons x xs ih => simp only [List.map_cons, List.prod_cons, ih, Flavor.conjugate_mul]

theorem actual_conjugated_list_trace (U : unitary (Matrix I I ℂ))
    (xs : List (Matrix I I ℂ)) :
    ((xs.map (Flavor.conjugate U)).prod).trace = xs.prod.trace := by
  rw [actual_conjugation_list_product, Flavor.trace_conjugate]

theorem actual_pair_word_trace (U : unitary (Matrix I I ℂ)) (P B Q : Matrix I I ℂ) :
    (Flavor.conjugate U P * Flavor.conjugate U B * Flavor.conjugate U Q *
      Flavor.conjugate U B).trace = (P*B*Q*B).trace := by
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Matrix.mul_assoc]
    using actual_conjugated_list_trace U [P,B,Q,B]

theorem actual_triangle_word_trace (U : unitary (Matrix I I ℂ)) (P B Q R : Matrix I I ℂ) :
    (Flavor.conjugate U P * Flavor.conjugate U B * Flavor.conjugate U Q *
      Flavor.conjugate U B * Flavor.conjugate U R * Flavor.conjugate U B).trace =
      (P*B*Q*B*R*B).trace := by
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Matrix.mul_assoc]
    using actual_conjugated_list_trace U [P,B,Q,B,R,B]

theorem actual_down_arrow_transports_response
    (z w : EdgePhases I) (F G : OriginalFamilyBasis I) (UL UR : unitary (Matrix I I ℂ))
    (arrow : (UL : Matrix I I ℂ) *
      reexpressFamilyArrow F.familyBasis .downRight .quarkLeft (uniformChargedFactor z) *
      star (UR : Matrix I I ℂ) =
      reexpressFamilyArrow G.familyBasis .downRight .quarkLeft (uniformChargedFactor w)) :
    Flavor.conjugate UL (Flavor.conjugate F.quarkLeft (uniformChargedResponse z)) =
      Flavor.conjugate G.quarkLeft (uniformChargedResponse w) := by
  have grams := actual_yukawa_arrow_left_gram UL UR _ _ arrow
  change Flavor.conjugate UL
    (((F.quarkLeft : Matrix I I ℂ) * uniformChargedFactor z * star (F.downRight : Matrix I I ℂ)) *
      star ((F.quarkLeft : Matrix I I ℂ) * uniformChargedFactor z * star (F.downRight : Matrix I I ℂ))) =
    ((G.quarkLeft : Matrix I I ℂ) * uniformChargedFactor w * star (G.downRight : Matrix I I ℂ)) *
      star ((G.quarkLeft : Matrix I I ℂ) * uniformChargedFactor w * star (G.downRight : Matrix I I ℂ)) at grams
  rw [actual_presented_yukawa_left_gram, actual_presented_yukawa_left_gram,
    uniformChargedFactor_receipt, uniformChargedFactor_receipt] at grams
  exact grams

def quarkResponseWordLetter (z : EdgePhases I) : Option I → Matrix I I ℂ
  | none => uniformChargedResponse z
  | some i => lineProjector i

theorem actual_up_down_arrows_force_all_registered_word_readouts
    (z w : EdgePhases I) (F G : OriginalFamilyBasis I)
    (UL UU UD : unitary (Matrix I I ℂ))
    (up : (UL : Matrix I I ℂ) *
      reexpressFamilyArrow F.familyBasis .upRight .quarkLeft upYukawa * star (UU : Matrix I I ℂ) =
      reexpressFamilyArrow G.familyBasis .upRight .quarkLeft upYukawa)
    (down : (UL : Matrix I I ℂ) *
      reexpressFamilyArrow F.familyBasis .downRight .quarkLeft (uniformChargedFactor z) *
        star (UD : Matrix I I ℂ) =
      reexpressFamilyArrow G.familyBasis .downRight .quarkLeft (uniformChargedFactor w)) (word : List (Option I)) :
    ((word.map (quarkResponseWordLetter z)).prod).trace =
      ((word.map (quarkResponseWordLetter w)).prod).trace := by
  have b := actual_down_arrow_transports_response z w F G UL UD down
  have each : (fun letter => Flavor.conjugate UL
      (Flavor.conjugate F.quarkLeft (quarkResponseWordLetter z letter))) =
      (fun letter => Flavor.conjugate G.quarkLeft (quarkResponseWordLetter w letter)) := by
    funext letter
    cases letter with
    | none => exact b
    | some i =>
      exact actual_up_arrow_transports_original_quark_root F G UL UU up (quarkRootEquiv i)
  have mapped : (((word.map (quarkResponseWordLetter z)).map
      (Flavor.conjugate F.quarkLeft)).map (Flavor.conjugate UL)) =
      ((word.map (quarkResponseWordLetter w)).map (Flavor.conjugate G.quarkLeft)) := by
    simpa only [List.map_map, Function.comp_def] using congrArg (fun f => word.map f) each
  calc
    _ = (((word.map (quarkResponseWordLetter z)).map
      (Flavor.conjugate F.quarkLeft)).prod).trace :=
        (actual_conjugated_list_trace F.quarkLeft _).symm
    _ = ((((word.map (quarkResponseWordLetter z)).map
      (Flavor.conjugate F.quarkLeft)).map (Flavor.conjugate UL)).prod).trace :=
        (actual_conjugated_list_trace UL _).symm
    _ = _ := by rw [mapped];exact actual_conjugated_list_trace G.quarkLeft _

theorem actual_up_down_arrows_force_pair_readout
    (z w : EdgePhases I) (F G : OriginalFamilyBasis I)
    (UL UU UD : unitary (Matrix I I ℂ))
    (up : (UL : Matrix I I ℂ) *
      reexpressFamilyArrow F.familyBasis .upRight .quarkLeft upYukawa * star (UU : Matrix I I ℂ) =
      reexpressFamilyArrow G.familyBasis .upRight .quarkLeft upYukawa)
    (down : (UL : Matrix I I ℂ) *
      reexpressFamilyArrow F.familyBasis .downRight .quarkLeft (uniformChargedFactor z) *
        star (UD : Matrix I I ℂ) =
      reexpressFamilyArrow G.familyBasis .downRight .quarkLeft (uniformChargedFactor w)) (i j : I) :
    (lineProjector i * uniformChargedResponse z * lineProjector j * uniformChargedResponse z).trace =
      (lineProjector i * uniformChargedResponse w * lineProjector j * uniformChargedResponse w).trace := by
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    quarkResponseWordLetter,Matrix.mul_assoc] using
      actual_up_down_arrows_force_all_registered_word_readouts z w F G UL UU UD up down
        [some i,none,some j,none]

theorem actual_up_down_arrows_force_triangle_readout
    (z w : EdgePhases I) (F G : OriginalFamilyBasis I)
    (UL UU UD : unitary (Matrix I I ℂ))
    (up : (UL : Matrix I I ℂ) *
      reexpressFamilyArrow F.familyBasis .upRight .quarkLeft upYukawa * star (UU : Matrix I I ℂ) =
      reexpressFamilyArrow G.familyBasis .upRight .quarkLeft upYukawa)
    (down : (UL : Matrix I I ℂ) *
      reexpressFamilyArrow F.familyBasis .downRight .quarkLeft (uniformChargedFactor z) *
        star (UD : Matrix I I ℂ) =
      reexpressFamilyArrow G.familyBasis .downRight .quarkLeft (uniformChargedFactor w)) (i j k : I) :
    (lineProjector i * uniformChargedResponse z * lineProjector j * uniformChargedResponse z *
      lineProjector k * uniformChargedResponse z).trace =
      (lineProjector i * uniformChargedResponse w * lineProjector j * uniformChargedResponse w *
        lineProjector k * uniformChargedResponse w).trace := by
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    quarkResponseWordLetter,Matrix.mul_assoc] using
      actual_up_down_arrows_force_all_registered_word_readouts z w F G UL UU UD up down
        [some i,none,some j,none,some k,none]

end AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
