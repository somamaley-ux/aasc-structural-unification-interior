import SSMSourceQualifiedAnchoredRootReflection
import SSMGenerationLinkedNeutralBasis

/-! Actual original up/lepton coefficient arrows force the intrinsic-root
reader squares on the constructed simple anchors. A root-receipt equation is
not supplied. This helper is separate from the frozen14-module audit block.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open Matrix
open AASCKleinGordon.StructuralSM GenerationPacket
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem actual_yukawa_arrow_left_gram
    (L R : unitary (Matrix I I ℂ)) (Y Z : Matrix I I ℂ)
    (arrow : (L : Matrix I I ℂ) * Y * star (R : Matrix I I ℂ) = Z) :
    Flavor.conjugate L (Y * star Y) = Z * star Z := by
  rw [← arrow, Matrix.star_mul, Matrix.star_mul, star_star]
  unfold Flavor.conjugate
  symm
  calc
    _ = (L : Matrix I I ℂ) *
        (Y * (star (R : Matrix I I ℂ) * (R : Matrix I I ℂ)) * star Y) *
        star (L : Matrix I I ℂ) := by noncomm_ring
    _ = _ := by rw [R.property.1, mul_one]

theorem actual_presented_yukawa_left_gram
    (L R : unitary (Matrix I I ℂ)) (Y : Matrix I I ℂ) :
    ((L : Matrix I I ℂ) * Y * star (R : Matrix I I ℂ)) *
      star ((L : Matrix I I ℂ) * Y * star (R : Matrix I I ℂ)) =
      Flavor.conjugate L (Y * star Y) :=
  (actual_yukawa_arrow_left_gram L R Y _ rfl).symm

theorem actual_yukawa_arrow_transports_labelled_root
    (d : I → ℂ) (simple : Function.Injective d) (Y : Matrix I I ℂ)
    (anchor : Y * star Y = diagonal d)
    (FL FR TL TR UL UR : unitary (Matrix I I ℂ))
    (arrow : (UL : Matrix I I ℂ) *
      ((FL : Matrix I I ℂ) * Y * star (FR : Matrix I I ℂ)) *
      star (UR : Matrix I I ℂ) =
      (TL : Matrix I I ℂ) * Y * star (TR : Matrix I I ℂ)) (i : I) :
    Flavor.conjugate UL (Flavor.conjugate FL (lineProjector i)) =
      Flavor.conjugate TL (lineProjector i) := by
  have grams := actual_yukawa_arrow_left_gram UL UR _ _ arrow
  rw [actual_presented_yukawa_left_gram, actual_presented_yukawa_left_gram, anchor] at grams
  exact actual_anchor_arrow_transports_labelled_root d simple FL TL UL grams i

theorem actual_up_arrow_transports_original_quark_root
    (F G : OriginalFamilyBasis I) (UL UR : unitary (Matrix I I ℂ))
    (arrow : (UL : Matrix I I ℂ) *
      reexpressFamilyArrow F.familyBasis .upRight .quarkLeft upYukawa *
      star (UR : Matrix I I ℂ) =
      reexpressFamilyArrow G.familyBasis .upRight .quarkLeft upYukawa)
    (root : QuarkRoot I) :
    Flavor.conjugate UL (reexpressFamilyArrow F.familyBasis .quarkLeft .quarkLeft root.projector) =
      reexpressFamilyArrow G.familyBasis .quarkLeft .quarkLeft root.projector := by
  obtain ⟨i,rfl⟩ := quarkRootEquiv.surjective root
  have h := actual_yukawa_arrow_transports_labelled_root
    (fun j => (upEigenvalue j : ℂ))
    (fun _ _ h => upEigenvalue_injective (Complex.ofReal_injective h))
    upYukawa upYukawa_receipt
    F.quarkLeft F.upRight G.quarkLeft G.upRight UL UR arrow i
  exact h

theorem actual_lepton_arrow_transports_original_endpoint
    (F G : OriginalFamilyBasis I) (UL UR : unitary (Matrix I I ℂ))
    (arrow : (UL : Matrix I I ℂ) *
      reexpressFamilyArrow F.familyBasis .chargedRight .leptonLeft leptonYukawa *
      star (UR : Matrix I I ℂ) =
      reexpressFamilyArrow G.familyBasis .chargedRight .leptonLeft leptonYukawa)
    (endpoint : LeptonEndpoint I) :
    Flavor.conjugate UL (reexpressFamilyArrow F.familyBasis .leptonLeft .leptonLeft endpoint.projector) =
      reexpressFamilyArrow G.familyBasis .leptonLeft .leptonLeft endpoint.projector := by
  obtain ⟨i,rfl⟩ := leptonEndpointEquiv.surjective endpoint
  have h := actual_yukawa_arrow_transports_labelled_root
    (fun j => (leptonEigenvalue j : ℂ))
    (fun _ _ h => leptonEigenvalue_injective (Complex.ofReal_injective h))
    leptonYukawa leptonYukawa_receipt
    F.leptonLeft F.chargedRight G.leptonLeft G.chargedRight UL UR arrow i
  exact h

end AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
