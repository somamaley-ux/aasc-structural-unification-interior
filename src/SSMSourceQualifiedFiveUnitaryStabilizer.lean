import SSMSourceQualifiedMajoranaAction

/-! The five-unitary classical coefficient target with linked Majorana dual.
This is the product of the actual quark U(I)^3 and charged/Majorana U(I)^2
actions. It does not assert a faithful global/quantum flavor group or transport
theta, anomaly, boundary or additional physical-source attachments. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open Matrix
open AASCKleinGordon.StructuralSM Flavor MatrixGram
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev FiveUnitaryCoefficientGroup (I : Type*) [Fintype I] [DecidableEq I] :=
  FlavorGroup I × MajoranaGroup I

@[ext] structure ChargedNeutralPacket (I : Type*) [Fintype I] [DecidableEq I] where
  quark : YukawaPair I
  lepton : SymmetricMajoranaSpace I

def fiveUnitaryAct (g : FiveUnitaryCoefficientGroup I)
    (Y : ChargedNeutralPacket I) : ChargedNeutralPacket I :=
  ⟨g.1 • Y.quark, g.2 • Y.lepton⟩

instance : MulAction (FiveUnitaryCoefficientGroup I) (ChargedNeutralPacket I) where
  smul := fiveUnitaryAct
  one_smul Y := by
    apply ChargedNeutralPacket.ext
    · exact one_smul (FlavorGroup I) Y.quark
    · exact one_smul (MajoranaGroup I) Y.lepton
  mul_smul g h Y := by
    apply ChargedNeutralPacket.ext
    · exact SemigroupAction.mul_smul g.1 h.1 Y.quark
    · exact SemigroupAction.mul_smul g.2 h.2 Y.lepton

theorem five_unitary_coefficient_fixed_iff (g : FiveUnitaryCoefficientGroup I)
    (Y : ChargedNeutralPacket I) :
    g • Y = Y ↔ g.1 • Y.quark = Y.quark ∧ g.2 • Y.lepton = Y.lepton := by
  constructor
  · intro h
    exact ⟨congrArg (fun P : ChargedNeutralPacket I => P.quark) h,
      congrArg (fun P : ChargedNeutralPacket I => P.lepton) h⟩
  · rintro ⟨hq, hl⟩
    exact ChargedNeutralPacket.ext hq hl

theorem five_unitary_simple_linked_stabilizer [Nonempty I]
    (Y : ChargedNeutralPacket I) (du de : I → ℂ)
    (simpleUp : Function.Injective du) (simpleCharged : Function.Injective de)
    (upAnchor : Y.quark.up * star Y.quark.up = diagonal du)
    (chargedAnchor : Y.lepton.val.charged * star Y.lepton.val.charged = diagonal de)
    (downLinked : ∀ i j, i ≠ j → (Y.quark.down * star Y.quark.down) i j ≠ 0)
    (neutralLinked : ∀ i j, i ≠ j →
      (star Y.lepton.val.neutral * Y.lepton.val.neutral) i j ≠ 0)
    (upFullRank : IsUnit Y.quark.up) (downFullRank : IsUnit Y.quark.down)
    (chargedFullRank : IsUnit Y.lepton.val.charged) (neutralNonzero : Y.lepton.val.neutral ≠ 0)
    (g : FiveUnitaryCoefficientGroup I) :
    g • Y = Y ↔ ∃ quarkPhase leptonPhase : unitary ℂ,
      g = (quarkCommonPhase quarkPhase, (scalarPhase leptonPhase, scalarPhase leptonPhase)) ∧
        (leptonPhase : ℂ) ^ 2 = 1 := by
  rw [five_unitary_coefficient_fixed_iff,
    simple_linked_full_rank_quark_stabilizer Y.quark du simpleUp upAnchor downLinked
      upFullRank downFullRank,
    simple_linked_majorana_stabilizer Y.lepton de simpleCharged chargedAnchor neutralLinked
      chargedFullRank neutralNonzero]
  constructor
  · rintro ⟨⟨q, hq⟩, ⟨l, hl, hs⟩⟩
    exact ⟨q, l, Prod.ext hq hl, hs⟩
  · rintro ⟨q, l, hg, hs⟩
    exact ⟨⟨q, congrArg Prod.fst hg⟩, ⟨l, congrArg Prod.snd hg, hs⟩⟩

end AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
