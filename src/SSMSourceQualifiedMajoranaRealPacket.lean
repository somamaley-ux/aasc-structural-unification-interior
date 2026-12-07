import SSMSourceQualifiedMajoranaGradedLift
import SSMSourceQualifiedMajoranaDualLift
import SSMSourceQualifiedRealAntiDual

/-! A class-first six-coordinate REAL operator packet for every charged plus
symmetric Majorana source coefficient pair, including singular/degenerate/zero
tensors. Fixed gradings, actual complex structure and actual anti-dual swap
occur in the packet. A whole orthogonal implementing arrow therefore DERIVES
the original linked U_L/U_e source arrow, rather than assuming compatibility
of a chosen complex coefficient implementer. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates

open Matrix
open AASCKleinGordon.StructuralSM SourceQualified.Stabilizer
open SourceQualified.Realification
variable {I : Type*} [Fintype I] [DecidableEq I]

inductive MajoranaOperatorLeg where
  | complexLinearity | leftGrade | dualGrade | antiDual | charged | neutral
  deriving DecidableEq, Fintype

abbrev RealCarrier (I : Type*) := Carrier I ⊕ Carrier I
abbrev RealOperator (I : Type*) := Matrix (RealCarrier I) (RealCarrier I) ℝ

/-- Declared before any source stratum, role, branch or availability filter. -/
def actualRealOperators (Y : MajoranaPair I) : MajoranaOperatorLeg → RealOperator I
  | .complexLinearity => complexStructure
  | .leftGrade => realify leftProjection
  | .dualGrade => realify dualProjection
  | .antiDual => realAntiDual dualSwap
  | .charged => realify (chargedOperator Y.charged)
  | .neutral => realify (neutralOperator Y.neutral)

theorem whole_real_packet_arrow_constructs_original_majorana_arrow
    (Y Z : MajoranaPair I) (O : unitary (RealOperator I))
    (intertwines : ∀ leg, (O : RealOperator I) * actualRealOperators Y leg =
      actualRealOperators Z leg * (O : RealOperator I)) :
    ∃ g : MajoranaGroup I, majoranaAct g Y = Z := by
  have hC : (O : RealOperator I) * complexStructure = complexStructure * (O : RealOperator I) :=
    intertwines .complexLinearity
  let U := unitaryFromOrthogonal O hC
  have hL : (U : Operator I) * leftProjection = leftProjection * (U : Operator I) :=
    realified_intertwiner_reflects leftProjection leftProjection O hC (intertwines .leftGrade)
  have hD : (U : Operator I) * dualProjection = dualProjection * (U : Operator I) :=
    realified_intertwiner_reflects dualProjection dualProjection O hC (intertwines .dualGrade)
  have hJ : (U : Operator I) * dualSwap = dualSwap * TraceSeparation.entryConj (U : Operator I) :=
    actual_real_antidual_intertwiner_reflects dualSwap O hC (intertwines .antiDual)
  have hcharged : (U : Operator I) * chargedOperator Y.charged =
      chargedOperator Z.charged * (U : Operator I) :=
    realified_intertwiner_reflects _ _ O hC (intertwines .charged)
  have hneutral : (U : Operator I) * neutralOperator Y.neutral =
      neutralOperator Z.neutral * (U : Operator I) :=
    realified_intertwiner_reflects _ _ O hC (intertwines .neutral)
  obtain ⟨UL,UD,UE,hU⟩ := actual_three_grades_reconstruct U hL hD
  change (U : Operator I) = threeMatrix UL UD UE at hU
  rw [hU] at hJ hcharged hneutral
  exact ⟨(UL,UE),actual_linked_three_arrow_reflects_majorana_pair UL UD UE Y Z hJ hcharged hneutral⟩

theorem whole_real_packet_arrow_constructs_symmetric_source_arrow
    (Y Z : SymmetricMajoranaSpace I) (O : unitary (RealOperator I))
    (intertwines : ∀ leg, (O : RealOperator I) * actualRealOperators Y.val leg =
      actualRealOperators Z.val leg * (O : RealOperator I)) :
    ∃ g : MajoranaGroup I, g • Y = Z := by
  obtain ⟨g,h⟩ := whole_real_packet_arrow_constructs_original_majorana_arrow Y.val Z.val O intertwines
  exact ⟨g,Subtype.ext h⟩

end AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates
