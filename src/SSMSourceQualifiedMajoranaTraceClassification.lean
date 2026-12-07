import SSMSourceQualifiedMajoranaFiniteTraceReceiver
import SSMSourceQualifiedMajoranaOperatorForward
import SSMRealEncodedTraceConverse

/-! Complete finite complex trace classification for the declared charged-plus-
Majorana coefficient source. Fixed complex structure, both grades and actual
anti-dual swap are generators, before any stratum is chosen. This does not
license a full physical source or erase additional retained attachments.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates
open Matrix
open AASCKleinGordon.StructuralSM SourceQualified.Stabilizer RealImplementation
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem original_majorana_arrow_preserves_finite_trace_signature
    (N : ℕ) (hN : 0 < N) (e : RealCarrier I ≃ Fin N)
    (Y Z : SymmetricMajoranaSpace I)
    (arrow : ∃ g : MajoranaGroup I, g • Y = Z) :
    FiniteFamilies.TraceWordsEqual
      (realHermitianEncoding (finiteCoordinateRealPacket e Y.val))
      (realHermitianEncoding (finiteCoordinateRealPacket e Z.val)) (2*N*N-1) := by
  obtain ⟨g,rfl⟩ := arrow
  obtain ⟨OU,intertwines⟩ :=
    original_majorana_arrow_constructs_whole_real_packet_arrow g Y.val
  let F := Matrix.reindexAlgEquiv ℝ ℝ e
  let OF := F (OU : RealOperator I)
  have transpose (M : RealOperator I) : F M.transpose = (F M).transpose := by
    ext i j
    rfl
  have left : OF.transpose * OF = 1 := by
    change (F (OU : RealOperator I)).transpose * F (OU : RealOperator I) = 1
    have hleft : (OU : RealOperator I).transpose * (OU : RealOperator I) = 1 := OU.property.1
    rw [← transpose, ← map_mul, hleft, map_one]
  have right : OF * OF.transpose = 1 := by
    change F (OU : RealOperator I) * (F (OU : RealOperator I)).transpose = 1
    have hright : (OU : RealOperator I) * (OU : RealOperator I).transpose = 1 := OU.property.2
    rw [← transpose, ← map_mul, hright, map_one]
  apply orthogonal_preserves_encoded_finite_traces N hN
    (finiteCoordinateRealPacket e Y.val) (finiteCoordinateRealPacket e (g • Y).val)
    OF left right
  intro leg
  change F (OU : RealOperator I) * F (actualRealOperators Y.val leg) =
    F (actualRealOperators (majoranaAct g Y.val) leg) * F (OU : RealOperator I)
  rw [← map_mul, ← map_mul, intertwines leg]

theorem finite_majorana_trace_signature_iff_original_arrow
    (N : ℕ) (hN : 0 < N) (e : RealCarrier I ≃ Fin N)
    (Y Z : SymmetricMajoranaSpace I) :
    FiniteFamilies.TraceWordsEqual
      (realHermitianEncoding (finiteCoordinateRealPacket e Y.val))
      (realHermitianEncoding (finiteCoordinateRealPacket e Z.val)) (2*N*N-1) ↔
      ∃ g : MajoranaGroup I, g • Y = Z := by
  constructor
  · exact finite_majorana_trace_signature_constructs_original_arrow N hN e Y Z
  · exact original_majorana_arrow_preserves_finite_trace_signature N hN e Y Z

end AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates
