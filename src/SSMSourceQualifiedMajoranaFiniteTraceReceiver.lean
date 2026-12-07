import SSMSourceQualifiedMajoranaRealPacket
import SSMRealFiniteTraceEndpoint
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Finite full-tuple complex traces construct the ACTUAL original Majorana
source arrow. The explicit coordinate equivalence is ordinary finite basis
data, not an implementer or a compatibility certificate. The signature keeps
all C-containing words, not only real parts of coefficient traces; thus the
missing anti-dual/CP information is not discarded. No minimal trace bound is
claimed. This is coefficient-source reconstruction, not full physical admission.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates

open Matrix
open AASCKleinGordon.StructuralSM SourceQualified.Stabilizer RealImplementation
variable {I : Type*} [Fintype I] [DecidableEq I]

def finiteCoordinateRealPacket {N : ℕ} (e : RealCarrier I ≃ Fin N) (Y : MajoranaPair I) :
    MajoranaOperatorLeg → Matrix (Fin N) (Fin N) ℝ :=
  fun leg => Matrix.reindexAlgEquiv ℝ ℝ e (actualRealOperators Y leg)

theorem finite_majorana_trace_signature_constructs_original_arrow
    (N : ℕ) (hN : 0 < N) (e : RealCarrier I ≃ Fin N)
    (Y Z : SymmetricMajoranaSpace I)
    (traces : FiniteFamilies.TraceWordsEqual
      (realHermitianEncoding (finiteCoordinateRealPacket e Y.val))
      (realHermitianEncoding (finiteCoordinateRealPacket e Z.val)) (2*N*N-1)) :
    ∃ g : MajoranaGroup I, g • Y = Z := by
  obtain ⟨OF,left,right,intertwines⟩ := finite_real_encoded_traces_construct_orthogonal N hN
    (finiteCoordinateRealPacket e Y.val) (finiteCoordinateRealPacket e Z.val) traces
  let F := Matrix.reindexAlgEquiv ℝ ℝ e
  let O : RealOperator I := F.symm OF
  have hFO : F O = OF := F.apply_symm_apply OF
  have transpose (M : RealOperator I) : F M.transpose = (F M).transpose := by
    ext i j
    rfl
  have orthogonalLeft : O.transpose * O = 1 := by
    apply F.injective
    rw [map_mul, map_one, transpose, hFO]
    exact left
  have orthogonalRight : O * O.transpose = 1 := by
    apply F.injective
    rw [map_mul, map_one, transpose, hFO]
    exact right
  let OU : unitary (RealOperator I) := ⟨O,orthogonalLeft,orthogonalRight⟩
  apply whole_real_packet_arrow_constructs_symmetric_source_arrow Y Z OU
  intro leg
  change O * actualRealOperators Y.val leg = actualRealOperators Z.val leg * O
  apply F.injective
  rw [map_mul, map_mul, hFO]
  exact intertwines leg

end AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates
