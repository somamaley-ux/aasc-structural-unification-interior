import SSMSourceQualifiedMajoranaTraceClassification

/-! Exact compatible charged/Majorana CP coefficient equations on ALL ranks.
The complete encoded complex trace signature includes the fixed complex
structure, both grades and the anti-dual operator BEFORE strata. It is not
replaced by real parts of coefficient-only traces. This coefficient target
does not discharge additional theta/anomaly/vacuum/physical-source CP data. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates
open Matrix
open AASCKleinGordon.StructuralSM SourceQualified.Stabilizer RealImplementation TraceSeparation
variable {I : Type*} [Fintype I] [DecidableEq I]

def conjugateMajoranaCoefficients (Y : SymmetricMajoranaSpace I) : SymmetricMajoranaSpace I :=
  ⟨⟨entryConj Y.val.charged,entryConj Y.val.neutral⟩,by
    ext i j
    exact congrArg star (congrArg (fun M : Matrix I I ℂ => M i j) Y.property)⟩

theorem actual_majorana_full_complex_signature_iff_compatible_cp_maps
    (N : ℕ) (positive : 0<N) (e : RealCarrier I ≃ Fin N)
    (Y : SymmetricMajoranaSpace I) :
    FiniteFamilies.TraceWordsEqual
      (realHermitianEncoding (finiteCoordinateRealPacket e Y.val))
      (realHermitianEncoding (finiteCoordinateRealPacket e (conjugateMajoranaCoefficients Y).val))
      (2*N*N-1) ↔
    ∃ L r : unitary (MatrixGram.Mat I),
      (L : MatrixGram.Mat I)*Y.val.charged*star (r : MatrixGram.Mat I) = entryConj Y.val.charged ∧
      neutralCongruence L Y.val.neutral = entryConj Y.val.neutral := by
  rw [finite_majorana_trace_signature_iff_original_arrow N positive e]
  constructor
  · rintro ⟨g,hg⟩
    have raw := congrArg Subtype.val hg
    exact ⟨g.1,g.2,congrArg MajoranaPair.charged raw,congrArg MajoranaPair.neutral raw⟩
  · rintro ⟨L,r,charged,neutral⟩
    refine ⟨(L,r),Subtype.ext ?_⟩
    exact MajoranaPair.ext charged neutral

end AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates
