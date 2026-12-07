import SSMSourceQualifiedMajoranaTraceClassification
import SSMSourceQualifiedFiveUnitaryStabilizer
import SSMFullFlavorOrbit

/-! Whole five-unitary classical coefficient classification, including singular
quark/charged/Majorana matrices. The coefficient packet and actual action are
fixed before any stratum. Original physical source/attached-field lifting is
separate and may not be replaced by this coefficient orbit.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open Matrix
open AASCKleinGordon.StructuralSM Flavor MatrixGram MajoranaCoordinates RealImplementation

theorem finite_five_family_signatures_iff_actual_coefficient_arrow
    (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (e : RealCarrier (Fin N) ≃ Fin M)
    (Y Z : ChargedNeutralPacket (Fin N)) :
    (FiniteWords.TraceWordsEqual (leftGrams Y.quark) (leftGrams Z.quark) (2*N*N-1) ∧
      FiniteFamilies.TraceWordsEqual
        (realHermitianEncoding (finiteCoordinateRealPacket e Y.lepton.val))
        (realHermitianEncoding (finiteCoordinateRealPacket e Z.lepton.val)) (2*M*M-1)) ↔
      ∃ g : FiveUnitaryCoefficientGroup (Fin N), g • Y = Z := by
  rw [Flavor.finite_mixed_traces_iff_full_flavor_orbit N hN,
    finite_majorana_trace_signature_iff_original_arrow M hM e Y.lepton Z.lepton]
  constructor
  · rintro ⟨⟨g,hg⟩,⟨h,hh⟩⟩
    exact ⟨(g,h), ChargedNeutralPacket.ext hg hh⟩
  · rintro ⟨g,hg⟩
    exact ⟨⟨g.1,congrArg ChargedNeutralPacket.quark hg⟩,
      ⟨g.2,congrArg ChargedNeutralPacket.lepton hg⟩⟩

end AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
