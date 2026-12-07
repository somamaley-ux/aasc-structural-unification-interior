import SSMOriginalBridgeFormation227

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalRawBridgeLeg228

open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
open AASC.SMOriginalNativeSourceBinding AASC.SMOriginalBridgeWitnessReduction
open AASC.SMOriginalJointSourceBridge AASC.SMOriginalBridgeFormation227

variable {I : Type} {D : I} {y : OriginalYD I D}
variable {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
variable {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
variable {m : SourceModules y} {p : ReductionData y b vs v assemble} {rs : ResidualSchema p}
variable {s : SourceCandidate m p rs}
variable {d : DeformationInput s} {o : OriginalOrderInput d} (a : OriginalBridgeInput o)

/-- A read of the retained raw bridge leg, before the endpoint quotient. -/
inductive RawLeg (w : BridgeAdmitted a) where
  | inherited (old : SourceWitness (s.native .deformation))
      (key : (deformationPoint a w).val.1 = Sum.inl old)
  | attained (event : Occurrence p) (native : Admitted (nativeDeformationFamily d))
      (atEvent : native.val.1 = event)
      (presentation : intoOriginalPresentation d native = deformationPoint a w)

/-- Both branches are computed from the original witness. On the A6 branch the
same formation licence, Type-valued domain and conditions are reindexed. -/
def readRawLeg (w : BridgeAdmitted a) : RawLeg a w := by
  cases key : (deformationPoint a w).val.1 with
  | inl old => exact .inherited old key
  | inr event =>
    have same : actualA6Witness s event = (deformationPoint a w).val.1 := key.symm
    have exactLeg := issued_bridge_A6_presentation_at_occurrence a w event same
    exact .attained event (admittedIssuedBridgeA6 a w event same) exactLeg.1 exactLeg.2

/-- Two A6 realizations of the exact retained leg have the same occurrence,
regardless of whether one used reduced mediation to locate the bridge. -/
theorem exact_raw_leg_occurrence_unique (w : BridgeAdmitted a)
    (first second : Admitted (nativeDeformationFamily d))
    (left : intoOriginalPresentation d first = deformationPoint a w)
    (right : intoOriginalPresentation d second = deformationPoint a w) :
    first.val.1 = second.val.1 := by
  have keyLeft := (issued_bridge_A6_attainment_iff a w first.val.1).mp ⟨first, rfl, left⟩
  have keyRight := (issued_bridge_A6_attainment_iff a w second.val.1).mp ⟨second, rfl, right⟩
  exact Sum.inr.inj (keyLeft.trans keyRight.symm)

/-- The inherited branch of the same original sum excludes an A6 realization
of this raw leg. It says nothing about other bridges or equal readouts. -/
theorem inherited_leg_excludes_exact_A6
    (w : BridgeAdmitted a) (old : SourceWitness (s.native .deformation))
    (key : (deformationPoint a w).val.1 = Sum.inl old) :
    ¬ ∃ native : Admitted (nativeDeformationFamily d),
      intoOriginalPresentation d native = deformationPoint a w := by
  rintro ⟨native, exactLeg⟩
  have identity := (issued_bridge_A6_attainment_iff a w native.val.1).mp ⟨native, rfl, exactLeg⟩
  have impossible : (Sum.inr native.val.1 : Wdef s) = Sum.inl old := identity.trans key
  cases impossible

end AASC.SMOriginalRawBridgeLeg228


#check AASC.SMOriginalRawBridgeLeg228.readRawLeg
#print axioms AASC.SMOriginalRawBridgeLeg228.readRawLeg
#check AASC.SMOriginalRawBridgeLeg228.exact_raw_leg_occurrence_unique
#print axioms AASC.SMOriginalRawBridgeLeg228.exact_raw_leg_occurrence_unique
#check AASC.SMOriginalRawBridgeLeg228.inherited_leg_excludes_exact_A6
#print axioms AASC.SMOriginalRawBridgeLeg228.inherited_leg_excludes_exact_A6
