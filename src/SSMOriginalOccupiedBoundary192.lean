import SSMOriginalOccupiedMarking191

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASC.SMOriginalOccupiedBoundary192
open AASC.SMOriginalCouplingQuotient
open AASC.SMOriginalCouplingBinding
open AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
  AASC.SMOriginalBridgeWitnessReduction AASC.SMOriginalNativeSourceBinding
  AASC.SMOriginalJointSourceBridge AASC.SMOriginalNeutralSourceInputs
  AASC.SMOriginalNeutralInventory AASC.SMOriginalNeutralCanonicalCore
  AASC.SMOriginalNeutralContextTransport AASC.SMOriginalNeutralReceipt
  AASC.SMOriginalNeutralField
  AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.ActualGauge
  AASCKleinGordon.StructuralSM.GradedGauge AASCKleinGordon.StructuralSM.GenerationPacket
  AASCKleinGordon.StructuralSM.InvariantTrilinears

variable {U : Type} {D : U} {y : OriginalYD U D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  {m : SourceModules y} {red : ReductionData y b vs v assemble} {rs : ResidualSchema red}
  {src : SourceCandidate m red rs} {d : DeformationInput src}
  {o : OriginalOrderInput d} {a : OriginalBridgeInput o}
  {owner : y.a1.Presentation y.target} {entry : SourceEntry y owner}
  {I : Type} [Fintype I] [DecidableEq I]
  {z : EdgePhases I} {p : OriginalFamilyParameters}



open AASCKleinGordon.StructuralSM.ActualLawReception
open AASC.SMOriginalNeutralSourceRoot AASC.SMOriginalNeutralBoundaryUse AASC.SMOriginalNeutralComparison

variable {formed : entry.CopyDomain I z p} {E : ℝ}
variable (receipt : Receipt entry z p formed E)
variable (bnd : CommonBoundary z p (permissions entry.inherited z p) receipt.assignment E)

local notation "Roots" => OccN entry z p formed E

/-- Read the actual occupied endpoints at the one common licensed baseline. -/
def occupiedBoundaryInput (r t : Roots) :=
  canonicalBoundaryInput z p (rootIndex z p r.val) (rootIndex z p t.val) bnd.length E

theorem occupied_boundary_retains_licence_and_response (r t : Roots) :
    let input := occupiedBoundaryInput receipt bnd r t
    Nonempty (entry.inherited.useLic I z p (.boundary input)) ∧
    evalOriginalFamilyUse z p (boundaryExpression input) =
      .ok (.scalar (fieldBoundaryTrace z p input)) ∧
    (r ≠ t → 0 < neutralTransferProbability (boundaryTime p.massScale bnd.length E)
      (rootIndex z p r.val) (rootIndex z p t.val)) := by
  intro input
  obtain ⟨i, hi⟩ := eligible_covers_source z p receipt.assignment r.val
  obtain ⟨j, hj⟩ := eligible_covers_source z p receipt.assignment t.val
  have inputEq : assignedBoundary z p receipt.assignment i j bnd.length E = input := by
    simp only [assignedBoundary, hi, hj, input, occupiedBoundaryInput]
  have hlic := bnd.permission i j
  rw [inputEq] at hlic
  refine ⟨⟨hlic⟩, receipt.compatible.originalB input bnd.positiveEnergy, ?_⟩
  intro h
  have hne : i ≠ j := by
    intro hij
    apply h
    exact Subtype.ext (hi.symm.trans ((congrArg receipt.assignment.assign hij).trans hj))
  simpa only [hi, hj] using bnd.participation i j hne

/-- The unique change of labels carries the same two raw endpoints and call. -/
theorem occupied_boundary_input_relabel (m n : Roots ≃ I) (i j : I) :
    occupiedBoundaryInput receipt bnd
        (n.symm ((m.symm.trans n) i)) (n.symm ((m.symm.trans n) j)) =
      occupiedBoundaryInput receipt bnd (m.symm i) (m.symm j) := by
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]

end AASC.SMOriginalOccupiedBoundary192

#check AASC.SMOriginalOccupiedBoundary192.occupiedBoundaryInput
#print axioms AASC.SMOriginalOccupiedBoundary192.occupiedBoundaryInput
#check AASC.SMOriginalOccupiedBoundary192.occupied_boundary_retains_licence_and_response
#print axioms AASC.SMOriginalOccupiedBoundary192.occupied_boundary_retains_licence_and_response
#check AASC.SMOriginalOccupiedBoundary192.occupied_boundary_input_relabel
#print axioms AASC.SMOriginalOccupiedBoundary192.occupied_boundary_input_relabel
