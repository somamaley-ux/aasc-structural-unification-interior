import SSMOriginalOccupiedBoundary192

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace AASC.SMOriginalInheritedBoundary193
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


open AASC.SMOriginalRootedRestrictions AASC.SMOriginalOldNativeIncidence
open AASC.SMOriginalRootedChain AASC.SMOriginalOccupiedBoundary192

variable {formed : entry.CopyDomain I z p} {E : ℝ} {F : OldFixedTarget}
variable (receipt : Receipt entry z p formed E)
variable (bnd : CommonBoundary z p (permissions entry.inherited z p) receipt.assignment E)

local notation "Roots" => OccN entry z p formed E

variable (old : CompleteSource (a := a) (entry := entry) (z := z) (p := p) (formed := formed))
variable (q : OriginalQuotientOutputs F Roots) {mark : Roots ≃ I} {H : Type}
variable (betaSource : OriginalBetaVertex old q mark H)

/-- Read the current neutral boundary from the roots of the two actual inherited rows. -/
def inheritedBoundaryInput
    (old : CompleteSource (a := a) (entry := entry) (z := z) (p := p) (formed := formed))
    (q : OriginalQuotientOutputs F Roots) {mark : Roots ≃ I} {H : Type}
    (betaSource : OriginalBetaVertex old q mark H)
    (e f : Positioned Roots F.kind) : BoundaryInput (canonicalSource z p) := by
  let re : Roots := (AASC.SMOriginalRootedChain.chainRecord old q betaSource e).root
  let rf : Roots := (AASC.SMOriginalRootedChain.chainRecord old q betaSource f).root
  exact occupiedBoundaryInput receipt bnd re rf
theorem inherited_boundary_is_original_current_call
    (old : CompleteSource (a := a) (entry := entry) (z := z) (p := p) (formed := formed))
    (q : OriginalQuotientOutputs F Roots) {mark : Roots ≃ I} {H : Type}
    (betaSource : OriginalBetaVertex old q mark H)
    (e f : Positioned Roots F.kind) :
    inheritedBoundaryInput receipt bnd old q betaSource e f =
      occupiedBoundaryInput receipt bnd
        (currentRestriction (F := F) old mark e).root (currentRestriction (F := F) old mark f).root := by
  exact congrArg₂ (occupiedBoundaryInput receipt bnd)
    (chain_root old q betaSource e) (chain_root old q betaSource f)

theorem inherited_boundary_retains_current_licence_and_response
    (old : CompleteSource (a := a) (entry := entry) (z := z) (p := p) (formed := formed))
    (q : OriginalQuotientOutputs F Roots) {mark : Roots ≃ I} {H : Type}
    (betaSource : OriginalBetaVertex old q mark H)
    (e f : Positioned Roots F.kind) :
    let input := inheritedBoundaryInput receipt bnd old q betaSource e f
    Nonempty (entry.inherited.useLic I z p (.boundary input)) ∧
    evalOriginalFamilyUse z p (boundaryExpression input) =
      .ok (.scalar (fieldBoundaryTrace z p input)) ∧
    (e.1 ≠ f.1 → 0 < neutralTransferProbability (boundaryTime p.massScale bnd.length E)
      (rootIndex z p e.1.val) (rootIndex z p f.1.val)) := by
  intro input
  change Nonempty (entry.inherited.useLic I z p (.boundary
    (inheritedBoundaryInput receipt bnd old q betaSource e f))) ∧ _ ∧ _
  dsimp only [input]
  rw [inherited_boundary_is_original_current_call receipt bnd old q betaSource e f]
  exact occupied_boundary_retains_licence_and_response receipt bnd e.1 f.1

theorem inherited_boundary_follows_unique_relabeling
    (old : CompleteSource (a := a) (entry := entry) (z := z) (p := p) (formed := formed))
    (q : OriginalQuotientOutputs F Roots) {mark : Roots ≃ I} {H : Type}
    (betaSource : OriginalBetaVertex old q mark H)
    (e f : Positioned Roots F.kind)
    (next : Roots ≃ I) :
    inheritedBoundaryInput receipt bnd old q betaSource e f =
      occupiedBoundaryInput receipt bnd
        (next.symm ((mark.symm.trans next) (mark e.1)))
        (next.symm ((mark.symm.trans next) (mark f.1))) := by
  rw [occupied_boundary_input_relabel receipt bnd mark next]
  simpa only [Equiv.symm_apply_apply] using
    inherited_boundary_is_original_current_call receipt bnd old q betaSource e f

end AASC.SMOriginalInheritedBoundary193

#check AASC.SMOriginalInheritedBoundary193.inheritedBoundaryInput
#print axioms AASC.SMOriginalInheritedBoundary193.inheritedBoundaryInput
#check AASC.SMOriginalInheritedBoundary193.inherited_boundary_is_original_current_call
#print axioms AASC.SMOriginalInheritedBoundary193.inherited_boundary_is_original_current_call
#check AASC.SMOriginalInheritedBoundary193.inherited_boundary_retains_current_licence_and_response
#print axioms AASC.SMOriginalInheritedBoundary193.inherited_boundary_retains_current_licence_and_response
#check AASC.SMOriginalInheritedBoundary193.inherited_boundary_follows_unique_relabeling
#print axioms AASC.SMOriginalInheritedBoundary193.inherited_boundary_follows_unique_relabeling
