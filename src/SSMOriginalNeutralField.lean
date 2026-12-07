import SSMOriginalNeutralInventory
import SSMGradedGaugeOriginalProjection
import SSMGradedGaugeNeutralGeneration

/-! P0 Theorem4.2, preferred primitive-standing edition PDF15-17:
the SAME L,H carry the graded Weinberg operation. Its actual original-odd
projection and Higgs-background evaluation yield the complete Majorana matrix;
its RIGHT Gram generates the already retained neutral propagation and B call.
No commuting valuation of odd generators, physical occupancy or complete-use
licensing is inferred. Original source/field permission is explicitly received.
-/
noncomputable section
set_option autoImplicit false
namespace AASC.SMOriginalNeutralField

open Matrix
open AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.GradedGauge
open AASCKleinGordon.StructuralSM.ActualGauge
open AASC.SMOriginalNeutralCanonicalCore
open AASC.SMOriginalNeutralComparison
open AASC.SMOriginalNeutralBoundaryUse
open AASC.SMOriginalNeutralBoundaryRecord
open AASC.SMOriginalNeutralInventory

universe u v w x y
variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Full real graded operation; conjugate odd generators remain independent. -/
def neutralField (p : OriginalFamilyParameters) : ChargedSM.LawAlgebra I :=
  realNeutralWeinbergOperation I (neutralWeinbergTensor p.massScale p.vacuum)

theorem neutral_field_gauge_invariant (p : OriginalFamilyParameters) (g : SMGroup) :
    actualRetainedLawAction I g (neutralField (I := I) p) = neutralField p :=
  actual_real_neutral_invariant I _ g

/-- Original coefficient extraction, not replacement of the real action. -/
def fieldBackground (p : OriginalFamilyParameters) :=
  originalHiggsBackgroundEvaluation I p.vacuum
    (originalOddProjection I (neutralField (I := I) p))

theorem actual_background_mass (p : OriginalFamilyParameters) :
    fieldBackground (I := I) p =
      neutralMajoranaMassOperation I (neutralMajoranaMass p.massScale) := by
  unfold fieldBackground neutralField
  rw [real_neutral_original_retraction]
  exact generated_neutral_field_background_mass I p.massScale p.vacuum
    (ne_of_gt p.vacuum_pos)

/-- Ordered exterior coefficient detectors, indexed by the actual roots. -/
def rootedObservedMass (z : EdgePhases I) (p : OriginalFamilyParameters)
    (r s : CanonicalCandidate z p) : ℂ :=
  neutralMassProbe I (rootIndex z p r) (rootIndex z p s) (fieldBackground p)

theorem rooted_detector_readback (z : EdgePhases I) (p : OriginalFamilyParameters)
    (r s : CanonicalCandidate z p) :
    rootedObservedMass z p r s =
      neutralMajoranaMass p.massScale (rootIndex z p r) (rootIndex z p s) := by
  unfold rootedObservedMass
  rw [actual_background_mass]
  exact neutral_majorana_symmetric_mass_probe I _
    (generated_neutral_mass_symmetric I p.massScale) _ _

/-- Recover the WHOLE original matrix through the proved exhaustive root map. -/
def recoveredMass (z : EdgePhases I) (p : OriginalFamilyParameters) : Matrix I I ℂ :=
  fun i j => rootedObservedMass z p (canonicalCandidateEquiv z p i)
    (canonicalCandidateEquiv z p j)

theorem entire_mass_recovered (z : EdgePhases I) (p : OriginalFamilyParameters) :
    recoveredMass z p = neutralMajoranaMass p.massScale := by
  funext i j
  simp only [recoveredMass, rooted_detector_readback, root_index_apply]

theorem actual_right_gram (z : EdgePhases I) (p : OriginalFamilyParameters) :
    star (recoveredMass z p) * recoveredMass z p =
      (p.massScale ^ 2 : ℝ) • neutralResponse := by
  rw [entire_mass_recovered]
  exact neutralMajoranaMass_right_response p.massScale

def fieldFlow (z : EdgePhases I) (p : OriginalFamilyParameters) (L E : ℝ) :=
  neutralMassSourceFlow (recoveredMass z p) L E

theorem detector_generated_flow (z : EdgePhases I) (p : OriginalFamilyParameters)
    (L E : ℝ) : fieldFlow z p L E = neutralFlow (boundaryTime p.massScale L E) := by
  unfold fieldFlow
  rw [entire_mass_recovered]
  exact neutralMassSourceFlow_original p.massScale L E

def fieldBoundaryTrace (z : EdgePhases I) (p : OriginalFamilyParameters)
    (q : BoundaryInput (canonicalSource z p)) : ℂ :=
  (q.detectionEndpoint.projector * fieldFlow z p q.length q.energy *
    q.preparationEndpoint.projector * star (fieldFlow z p q.length q.energy)).trace

theorem field_boundary_same_native (z : EdgePhases I) (p : OriginalFamilyParameters)
    (q : BoundaryInput (canonicalSource z p)) :
    fieldBoundaryTrace z p q = AASC.SMOriginalNeutralSourceRoot.computedTrace (receiveInput p q) := by
  simp only [fieldBoundaryTrace, detector_generated_flow]
  rfl

theorem original_B_from_actual_field (z : EdgePhases I) (p : OriginalFamilyParameters)
    (q : BoundaryInput (canonicalSource z p)) (hE : 0 < q.energy) :
    evalOriginalFamilyUse z p (boundaryExpression q) =
      .ok (.scalar (fieldBoundaryTrace z p q)) := by
  rw [field_boundary_same_native]
  exact original_boundary_expression_readout z p q hE

/-- Actual computation plus original field/source/H-background permission.
No field is a desired matching equation or a finished neutral receipt. -/
structure FieldEvent (p : OriginalFamilyParameters)
    (Licence : (p : OriginalFamilyParameters) → ChargedSM.LawAlgebra I → Type v) where
  permission : Licence p (neutralField p)
  law : ChargedSM.LawAlgebra I
  mass : Matrix I I ℂ

def evaluateField (z : EdgePhases I) (p : OriginalFamilyParameters)
    {Licence : (p : OriginalFamilyParameters) → ChargedSM.LawAlgebra I → Type v}
    (permission : Licence p (neutralField p)) : FieldEvent p Licence :=
  ⟨permission, neutralField p, recoveredMass z p⟩

theorem evaluated_field_computes (z : EdgePhases I) (p : OriginalFamilyParameters)
    {Licence : (p : OriginalFamilyParameters) → ChargedSM.LawAlgebra I → Type v}
    (permission : Licence p (neutralField p)) :
    (evaluateField z p permission).permission = permission ∧
    (evaluateField z p permission).law = neutralField p ∧
    (evaluateField z p permission).mass = neutralMajoranaMass p.massScale :=
  ⟨rfl, rfl, entire_mass_recovered z p⟩

/-- SAME charged/seed/B record, now retaining the actual field computation and
its explicitly received permission. No failed prefix or old status is repaired. -/
def fieldPacketRecord (z : EdgePhases I) (p : OriginalFamilyParameters)
    (before : OriginalFamilyHistory z p) (r s t : CanonicalCandidate z p)
    {Auth : OriginalFamilyUse I → Type v}
    {Permit : ContractionInput z p → Type w}
    {BoundaryAuth : BoundaryInput (canonicalSource z p) → Type x}
    {Licence : (p : OriginalFamilyParameters) → ChargedSM.LawAlgebra I → Type y}
    (licences : SeedLicences z p r s t Auth)
    (request : ContractionInput z p) (permission : Permit request)
    (fieldPermission : Licence p (neutralField p))
    (q : BoundaryInput (canonicalSource z p)) (authority : BoundaryAuth q) :=
  packetRecord z p before r s t
    (BoundaryAuth := fun call => FieldEvent p Licence × BoundaryAuth call)
    licences request permission q (evaluateField z p fieldPermission, authority)

theorem same_packet_field_B (z : EdgePhases I) (p : OriginalFamilyParameters)
    (before : OriginalFamilyHistory z p) (r s t : CanonicalCandidate z p)
    {Auth : OriginalFamilyUse I → Type v}
    {Permit : ContractionInput z p → Type w}
    {BoundaryAuth : BoundaryInput (canonicalSource z p) → Type x}
    {Licence : (p : OriginalFamilyParameters) → ChargedSM.LawAlgebra I → Type y}
    (licences : SeedLicences z p r s t Auth)
    (request : ContractionInput z p) (permission : Permit request)
    (fieldPermission : Licence p (neutralField p))
    (q : BoundaryInput (canonicalSource z p)) (authority : BoundaryAuth q)
    (hE : 0 < q.energy) :
    let record := fieldPacketRecord z p before r s t licences request permission
      fieldPermission q authority
    record.authority.2.2.2.1.permission = fieldPermission ∧
    record.authority.2.2.2.1.mass = neutralMajoranaMass p.massScale ∧
    record.authority.2.2.2.2 = authority ∧
    record.status = .ok (.scalar (fieldBoundaryTrace z p q)) :=
  ⟨rfl, entire_mass_recovered z p, rfl, original_B_from_actual_field z p q hE⟩

end AASC.SMOriginalNeutralField
