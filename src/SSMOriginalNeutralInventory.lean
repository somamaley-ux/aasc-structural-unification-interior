import SSMOriginalNeutralComparison
import SSMGenerationChargedReceiver
import SSMGradedGaugeFamilyContractions
import SSMChargeAnomaly

/-! P0 Definition2.1/section2.1 and Theorem4.2, PDF5-8/14-15:
the original inherited chiral inventory and charged contractions on the SAME
packet as the constructed neutral root. The full color/weak tensor products,
five physical gauge actions and Weyl-spin contractions are the accepted056
operations, not a new numerical table or a choice of decomposable fields.

The input H consists of the original independent Higgs and dual slots. Its
physical interpretation and a particular request's joint permission are received
at their original source boundary. Arbitrary H is not asserted to be a physical
conjugate pair or the p.vacuum background. The computed event is retained in
668's actual B record. This retention does not turn the matrix-only history
grammar into the complete representation/tensor closure of Proposition4.5.
-/
noncomputable section
set_option autoImplicit false
namespace AASC.SMOriginalNeutralInventory

open AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.InvariantTrilinears
open AASCKleinGordon.StructuralSM.ActualGauge
open AASCKleinGordon.StructuralSM.GradedGauge
open AASC.SMOriginalNeutralCanonicalCore
open AASC.SMOriginalNeutralComparison
open AASC.SMOriginalNeutralBoundaryUse
open AASC.SMOriginalNeutralBoundaryRecord

universe u v w x
variable {I : Type u} [Fintype I] [DecidableEq I]

abbrev RootedFields (z : EdgePhases I) (p : OriginalFamilyParameters) :=
  ActualFieldTuple (CanonicalCandidate z p)

/-- Pull back every original species and spin component through the PROVED
source-root parametrization. No pairing of physical quark/lepton eigenlines. -/
def fieldCoordinates (z : EdgePhases I) (p : OriginalFamilyParameters) :
    RootedFields z p ≃ₗ[ℂ] ActualFieldTuple I where
  toFun a :=
    (fun (i,s) => a.1 (canonicalCandidateEquiv z p i,s),
     fun (i,s) => a.2.1 (canonicalCandidateEquiv z p i,s),
     fun (i,s) => a.2.2.1 (canonicalCandidateEquiv z p i,s),
     fun (i,s) => a.2.2.2.1 (canonicalCandidateEquiv z p i,s),
     fun (i,s) => a.2.2.2.2 (canonicalCandidateEquiv z p i,s))
  invFun a :=
    (fun (r,s) => a.1 (rootIndex z p r,s),
     fun (r,s) => a.2.1 (rootIndex z p r,s),
     fun (r,s) => a.2.2.1 (rootIndex z p r,s),
     fun (r,s) => a.2.2.2.1 (rootIndex z p r,s),
     fun (r,s) => a.2.2.2.2 (rootIndex z p r,s))
  left_inv := by intro a; simp [rootIndex]
  right_inv := by intro a; simp [rootIndex]
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def rootedRepresentation (z : EdgePhases I) (p : OriginalFamilyParameters) :
    SMGroup →* (RootedFields z p ≃ₗ[ℂ] RootedFields z p) :=
  transportRepresentation (actualFieldRepresentation I) (fieldCoordinates z p).symm

theorem field_coordinate_gauge_square (z : EdgePhases I)
    (p : OriginalFamilyParameters) (g : SMGroup) (a : RootedFields z p) :
    fieldCoordinates z p (rootedRepresentation z p g a) =
      actualFieldRepresentation I g (fieldCoordinates z p a) := by
  simp [rootedRepresentation]

/-- Actual source coefficients on the rooted occurrence presentation. -/
def rootedYukawa (z : EdgePhases I) (p : OriginalFamilyParameters) :
    ChargedSM.YukawaParameters (CanonicalCandidate z p) where
  up r s := (chargedParameters z).up (rootIndex z p r) (rootIndex z p s)
  down r s := (chargedParameters z).down (rootIndex z p r) (rootIndex z p s)
  chargedLepton r s := (chargedParameters z).chargedLepton
    (rootIndex z p r) (rootIndex z p s)

theorem rooted_yukawa_readback (z : EdgePhases I) (p : OriginalFamilyParameters)
    (i j : I) :
    (rootedYukawa z p).up (canonicalCandidateEquiv z p i)
      (canonicalCandidateEquiv z p j) = upYukawa i j ∧
    (rootedYukawa z p).down (canonicalCandidateEquiv z p i)
      (canonicalCandidateEquiv z p j) = uniformChargedFactor z i j ∧
    (rootedYukawa z p).chargedLepton (canonicalCandidateEquiv z p i)
      (canonicalCandidateEquiv z p j) = leptonYukawa i j := by
  simp [rootedYukawa, root_index_apply, chargedParameters]

/-- One complete charged tensor contraction, not a selected component table.
The finite sum traverses the whole root set by its proved equivalence with I. -/
def rootedContraction (z : EdgePhases I) (p : OriginalFamilyParameters)
    (H : Doublet × WeakDual) (a b : RootedFields z p) : ℂ :=
  fullFamilyContraction I (chargedParameters z) H
    (fieldCoordinates z p a) (fieldCoordinates z p b)

theorem contraction_full_source_formula (z : EdgePhases I)
    (p : OriginalFamilyParameters) (H : Doublet × WeakDual)
    (a b : RootedFields z p) :
    rootedContraction z p H a b =
      ∑ i : I, ∑ j : I, ∑ s : Fin 2, ∑ t : Fin 2, ChargedSM.epsilon s t *
        (upYukawa i j * fullUp H.1
          (b.2.2.1 (canonicalCandidateEquiv z p j,t))
          (a.1 (canonicalCandidateEquiv z p i,s)) +
         uniformChargedFactor z i j * fullDown H.2
          (b.2.2.2.1 (canonicalCandidateEquiv z p j,t))
          (a.1 (canonicalCandidateEquiv z p i,s)) +
         leptonYukawa i j *
          (H.2 (a.2.1 (canonicalCandidateEquiv z p i,s)) *
            b.2.2.2.2 (canonicalCandidateEquiv z p j,t))) := rfl

theorem rooted_contraction_gauge_invariant (z : EdgePhases I)
    (p : OriginalFamilyParameters) (g : SMGroup) (H : Doublet × WeakDual)
    (a b : RootedFields z p) :
    rootedContraction z p (smHiggs g H.1, actualConjugateHiggs g H.2)
      (rootedRepresentation z p g a) (rootedRepresentation z p g b) =
        rootedContraction z p H a b := by
  unfold rootedContraction
  rw [field_coordinate_gauge_square, field_coordinate_gauge_square]
  exact actual_full_family_contraction_invariant I (chargedParameters z) g H
    (fieldCoordinates z p a) (fieldCoordinates z p b)

theorem same_occurrence_anomalies (z : EdgePhases I) (p : OriginalFamilyParameters) :
    letI := Fintype.ofEquiv I (canonicalCandidateEquiv z p)
    let J := CanonicalCandidate z p
    (∑ _r : J, ∑ f : LocalLaw.ChiralSpecies, LocalLaw.cubicColorContribution f) = 0 ∧
    (∑ _r : J, ∑ f : LocalLaw.ChiralSpecies, LocalLaw.colorSquaredChargeContribution f) = 0 ∧
    (∑ _r : J, ∑ f : LocalLaw.ChiralSpecies, LocalLaw.weakSquaredChargeContribution f) = 0 ∧
    (∑ _r : J, ∑ f : LocalLaw.ChiralSpecies, LocalLaw.chargeCubeContribution f) = 0 ∧
    (∑ _r : J, ∑ f : LocalLaw.ChiralSpecies, LocalLaw.gravitationalChargeContribution f) = 0 ∧
    Even (∑ _r : J, ∑ f : LocalLaw.ChiralSpecies, LocalLaw.weakDoubletContribution f) := by
  letI := Fintype.ofEquiv I (canonicalCandidateEquiv z p)
  exact ⟨LocalLaw.family_sum_of_zero _ LocalLaw.per_copy_anomaly_and_parity.1,
    LocalLaw.family_sum_of_zero _ LocalLaw.per_copy_anomaly_and_parity.2.1,
    LocalLaw.family_sum_of_zero _ LocalLaw.per_copy_anomaly_and_parity.2.2.1,
    LocalLaw.family_sum_of_zero _ LocalLaw.per_copy_anomaly_and_parity.2.2.2.1,
    LocalLaw.family_sum_of_zero _ LocalLaw.per_copy_anomaly_and_parity.2.2.2.2.1,
    LocalLaw.total_weak_doublets_even⟩

/-- The whole actual request, formed before receiving its original joint
type/role/source permission. No successful answer is an input. -/
structure ContractionInput (z : EdgePhases I) (p : OriginalFamilyParameters) where
  higgs : Doublet × WeakDual
  left : RootedFields z p
  right : RootedFields z p

def contractionValue (z : EdgePhases I) (p : OriginalFamilyParameters)
    (q : ContractionInput z p) : ℂ :=
  rootedContraction z p q.higgs q.left q.right

def gaugeInput (z : EdgePhases I) (p : OriginalFamilyParameters) (g : SMGroup)
    (q : ContractionInput z p) : ContractionInput z p :=
  ⟨(smHiggs g q.higgs.1, actualConjugateHiggs g q.higgs.2),
    rootedRepresentation z p g q.left, rootedRepresentation z p g q.right⟩

theorem actual_request_gauge_square (z : EdgePhases I)
    (p : OriginalFamilyParameters) (g : SMGroup) (q : ContractionInput z p) :
    contractionValue z p (gaugeInput z p g q) = contractionValue z p q :=
  rooted_contraction_gauge_invariant z p g q.higgs q.left q.right

/-- Source-specific evaluated record. The constructor below computes value;
this record's mere type certifies no authority or generated-history closure. -/
structure ContractionEvent (z : EdgePhases I) (p : OriginalFamilyParameters)
    (Permit : ContractionInput z p → Type v) where
  request : ContractionInput z p
  permission : Permit request
  value : ℂ

def evaluateContraction (z : EdgePhases I) (p : OriginalFamilyParameters)
    {Permit : ContractionInput z p → Type v} (q : ContractionInput z p)
    (permission : Permit q) : ContractionEvent z p Permit :=
  ⟨q, permission, contractionValue z p q⟩

theorem evaluated_contraction_computes (z : EdgePhases I) (p : OriginalFamilyParameters)
    {Permit : ContractionInput z p → Type v} (q : ContractionInput z p)
    (permission : Permit q) :
    (evaluateContraction z p q permission).request = q ∧
    (evaluateContraction z p q permission).permission = permission ∧
    (evaluateContraction z p q permission).value =
      fullFamilyContraction I (chargedParameters z) q.higgs
        (fieldCoordinates z p q.left) (fieldCoordinates z p q.right) :=
  ⟨rfl,rfl,rfl⟩

/-- The same exact evaluated contraction is retained with668's seed and B
permissions. This changes no old native expression, outcome or failed prefix. -/
def packetRecord (z : EdgePhases I) (p : OriginalFamilyParameters)
    (before : OriginalFamilyHistory z p) (r s t : CanonicalCandidate z p)
    {Auth : OriginalFamilyUse I → Type v}
    {Permit : ContractionInput z p → Type w}
    {BoundaryAuth : BoundaryInput (canonicalSource z p) → Type x}
    (licences : SeedLicences z p r s t Auth)
    (request : ContractionInput z p) (permission : Permit request)
    (q : BoundaryInput (canonicalSource z p)) (authority : BoundaryAuth q) :=
  seededBoundaryRecord z p before r s t
    (BoundaryAuth := fun call => ContractionEvent z p Permit × BoundaryAuth call)
    licences q (evaluateContraction z p request permission, authority)

theorem same_packet_contraction_receipt (z : EdgePhases I)
    (p : OriginalFamilyParameters) (before : OriginalFamilyHistory z p)
    (r s t : CanonicalCandidate z p)
    {Auth : OriginalFamilyUse I → Type v}
    {Permit : ContractionInput z p → Type w}
    {BoundaryAuth : BoundaryInput (canonicalSource z p) → Type x}
    (licences : SeedLicences z p r s t Auth)
    (request : ContractionInput z p) (permission : Permit request)
    (q : BoundaryInput (canonicalSource z p)) (authority : BoundaryAuth q)
    (g : SMGroup) :
    let record := packetRecord z p before r s t licences request permission q authority
    record.authority.2.2.1.request = request ∧
    record.authority.2.2.1.permission = permission ∧
    record.authority.2.2.1.value = contractionValue z p request ∧
    record.authority.2.2.2 = authority ∧
    contractionValue z p (gaugeInput z p g request) = record.authority.2.2.1.value :=
  ⟨rfl,rfl,rfl,rfl,actual_request_gauge_square z p g request⟩

theorem packet_record_matrix_history_transport (z : EdgePhases I)
    (p : OriginalFamilyParameters) (before : OriginalFamilyHistory z p)
    (r s t : CanonicalCandidate z p)
    {Auth : OriginalFamilyUse I → Type v}
    {Permit : ContractionInput z p → Type w}
    {BoundaryAuth : BoundaryInput (canonicalSource z p) → Type x}
    (licences : SeedLicences z p r s t Auth)
    (request : ContractionInput z p) (permission : Permit request)
    (q : BoundaryInput (canonicalSource z p)) (authority : BoundaryAuth q)
    (F : OriginalFamilyBasis I) :
    originalFamilyEntriesInBasis z p F
      (packetRecord z p before r s t licences request permission q authority).history.1 =
    (originalFamilyEntries z p
      (packetRecord z p before r s t licences request permission q authority).history.1).map
        (reexpressOriginalFamilyEvent F) :=
  seeded_record_history_transport z p before r s t
    (BoundaryAuth := fun call => ContractionEvent z p Permit × BoundaryAuth call)
    licences q (evaluateContraction z p request permission, authority) F

end AASC.SMOriginalNeutralInventory
