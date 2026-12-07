import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype

/-! CSP-S8.10's demand is specified before selecting/evaluating a source.
These are demand tags, not supplied occupants, licenses or standing records.
The family alphabet remains arbitrary; no generation count is an input. -/

namespace AASCKleinGordon.StructuralSM.ActualLawReception

inductive MatterKind where
  | neutralWeak | colorlessCharged | coloredUp | coloredDown
  deriving DecidableEq,Fintype

/-- The sixteen global structural roles of CSP-S8.1 after the separately
witnessed flavor-transition and CP-residue extensions are excluded. -/
inductive GlobalLawRole where
  | gaugeOrder | transport | curvatureHolonomy | chargeResponse
  | colorTransport | weakChiralResponse | anomalyCompatibility | gaugeVacuumCompatibility
  | matterRepresentation | colorBearingMatter | colorlessChargedMatter | neutralWeakMatter
  | massResponseSlot | chargeWitness | chargeLattice | higgsBridgeFixation
  deriving DecidableEq,Fintype

inductive InterfaceLawRole where
  | boundary | continuation
  deriving DecidableEq,Fintype

abbrev PreformedLawDemand (I : Type*) :=
  (I × MatterKind) ⊕ (GlobalLawRole ⊕ InterfaceLawRole)

inductive AdditionalPositiveRole where
  | flavorTransition | cpHolonomyResidue
  deriving DecidableEq,Fintype

theorem matter_kind_count : Fintype.card MatterKind = 4 := by decide
theorem global_law_demand_count : Fintype.card GlobalLawRole = 16 := by decide
theorem interface_law_demand_count : Fintype.card InterfaceLawRole = 2 := by decide

theorem preformed_demand_count (I : Type*) [Fintype I] :
    Fintype.card (PreformedLawDemand I) = Fintype.card I * 4 + 18 := by
  simp [PreformedLawDemand,Fintype.card_sum,Fintype.card_prod,
    matter_kind_count,global_law_demand_count,interface_law_demand_count]

/-- This counts demanded typed ports only. No positive occupation is inferred. -/
theorem preformed_demand_count_after_root (I : Type*) [Fintype I]
    (formed : Fintype.card I = 3) : Fintype.card (PreformedLawDemand I) = 30 := by
  rw [preformed_demand_count,formed]

end AASCKleinGordon.StructuralSM.ActualLawReception
