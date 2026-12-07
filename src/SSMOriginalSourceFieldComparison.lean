import SSMOriginalRootedChain

/-! Frozen N2: restrict the ORIGINAL whole-field comparison through the existing
722 field/role chart. This draft does not construct Eq6, If, richRcf, or physical
source authority. It retains the actual full five-field/all-left source tuple.
No fixed weak component is asserted invariant under an arbitrary basis change.
The primitive comparison below is an ORIGINAL conditional input; its title does
not certify that arbitrary supplied functions come from the original source.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AASC.SMOriginalSourceFieldComparison
open AASC.SMOriginalPolynomialRoles
open AASC.SMOriginalRootedRestrictions
open AASCKleinGordon.StructuralSM
  AASCKleinGordon.StructuralSM.ActualGauge
  AASCKleinGordon.StructuralSM.InvariantTrilinears
  AASCKleinGordon.StructuralSM.GradedGauge
  AASCKleinGordon.StructuralSM.GenerationPacket

/-- Original full source representation comparison, before taking role readers.
The local squares come from that SAME source field transport at each family.
There is no chosen coupling value, finished count-free record or Eq6 input. -/
structure NativeSourceComparison (I : Type) where
  family : I ≃ I
  gauge : SMGroup ≃* SMGroup
  field : ActualFieldTuple I ≃ₗ[ℂ] ActualFieldTuple I
  cell : I → CellFields ≃ₗ[ℂ] CellFields
  local_readback : ∀ (x : ActualFieldTuple I) (i : I) (spin : Fin 2),
    fieldAt (field x) (family i) spin = cell i (fieldAt x i spin)
  intertwines : ∀ (g : SMGroup) (x : ActualFieldTuple I),
    field (actualFieldRepresentation I g x) =
      actualFieldRepresentation I (gauge g) (field x)

variable {I : Type}

namespace NativeSourceComparison

def identity : NativeSourceComparison I where
  family := Equiv.refl I
  gauge := MulEquiv.refl SMGroup
  field := LinearEquiv.refl ℂ (ActualFieldTuple I)
  cell := fun _ => LinearEquiv.refl ℂ CellFields
  local_readback := fun _ _ _ => rfl
  intertwines := fun _ _ => rfl

/-- Original composition order: first s, then t. -/
def comp (s t : NativeSourceComparison I) : NativeSourceComparison I where
  family := s.family.trans t.family
  gauge := s.gauge.trans t.gauge
  field := s.field.trans t.field
  cell := fun i => (s.cell i).trans (t.cell (s.family i))
  local_readback := by
    intro x i spin
    change fieldAt (t.field (s.field x)) (t.family (s.family i)) spin =
      t.cell (s.family i) (s.cell i (fieldAt x i spin))
    rw [t.local_readback, s.local_readback]
  intertwines := by
    intro g x
    change t.field (s.field (actualFieldRepresentation I g x)) =
      actualFieldRepresentation I (t.gauge (s.gauge g)) (t.field (s.field x))
    rw [s.intertwines, t.intertwines]

def inverse (s : NativeSourceComparison I) : NativeSourceComparison I where
  family := s.family.symm
  gauge := s.gauge.symm
  field := s.field.symm
  cell := fun i => (s.cell (s.family.symm i)).symm
  local_readback := by
    intro x i spin
    have h := s.local_readback (s.field.symm x) (s.family.symm i) spin
    simp only [LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    apply (s.cell (s.family.symm i)).injective
    simpa only [LinearEquiv.apply_symm_apply] using h.symm
  intertwines := by
    intro g x
    apply s.field.injective
    rw [s.intertwines]
    simp

/-- Literally conjugate the original whole-field map by the accepted722 chart. -/
def portMap (s : NativeSourceComparison I) (x : I × Fin 2 → CellPorts) :
    I × Fin 2 → CellPorts := ports (s.field (assemble x))

def portInverse (s : NativeSourceComparison I) (x : I × Fin 2 → CellPorts) :
    I × Fin 2 → CellPorts := ports (s.field.symm (assemble x))

theorem port_inverse_map (s : NativeSourceComparison I) (x : I × Fin 2 → CellPorts) :
    s.portInverse (s.portMap x) = x := by
  simp [portInverse, portMap, assemble_ports, ports_assemble]

theorem port_map_inverse (s : NativeSourceComparison I) (x : I × Fin 2 → CellPorts) :
    s.portMap (s.portInverse x) = x := by
  simp [portInverse, portMap, assemble_ports, ports_assemble]

def portEquiv (s : NativeSourceComparison I) :
    (I × Fin 2 → CellPorts) ≃ (I × Fin 2 → CellPorts) where
  toFun := s.portMap
  invFun := s.portInverse
  left_inv := s.port_inverse_map
  right_inv := s.port_map_inverse

def cellPortMap (s : NativeSourceComparison I) (i : I) (x : CellPorts) : CellPorts :=
  splitCell (s.cell i (mergeCell x))

def cellPortInverse (s : NativeSourceComparison I) (i : I) (x : CellPorts) : CellPorts :=
  splitCell ((s.cell i).symm (mergeCell x))

theorem cell_port_inverse_map (s : NativeSourceComparison I) (i : I) (x : CellPorts) :
    s.cellPortInverse i (s.cellPortMap i x) = x := by
  simp [cellPortInverse, cellPortMap, merge_split_cell, split_merge_cell]

theorem cell_port_map_inverse (s : NativeSourceComparison I) (i : I) (x : CellPorts) :
    s.cellPortMap i (s.cellPortInverse i x) = x := by
  simp [cellPortInverse, cellPortMap, merge_split_cell, split_merge_cell]

def cellPortEquiv (s : NativeSourceComparison I) (i : I) : CellPorts ≃ CellPorts where
  toFun := s.cellPortMap i
  invFun := s.cellPortInverse i
  left_inv := s.cell_port_inverse_map i
  right_inv := s.cell_port_map_inverse i

/-- The derived port comparison is the restriction of the SAME full field map. -/
theorem whole_field_port_square (s : NativeSourceComparison I) (x : ActualFieldTuple I) :
    s.portMap (ports x) = ports (s.field x) := by
  simp only [portMap, assemble_ports]

theorem positioned_cell_port_square (s : NativeSourceComparison I)
    (x : ActualFieldTuple I) (i : I) (spin : Fin 2) :
    s.portMap (ports x) (s.family i, spin) = s.cellPortMap i (ports x (i, spin)) := by
  rw [whole_field_port_square]
  change splitCell (fieldAt (s.field x) (s.family i) spin) =
    splitCell (s.cell i (mergeCell (splitCell (fieldAt x i spin))))
  rw [s.local_readback, merge_split_cell]

theorem native_action_square (s : NativeSourceComparison I) (g : SMGroup)
    (x : I × Fin 2 → CellPorts) :
    s.portMap (portAction g x) = portAction (s.gauge g) (s.portMap x) := by
  simp only [portMap, portAction, assemble_ports]
  rw [s.intertwines]

theorem port_identity (x : I × Fin 2 → CellPorts) :
    (identity (I := I)).portMap x = x := by
  simpa only [portMap, identity, LinearEquiv.refl_apply] using ports_assemble x

theorem port_composition (s t : NativeSourceComparison I) (x : I × Fin 2 → CellPorts) :
    (s.comp t).portMap x = t.portMap (s.portMap x) := by
  simp [portMap, comp, assemble_ports]

theorem port_inverse_is_source_inverse (s : NativeSourceComparison I)
    (x : I × Fin 2 → CellPorts) : (s.inverse).portMap x = s.portInverse x := rfl

/-- A nontrivial source automorphism is not collapsed to an observation equality. -/
theorem source_nonidentity_survives (s : NativeSourceComparison I)
    (x : ActualFieldTuple I) (hx : s.field x ≠ x) :
    s.portMap (ports x) ≠ ports x := by
  rw [whole_field_port_square]
  exact fun h => hx ((complete_port_observation_reflects_field _ _).mp h)

/-- Transport the ORIGINAL role projector with the full field frame. The label
f remains fixed; no invariance of a fixed weak line is imposed. -/
def transportedRoleReader (s : NativeSourceComparison I) (i : I) (f : AASCKleinGordon.StructuralSM.ActualLawReception.MatterKind) :
    CellPorts → Operand f := fun x => selectOperand f (s.cellPortInverse i x)

theorem transported_role_square (s : NativeSourceComparison I) (i : I)
    (f : AASCKleinGordon.StructuralSM.ActualLawReception.MatterKind) (x : CellPorts) :
    s.transportedRoleReader i f (s.cellPortMap i x) = selectOperand f x := by
  unfold transportedRoleReader
  rw [cell_port_inverse_map]

theorem original_role_after_source_comparison (s : NativeSourceComparison I)
    (x : ActualFieldTuple I) (i : I) (spin : Fin 2) (f : AASCKleinGordon.StructuralSM.ActualLawReception.MatterKind) :
    s.transportedRoleReader i f (s.portMap (ports x) (s.family i, spin)) =
      selectOperand f (ports x (i, spin)) := by
  rw [positioned_cell_port_square, transported_role_square]

end NativeSourceComparison

namespace SourceBinding
open AASC.SMOriginalRootedChain AASC.SMOriginalOldNativeIncidence
open AASC.SMOriginalMarkedRoleIncidence AASC.SMOriginalCouplingQuotient
  AASC.SMOriginalCouplingBinding AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
  AASC.SMOriginalBridgeWitnessReduction AASC.SMOriginalNativeSourceBinding
  AASC.SMOriginalJointSourceBridge AASC.SMOriginalNeutralSourceInputs
  AASC.SMOriginalNeutralInventory AASC.SMOriginalNeutralCanonicalCore
  AASC.SMOriginalNeutralContextTransport AASC.SMOriginalNeutralReceipt
  AASC.SMOriginalNeutralField
open AASCKleinGordon.StructuralSM.ActualLawReception
  AASCKleinGordon.StructuralSM.LocalLaw

variable {U : Type} {D : U} {y : OriginalYD U D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  {m : SourceModules y} {red : ReductionData y b vs v assemble} {rs : ResidualSchema red}
  {src : SourceCandidate m red rs} {d : DeformationInput src}
  {o : OriginalOrderInput d} {a : OriginalBridgeInput o}
  {owner : y.a1.Presentation y.target} {entry : SourceEntry y owner}
  [Fintype I] [DecidableEq I] {z : EdgePhases I} {p : OriginalFamilyParameters}
  {formed : entry.CopyDomain I z p} {F : OldFixedTarget} {T H : Type}
  {marking : T ≃ I}
  (old : CompleteSource (a := a) (entry := entry) (z := z) (p := p) (formed := formed))
  (q : OriginalQuotientOutputs F T)
  (betaSource : OriginalBetaVertex old q marking H)
  {V₀ V₁ C₀ C₁ G₀ G₁ : Type}
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup C₀] [Module ℂ C₀] [AddCommGroup C₁] [Module ℂ C₁]
  [Group G₀] [Group G₁]

/-- ORIGINAL endpoint operations and their original coordinate-identification
receipts, fixed at rows.sourcePresentation and owner BEFORE a comparison.
The two independently retained readers are not defined using a comparison or
its inverse. Field/role equations identify actual original endpoint operations
with the accepted whole-source action and722/726 role extraction. Their source
authority is an explicit ORIGINAL hypothesis, not inferred from these types or
from A1Preserves. No new decoder from abstract A1Reading is introduced. -/
structure OriginalFieldEndpoints
    (rows : OriginalBetaPayload (a := a) (F := F) (T := T) (I := I) (y := y)) where
  sourcePresentation : y.a1.Presentation y.target
  source_endpoint : sourcePresentation = rows.sourcePresentation
  targetPresentation : y.a1.Presentation y.target
  target_endpoint : targetPresentation = owner
  sourceFieldChart : V₀ ≃ₗ[ℂ] ActualFieldTuple I
  targetFieldChart : V₁ ≃ₗ[ℂ] ActualFieldTuple I
  sourceGaugeChart : G₀ ≃* SMGroup
  targetGaugeChart : G₁ ≃* SMGroup
  sourceCellChart : I → C₀ ≃ₗ[ℂ] CellFields
  targetCellChart : I → C₁ ≃ₗ[ℂ] CellFields
  sourceAction : G₀ → V₀ → V₀
  targetAction : G₁ → V₁ → V₁
  sourceLocal : V₀ → I → Fin 2 → C₀
  targetLocal : V₁ → I → Fin 2 → C₁
  sourceRole : I → Fin 2 → (f : MatterKind) → V₀ → Operand f
  targetRole : I → Fin 2 → (f : MatterKind) → V₁ → Operand f
  source_action_chart : ∀ g x,
    sourceFieldChart (sourceAction g x) =
      old.native.representation (sourceGaugeChart g) (sourceFieldChart x)
  target_action_chart : ∀ g x,
    targetFieldChart (targetAction g x) =
      old.native.representation (targetGaugeChart g) (targetFieldChart x)
  source_local_chart : ∀ x i spin,
    fieldAt (sourceFieldChart x) i spin = sourceCellChart i (sourceLocal x i spin)
  target_local_chart : ∀ x i spin,
    fieldAt (targetFieldChart x) i spin = targetCellChart i (targetLocal x i spin)
  source_role_chart : ∀ i spin f x,
    sourceRole i spin f x = selectOperand f (ports (sourceFieldChart x) (i,spin))
  target_role_chart : ∀ i spin f x,
    targetRole i spin f x = selectOperand f (ports (targetFieldChart x) (i,spin))

variable {rows : OriginalBetaPayload (a := a) (F := F) (T := T) (I := I) (y := y)}
  (endpoints : OriginalFieldEndpoints (V₀ := V₀) (V₁ := V₁) (C₀ := C₀) (C₁ := C₁)
    (G₀ := G₀) (G₁ := G₁) old rows)

/-- Omitted primitive fields of the ACTUAL original source comparison at these
fixed endpoints. Its A1/query projection is retained with its original native
operation arguments/results. Raw field, gauge, local and role maps participate
in concrete ORIGINAL operation squares; no independent NativeSourceComparison
is an input. No Application/inducedBy token certifies origin, and no finished
richRcf morphism, target-reader definition, or Eq6 is received. -/
structure OriginalOperationComparison where
  originalPorts : OriginalSourceComparisonPorts old rows
  family : I ≃ I
  field : V₀ ≃ₗ[ℂ] V₁
  gauge : G₀ ≃* G₁
  cell : I → C₀ ≃ₗ[ℂ] C₁
  role : (i : I) → (f : MatterKind) → Operand f ≃ Operand f
  original_field_action : ∀ g x,
    field (endpoints.sourceAction g x) = endpoints.targetAction (gauge g) (field x)
  original_local_readback : ∀ x i spin,
    endpoints.targetLocal (field x) (family i) spin =
      cell i (endpoints.sourceLocal x i spin)
  original_role_readback : ∀ x i spin f,
    endpoints.targetRole (family i) spin f (field x) =
      role i f (endpoints.sourceRole i spin f x)
  original_root : family rows.nativeFamily = rows.nativeFamily

variable (comparison : OriginalOperationComparison old endpoints)

/-- Source chart inverse, actual ORIGINAL operation, fixed target chart. -/
def normalizedField : ActualFieldTuple I ≃ₗ[ℂ] ActualFieldTuple I :=
  endpoints.sourceFieldChart.symm.trans
    (comparison.field.trans endpoints.targetFieldChart)

def normalizedGauge : SMGroup ≃* SMGroup :=
  endpoints.sourceGaugeChart.symm.trans
    (comparison.gauge.trans endpoints.targetGaugeChart)

def normalizedCell (i : I) : CellFields ≃ₗ[ℂ] CellFields :=
  (endpoints.sourceCellChart i).symm.trans
    ((comparison.cell i).trans (endpoints.targetCellChart (comparison.family i)))

theorem original_field_graph_readback (x : V₀) :
    normalizedField old endpoints comparison (endpoints.sourceFieldChart x) =
      endpoints.targetFieldChart (comparison.field x) := by
  simp [normalizedField]

theorem original_gauge_graph_readback (g : G₀) :
    normalizedGauge old endpoints comparison (endpoints.sourceGaugeChart g) =
      endpoints.targetGaugeChart (comparison.gauge g) := by
  simp [normalizedGauge]

theorem original_cell_graph_readback (i : I) (x : C₀) :
    normalizedCell old endpoints comparison i (endpoints.sourceCellChart i x) =
      endpoints.targetCellChart (comparison.family i) (comparison.cell i x) := by
  simp [normalizedCell]

/-- Construct all native maps from that SAME actual comparison and the fixed
endpoint receipts. No separately supplied native intertwiner can be substituted. -/
def nativeComparison : NativeSourceComparison I where
  family := comparison.family
  gauge := normalizedGauge old endpoints comparison
  field := normalizedField old endpoints comparison
  cell := normalizedCell old endpoints comparison
  local_readback := by
    intro x i spin
    let raw := endpoints.sourceFieldChart.symm x
    have hs : endpoints.sourceFieldChart raw = x := endpoints.sourceFieldChart.apply_symm_apply x
    rw [← hs, original_field_graph_readback]
    rw [endpoints.target_local_chart, comparison.original_local_readback]
    rw [endpoints.source_local_chart]
    exact (original_cell_graph_readback old endpoints comparison i _).symm
  intertwines := by
    intro g x
    let raw := endpoints.sourceFieldChart.symm x
    let rg := endpoints.sourceGaugeChart.symm g
    have hs : endpoints.sourceFieldChart raw = x := endpoints.sourceFieldChart.apply_symm_apply x
    have hg : endpoints.sourceGaugeChart rg = g := endpoints.sourceGaugeChart.apply_symm_apply g
    change normalizedField old endpoints comparison (old.native.representation g x) =
      old.native.representation (normalizedGauge old endpoints comparison g)
        (normalizedField old endpoints comparison x)
    rw [← hs, ← hg, ← endpoints.source_action_chart]
    rw [original_field_graph_readback, comparison.original_field_action]
    rw [endpoints.target_action_chart, original_gauge_graph_readback,
      original_field_graph_readback]

/-- Independently retained original readers expressed in their fixed charts. -/
def sourceEndpointReader (i : I) (spin : Fin 2) (f : MatterKind)
    (x : I × Fin 2 → CellPorts) : Operand f :=
  endpoints.sourceRole i spin f (endpoints.sourceFieldChart.symm (AASC.SMOriginalPolynomialRoles.assemble x))

def targetEndpointReader (i : I) (spin : Fin 2) (f : MatterKind)
    (x : I × Fin 2 → CellPorts) : Operand f :=
  endpoints.targetRole i spin f (endpoints.targetFieldChart.symm (AASC.SMOriginalPolynomialRoles.assemble x))

theorem source_endpoint_reader_is_original (i : I) (spin : Fin 2) (f : MatterKind)
    (x : ActualFieldTuple I) :
    sourceEndpointReader old endpoints i spin f (ports x) =
      selectOperand f (ports x (i,spin)) := by
  simp only [sourceEndpointReader, assemble_ports, endpoints.source_role_chart,
    LinearEquiv.apply_symm_apply]

theorem target_endpoint_reader_is_original (i : I) (spin : Fin 2) (f : MatterKind)
    (x : ActualFieldTuple I) :
    targetEndpointReader old endpoints i spin f (ports x) =
      selectOperand f (ports x (i,spin)) := by
  simp only [targetEndpointReader, assemble_ports, endpoints.target_role_chart,
    LinearEquiv.apply_symm_apply]

/-- The actual target reader is not chosen by inverse cancellation. This square
comes from the original endpoint role-operation law and retains E_role. -/
theorem original_endpoint_role_square (x : ActualFieldTuple I)
    (i : I) (spin : Fin 2) (f : MatterKind) :
    targetEndpointReader old endpoints (comparison.family i) spin f
      ((nativeComparison old endpoints comparison).portMap (ports x)) =
        comparison.role i f (sourceEndpointReader old endpoints i spin f (ports x)) := by
  rw [NativeSourceComparison.whole_field_port_square]
  simp only [targetEndpointReader, sourceEndpointReader, assemble_ports]
  change endpoints.targetRole (comparison.family i) spin f
      (endpoints.targetFieldChart.symm (normalizedField old endpoints comparison x)) = _
  have hfield : endpoints.targetFieldChart.symm (normalizedField old endpoints comparison x) =
      comparison.field (endpoints.sourceFieldChart.symm x) := by
    simp [normalizedField]
  rw [hfield]
  exact comparison.original_role_readback _ i spin f

/-- Literal ORIGINAL source action and readers identify with726 current
operations at its selected current root; this uses a pre-existing reader. -/
theorem target_reader_is_current_operand (e : Positioned T F.kind)
    (x : ActualFieldTuple I) (spin : Fin 2) :
    targetEndpointReader old endpoints (marking e.1) spin F.kind (ports x) =
      operand (currentRestriction old marking e) x spin :=
  target_endpoint_reader_is_original old endpoints _ _ _ x

/-- The actual original inverse at the same raw endpoints, in the fixed charts. -/
theorem normalized_inverse_graph (x : ActualFieldTuple I) :
    (normalizedField old endpoints comparison).symm x =
      endpoints.sourceFieldChart (comparison.field.symm (endpoints.targetFieldChart.symm x)) := by
  exact Eq.refl ((normalizedField old endpoints comparison).symm x)

/-- Retain the exact actual beta invocation, with its endpoint data fixed before
receiving that invocation's original comparison. No independently inserted
native maps remain in this lift. -/
structure OriginalFieldLift where
  endpointData : (slot : F.ResponseSlot) →
    OriginalFieldEndpoints (V₀ := V₀) (V₁ := V₁) (C₀ := C₀) (C₁ := C₁)
      (G₀ := G₀) (G₁ := G₁) old (betaPayload old q betaSource slot)
  actualComparison : (slot : F.ResponseSlot) →
    OriginalOperationComparison old (endpointData slot)
  original_port_projection : ∀ slot,
    (actualComparison slot).originalPorts = betaComparison old q betaSource slot

variable (lift : OriginalFieldLift (V₀ := V₀) (V₁ := V₁) (C₀ := C₀) (C₁ := C₁)
  (G₀ := G₀) (G₁ := G₁) old q betaSource)

def chainFields (e : Positioned T F.kind) : NativeSourceComparison I :=
  nativeComparison old (lift.endpointData (chi q (eta q e)))
    (lift.actualComparison (chi q (eta q e)))

theorem same_original_source_ports (e : Positioned T F.kind) :
    (lift.actualComparison (chi q (eta q e))).originalPorts = chainComparison old q betaSource e :=
  lift.original_port_projection _

theorem chain_fields_preserve_root (e : Positioned T F.kind) :
    (chainFields old q betaSource lift e).family (marking e.1) = marking e.1 := by
  have family := congrArg Prod.snd (chain_native_argument old q betaSource e)
  change (chainRecord old q betaSource e).nativeFamily = marking e.1 at family
  have square := (lift.actualComparison (chi q (eta q e))).original_root
  change (chainFields old q betaSource lift e).family
      (chainRecord old q betaSource e).nativeFamily =
    (chainRecord old q betaSource e).nativeFamily at square
  rw [family] at square
  exact square

/-- Original role carrier transport survives; no forced E_role=identity. -/
theorem chain_original_role_square (e : Positioned T F.kind)
    (x : ActualFieldTuple I) (spin : Fin 2) :
    let ep := lift.endpointData (chi q (eta q e))
    let c := lift.actualComparison (chi q (eta q e))
    targetEndpointReader old ep (marking e.1) spin F.kind
      ((chainFields old q betaSource lift e).portMap (ports x)) =
        c.role (marking e.1) F.kind
          (sourceEndpointReader old ep (marking e.1) spin F.kind (ports x)) := by
  dsimp only
  have square := original_endpoint_role_square old
    (lift.endpointData (chi q (eta q e))) (lift.actualComparison (chi q (eta q e)))
    x (marking e.1) spin F.kind
  change targetEndpointReader old _ ((chainFields old q betaSource lift e).family (marking e.1))
    spin F.kind ((chainFields old q betaSource lift e).portMap (ports x)) = _ at square
  rw [chain_fields_preserve_root old q betaSource lift e] at square
  exact square

end SourceBinding
end AASC.SMOriginalSourceFieldComparison
