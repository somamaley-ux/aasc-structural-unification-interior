import SSMGenerationLinkedNeutralBasis
import SSMGenerationIntrinsicOccupation

/-! Anonymous minimal comparison architectures BEFORE a native root inventory.
Every minimal architecture retains its entire three-position carrier, without
choosing a support or quotienting its vertices. The native neutral projection
map is then constructed from the actual simple charged-LEPTON response C.
Full original P0 admission is not inferred from this matrix receiving step. -/

noncomputable section
namespace AASCKleinGordon.StructuralSM.AnonymousNeutral

open GenerationPacket Matrix Classical
open scoped BigOperators
variable {J B : Type*} [AddCommGroup B]

def MinimalArchitecture (a : ComparisonCochain J B) := {S : Set J // a.MinimalReversalSupport S}

def RootCarrier {a : ComparisonCochain J B} (model : MinimalArchitecture a) : Type _ := model.val

instance rootCarrierFintype {a : ComparisonCochain J B} (model : MinimalArchitecture a) :
    Fintype (RootCarrier model) := (a.minimalReversalSupport_finite model.val model.property).fintype

instance rootCarrierDecidableEq {a : ComparisonCochain J B} (model : MinimalArchitecture a) :
    DecidableEq (RootCarrier model) := Classical.decEq _

theorem rootCarrier_card {a : ComparisonCochain J B} (model : MinimalArchitecture a) :
    Fintype.card (RootCarrier model) = 3 := by
  letI : Fintype model.val := rootCarrierFintype model
  change @Fintype.card model.val (rootCarrierFintype model) = 3
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact a.minimalReversalSupport_ncard model.val model.property

theorem architecture_exists_of_live (a : ComparisonCochain J B)
    (h : ¬ a.doubled.IsGradient) : Nonempty (MinimalArchitecture a) := by
  have ht : ∃ i j k, a.doubled.triangle i j k ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact h ((a.doubled.isGradient_iff_triangles_zero).mpr hn)
  obtain ⟨i,j,k,ht⟩ := ht
  exact ⟨⟨{i,j,k}, (a.minimalReversalSupport_iff_doubled _).mpr
    ((a.doubled.minimalLiveSupport_iff_triangle _).mpr ⟨i,j,k,ht,rfl⟩)⟩⟩

/-- Connectedness is of whole BARE architectures. This is not an equivalence
of their possibly different fixed physical phase/parameter records. -/
theorem all_bare_architectures_isomorphic {a : ComparisonCochain J B}
    (left right : MinimalArchitecture a) : Nonempty (RootCarrier left ≃ RootCarrier right) :=
  ⟨Fintype.equivOfCardEq ((rootCarrier_card left).trans (rootCarrier_card right).symm)⟩

def restrictedComparison {a : ComparisonCochain J B} (model : MinimalArchitecture a) :
    ComparisonCochain (RootCarrier model) B where
  value i j := a.value i.val j.val
  diagonal i := a.diagonal i.val
  reverse i j := a.reverse i.val j.val

theorem restrictedComparison_live {a : ComparisonCochain J B} (model : MinimalArchitecture a) :
    ¬ (restrictedComparison model).doubled.IsGradient := by
  obtain ⟨i,hi,j,hj,k,hk,hlive⟩ := model.property.1
  intro hgrad
  have hz := ((restrictedComparison model).doubled.gradient_triangles_zero hgrad)
    ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
  exact ((a.triangle_reversal_iff_double_nonzero i j k).mp hlive) hz

section ActualNeutralInventory

variable {a : ComparisonCochain J PhaseAdditive}

def originalPhases (model : MinimalArchitecture a) : EdgePhases (RootCarrier model) :=
  cochainPhases (restrictedComparison model)

/-- Target-indexed native endpoint: different actual phase/parameter packets
are never pooled into one inventory by this construction. A weak-source license
is an additional source-reception theorem, not a field assumed here. -/
structure NativeNeutralRoot (model : MinimalArchitecture a) (p : OriginalFamilyParameters) where
  endpoint : LeptonEndpoint (RootCarrier model)

def nativeRootEquiv (model : MinimalArchitecture a) (p : OriginalFamilyParameters) :
    RootCarrier model ≃ NativeNeutralRoot model p :=
  leptonEndpointEquiv.trans
    { toFun := fun endpoint => ⟨endpoint⟩
      invFun := fun root => root.endpoint
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance nativeRootFintype (model : MinimalArchitecture a) (p : OriginalFamilyParameters) :
    Fintype (NativeNeutralRoot model p) := Fintype.ofEquiv _ (nativeRootEquiv model p)

theorem nativeRoot_card (model : MinimalArchitecture a) (p : OriginalFamilyParameters) :
    Fintype.card (NativeNeutralRoot model p) = 3 :=
  (Fintype.card_congr (nativeRootEquiv model p)).symm.trans (rootCarrier_card model)

@[simp] theorem nativeRoot_projector (model : MinimalArchitecture a)
    (p : OriginalFamilyParameters) (i : RootCarrier model) :
    (nativeRootEquiv model p i).endpoint.projector = lineProjector i := rfl

theorem native_inventory_exact (model : MinimalArchitecture a) (p : OriginalFamilyParameters)
    (P : Matrix (RootCarrier model) (RootCarrier model) ℂ)
    (hP : IntrinsicRoot leptonResponse P) :
    ∃! i, (nativeRootEquiv model p i).endpoint.projector = P := by
  obtain ⟨i,hi⟩ := (intrinsicRoot_diagonal_iff
    (fun i : RootCarrier model => (leptonEigenvalue i : ℂ))
    (fun _ _ h => leptonEigenvalue_injective (Complex.ofReal_injective h)) P).mp hP
  refine ⟨i, hi.symm, ?_⟩
  intro j hj
  apply lineProjector_injective
  exact hj.trans hi

theorem native_inventory_orthogonal (model : MinimalArchitecture a)
    (p : OriginalFamilyParameters) {i j : RootCarrier model} (h : i ≠ j) :
    (nativeRootEquiv model p i).endpoint.projector *
      (nativeRootEquiv model p j).endpoint.projector = 0 :=
  lineProjector_orthogonal h

theorem native_inventory_complete (model : MinimalArchitecture a) (p : OriginalFamilyParameters) :
    (∑ i : RootCarrier model, (nativeRootEquiv model p i).endpoint.projector) = 1 :=
  lineProjector_complete

theorem native_root_card_derived (model : MinimalArchitecture a) (p : OriginalFamilyParameters) :
    Fintype.card (RootCarrier model) = 3 ∧ Nonempty (RootCarrier model ≃ NativeNeutralRoot model p) :=
  ⟨rootCarrier_card model, ⟨nativeRootEquiv model p⟩⟩

def comparisonOnNativeRoots (model : MinimalArchitecture a) (p : OriginalFamilyParameters) :
    ComparisonCochain (NativeNeutralRoot model p) PhaseAdditive :=
  ComparisonCochain.reindex (nativeRootEquiv model p).symm (restrictedComparison model)

theorem original_triangle_retained_on_neutral_roots (model : MinimalArchitecture a)
    (p : OriginalFamilyParameters) (i j k : RootCarrier model) :
    (comparisonOnNativeRoots model p).triangle (nativeRootEquiv model p i)
      (nativeRootEquiv model p j) (nativeRootEquiv model p k) = a.triangle i.val j.val k.val := by
  simp [comparisonOnNativeRoots, ComparisonCochain.reindex, ComparisonCochain.triangle,
    restrictedComparison]

theorem same_packet_simultaneous_neutral_participation (model : MinimalArchitecture a)
    (p : OriginalFamilyParameters) (E : ℝ) (hE : 0 < E) :
    ∃ L : ℝ, 0 < L ∧ ∀ i j : RootCarrier model, i ≠ j →
      0 < neutralTransferProbability (boundaryTime p.massScale L E) i j :=
  neutralBoundary_positive_transfer p.massScale E p.massScale_pos hE

theorem same_packet_neutral_readout (model : MinimalArchitecture a)
    (p : OriginalFamilyParameters) (L E : ℝ) (i j : RootCarrier model) :
    ((nativeRootEquiv model p j).endpoint.projector *
      neutralMassSourceFlow (neutralMajoranaMass p.massScale) L E *
      (nativeRootEquiv model p i).endpoint.projector *
      star (neutralMassSourceFlow (neutralMajoranaMass p.massScale) L E)).trace =
        (neutralTransferProbability (boundaryTime p.massScale L E) i j : ℂ) := by
  rw [neutralMassSourceFlow_original]
  exact neutralTransferProbability_readout _ i j

end ActualNeutralInventory
end AASCKleinGordon.StructuralSM.AnonymousNeutral
