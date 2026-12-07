import SSMOriginalRawBridgeLeg228

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalTetrahedralFormation229

open AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.AnonymousNeutral
open AASC.SMA5 AASC.SMOriginalNeutralSourceInputs
open AASC.SMOriginalNeutralMixedHistory

variable {J : Type} (raw : ComparisonCochain J PhaseAdditive)
variable {U : Type} {D : U} {y : OriginalYD U D} {owner : y.a1.Presentation y.target}

private def liveFace (i j k : J) (h : raw.doubled.triangle i j k ≠ 0) :
    MinimalArchitecture raw :=
  ⟨{i,j,k}, (raw.minimalReversalSupport_iff_doubled _).mpr
    ((raw.doubled.minimalLiveSupport_iff_triangle _).mpr ⟨i,j,k,h,rfl⟩)⟩

private theorem tetrahedralLiveSide (i j k t : J) (live : raw.doubled.triangle i j k ≠ 0) :
    ∃ u v : J, ((u = j ∧ v = k) ∨ (u = i ∧ v = k) ∨ (u = i ∧ v = j)) ∧
      raw.doubled.triangle t u v ≠ 0 := by
  classical
  by_cases h₁ : raw.doubled.triangle t j k = 0
  · by_cases h₂ : raw.doubled.triangle t i k = 0
    · by_cases h₃ : raw.doubled.triangle t i j = 0
      · exact False.elim (live (by
          rw [raw.doubled.tetrahedral_identity i j k t, h₁, h₂, h₃]
          simp))
      · exact ⟨i,j,Or.inr (Or.inr ⟨rfl,rfl⟩),h₃⟩
    · exact ⟨i,k,Or.inr (Or.inl ⟨rfl,rfl⟩),h₂⟩
  · exact ⟨j,k,Or.inl ⟨rfl,rfl⟩,h₁⟩

/-- The phases on a shared oriented edge are literal restrictions of the
same ambient comparison, including the order of its endpoints. -/
theorem shared_face_phase_readback (first second : MinimalArchitecture raw)
    (i j : Support first) (i' j' : Support second)
    (left : i.val = i'.val) (right : j.val = j'.val) :
    (sourcePhases first).value i j = (sourcePhases second).value i' j' := by
  change ((Additive.toMul (raw.value i.val j.val) : unitary ℂ) : ℂ) =
    ((Additive.toMul (raw.value i'.val j'.val) : unitary ℂ) : ℂ)
  rw [left, right]

/-- A live face and one of the other faces cover exactly the given four
vertices. Both copies and their receipts come from one original source entry. -/
theorem original_licensed_tetrahedral_cover
    (entry : SourceEntry y owner) (p : OriginalFamilyParameters)
    (E : ℝ) (positive : 0 < E) (i j k t : J) (live : raw.doubled.triangle i j k ≠ 0)
    (fourth : t ∉ ({i,j,k} : Set J)) :
    ∃ u v : J, u ≠ v ∧ u ∈ ({i,j,k} : Set J) ∧ v ∈ ({i,j,k} : Set J) ∧
    ∃ first second : MinimalArchitecture raw,
      first.val = ({i,j,k} : Set J) ∧ second.val = ({t,u,v} : Set J) ∧
      t ∉ first.val ∧ first.val ∪ second.val = ({t,i,j,k} : Set J) ∧
      (∃ u₁ v₁ : Support first, ∃ u₂ v₂ : Support second,
        u₁.val = u ∧ v₁.val = v ∧ u₂.val = u ∧ v₂.val = v ∧
        (sourcePhases first).value u₁ v₁ = (sourcePhases second).value u₂ v₂ ∧
        (sourcePhases first).value v₁ u₁ = (sourcePhases second).value v₂ u₂) ∧
      Nonempty (Receipt entry (sourcePhases first) p (sourceFormation entry first p) E) ∧
      Nonempty (Receipt entry (sourcePhases second) p (sourceFormation entry second p) E) := by
  classical
  obtain ⟨u,v,side,sideLive⟩ := tetrahedralLiveSide raw i j k t live
  have distinct : u ≠ v := (raw.doubled.live_triangle_distinct t u v sideLive).2.1
  have memU : u ∈ ({i,j,k} : Set J) := by rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have memV : v ∈ ({i,j,k} : Set J) := by rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  let first := liveFace raw i j k live
  let second := liveFace raw t u v sideLive
  refine ⟨u,v,distinct,memU,memV,first,second,rfl,rfl,fourth,?_,?_,
    ⟨sourceReceipt entry first p E positive (.base .empty)⟩,
    ⟨sourceReceipt entry second p E positive (.base .empty)⟩⟩
  · change ({i,j,k} : Set J) ∪ {t,u,v} = {t,i,j,k}
    rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      ext x <;> simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto
  · let u₁ : Support first := ⟨u,memU⟩
    let v₁ : Support first := ⟨v,memV⟩
    let u₂ : Support second := ⟨u,by change u ∈ ({t,u,v} : Set J); simp⟩
    let v₂ : Support second := ⟨v,by change v ∈ ({t,u,v} : Set J); simp⟩
    exact ⟨u₁,v₁,u₂,v₂,rfl,rfl,rfl,rfl,
      shared_face_phase_readback raw first second u₁ v₁ u₂ v₂ rfl rfl,
      shared_face_phase_readback raw first second v₁ u₁ v₂ u₂ rfl rfl⟩

end AASC.SMOriginalTetrahedralFormation229


#check AASC.SMOriginalTetrahedralFormation229.shared_face_phase_readback
#print axioms AASC.SMOriginalTetrahedralFormation229.shared_face_phase_readback
#check AASC.SMOriginalTetrahedralFormation229.original_licensed_tetrahedral_cover
#print axioms AASC.SMOriginalTetrahedralFormation229.original_licensed_tetrahedral_cover
