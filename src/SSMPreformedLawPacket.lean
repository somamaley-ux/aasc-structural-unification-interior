import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! CSP-S 11.4--11.5: actual-image no-repair factorization and finite deletion
packets. These lemmas create no source admission or positive law witness; their
concrete charged-polynomial instance is supplied separately. -/

noncomputable section
namespace AASCKleinGordon.StructuralSM.PreformedLaw

open Classical
variable {X V D ι : Type*}

def KernelIncluded (d : X → D) (response : X → V) : Prop :=
  ∀ x y, d x = d y → response x = response y

def imageFactor (d : X → D) (response : X → V)
    (_h : KernelIncluded d response) (z : Set.range d) : V :=
  response (Classical.choose z.property)

theorem imageFactor_square (d : X → D) (response : X → V)
    (h : KernelIncluded d response) (x : X) :
    imageFactor d response h ⟨d x, Set.mem_range_self x⟩ = response x :=
  h _ x (Classical.choose_spec (Set.mem_range_self x))

theorem image_factorization_iff (d : X → D) (response : X → V) :
    (∃ F : Set.range d → V, ∀ x, F ⟨d x, Set.mem_range_self x⟩ = response x) ↔
      KernelIncluded d response := by
  constructor
  · rintro ⟨F, hF⟩ x y hd
    calc
      response x = F ⟨d x, Set.mem_range_self x⟩ := (hF x).symm
      _ = F ⟨d y, Set.mem_range_self y⟩ := congrArg F (Subtype.ext hd)
      _ = response y := hF y
  · intro h
    exact ⟨imageFactor d response h, imageFactor_square d response h⟩

theorem image_factor_unique (d : X → D) (response : X → V)
    (h : KernelIncluded d response) (F : Set.range d → V)
    (hF : ∀ x, F ⟨d x, Set.mem_range_self x⟩ = response x) :
    F = imageFactor d response h := by
  funext z
  rcases z with ⟨value, x, rfl⟩
  rw [hF, imageFactor_square]

theorem failed_kernel_iff_actual_pair (d : X → D) (response : X → V) :
    ¬ KernelIncluded d response ↔
      ∃ x y, d x = d y ∧ response x ≠ response y := by
  unfold KernelIncluded
  push_neg
  rfl

def Determines (response : X → V) (field : ι → X → D) (kept : Finset ι) : Prop :=
  ∀ x y, (∀ i ∈ kept, field i x = field i y) → response x = response y

def retainedData (field : ι → X → D) (kept : Finset ι) (x : X) :
    {i // i ∈ kept} → D := fun i => field i.val x

theorem determines_iff_kernel (response : X → V) (field : ι → X → D)
    (kept : Finset ι) :
    Determines response field kept ↔ KernelIncluded (retainedData field kept) response := by
  constructor
  · intro h x y heq
    apply h x y
    intro i hi
    exact congrFun heq ⟨i, hi⟩
  · intro h x y heq
    apply h x y
    funext i
    exact heq i.val i.property

theorem deletion_failure_actual_pair (response : X → V) (field : ι → X → D)
    (kept : Finset ι) :
    ¬ Determines response field kept ↔
      ∃ x y, (∀ i ∈ kept, field i x = field i y) ∧ response x ≠ response y := by
  unfold Determines
  push_neg
  rfl

/-- Existence is for a finite indexed field family on the same actual domain.
It does not assert that every inclusion-minimal packet has equal cardinality. -/
theorem exists_finite_deletion_minimal_packet [Fintype ι]
    (response : X → V) (field : ι → X → D)
    (full : Determines response field Finset.univ) :
    ∃ kept : Finset ι, Determines response field kept ∧
      ∀ smaller : Finset ι, smaller ⊂ kept → ¬ Determines response field smaller := by
  let candidates := Finset.univ.powerset.filter (Determines response field)
  have hfull : Finset.univ ∈ candidates := by simp [candidates, full]
  obtain ⟨kept, hk, hmin⟩ := candidates.exists_min_image Finset.card ⟨_, hfull⟩
  refine ⟨kept, (Finset.mem_filter.mp hk).2, ?_⟩
  intro smaller hss hdet
  have hm : smaller ∈ candidates := by simp [candidates, hdet]
  exact (Nat.not_lt_of_ge (hmin smaller hm)) (Finset.card_lt_card hss)

theorem minimal_packet_each_retained_field_separates [DecidableEq ι]
    (response : X → V) (field : ι → X → D) (kept : Finset ι)
    (hminimal : ∀ smaller : Finset ι, smaller ⊂ kept → ¬ Determines response field smaller)
    (i : ι) (hi : i ∈ kept) :
    ∃ x y, (∀ j ∈ kept.erase i, field j x = field j y) ∧ response x ≠ response y :=
  (deletion_failure_actual_pair response field _).mp
    (hminimal _ (Finset.erase_ssubset hi))

end AASCKleinGordon.StructuralSM.PreformedLaw
