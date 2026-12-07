import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! Complete direct-comparison algebra, before any root count or source occupation.
This implements only the algebraic slice of Generation Cardinality §§3–5.
No gauge, bridge, Kernel licensing or physical source existence follows merely
from this cochain calculation. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM

universe u v
variable {I : Type u} {B : Type v} [AddCommGroup B]

structure ComparisonCochain (I : Type u) (B : Type v) [AddCommGroup B] where
  value : I → I → B
  diagonal : ∀ i, value i i = 0
  reverse : ∀ i j, value i j = -value j i

namespace ComparisonCochain

def triangle (a : ComparisonCochain I B) (i j k : I) : B :=
  a.value i j + a.value j k + a.value k i

def gradient (p : I → B) : ComparisonCochain I B where
  value i j := p j - p i
  diagonal i := sub_self _
  reverse i j := by simp

def IsGradient (a : ComparisonCochain I B) : Prop :=
  ∃ p : I → B, ∀ i j, a.value i j = p j-p i

@[simp] theorem triangle_repeat_left (a : ComparisonCochain I B) (i k : I) :
    a.triangle i i k = 0 := by
  simp only [triangle,a.diagonal,zero_add]
  rw [a.reverse k i];exact add_neg_cancel _

@[simp] theorem triangle_repeat_middle (a : ComparisonCochain I B) (i j : I) :
    a.triangle i j j = 0 := by
  simp only [triangle,a.diagonal,add_zero]
  rw [a.reverse j i];exact add_neg_cancel _

@[simp] theorem triangle_repeat_right (a : ComparisonCochain I B) (i j : I) :
    a.triangle i j i = 0 := by
  simp only [triangle,a.diagonal,add_zero]
  rw [a.reverse j i];exact add_neg_cancel _

theorem triangle_cyclic (a : ComparisonCochain I B) (i j k : I) :
    a.triangle i j k = a.triangle j k i := by unfold triangle;abel

theorem triangle_reverse (a : ComparisonCochain I B) (i j k : I) :
    a.triangle i k j = -a.triangle i j k := by
  unfold triangle
  rw [a.reverse i k,a.reverse k j,a.reverse j i]
  abel

theorem tetrahedral_identity (a : ComparisonCochain I B) (i j k v : I) :
    a.triangle i j k = a.triangle v j k - a.triangle v i k + a.triangle v i j := by
  unfold triangle
  rw [a.reverse j v,a.reverse k v,a.reverse k i]
  abel

theorem gradient_triangles_zero (a : ComparisonCochain I B) (h : a.IsGradient) :
    ∀ i j k, a.triangle i j k = 0 := by
  obtain ⟨p,hp⟩ := h
  intro i j k
  simp only [triangle,hp]
  abel

theorem isGradient_iff_triangles_zero (a : ComparisonCochain I B) :
    a.IsGradient ↔ ∀ i j k, a.triangle i j k = 0 := by
  constructor
  · exact a.gradient_triangles_zero
  · intro h
    classical
    by_cases hi : Nonempty I
    · let o : I := Classical.choice hi
      refine ⟨fun i => a.value o i,?_⟩
      intro i j
      have hz := h o i j
      unfold triangle at hz
      rw [a.reverse j o] at hz
      apply eq_sub_iff_add_eq.mpr
      calc
        a.value i j+a.value o i = a.value o i+a.value i j := add_comm _ _
        _ = a.value o j := eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hz)
    · refine ⟨fun i => False.elim (hi ⟨i⟩),?_⟩
      intro i;exact False.elim (hi ⟨i⟩)

def gaugeShift (a : ComparisonCochain I B) (p : I → B) : ComparisonCochain I B where
  value i j := a.value i j+(p j-p i)
  diagonal i := by simp [a.diagonal]
  reverse i j := by rw [a.reverse i j];abel

theorem gaugeShift_triangle (a : ComparisonCochain I B) (p : I → B) (i j k : I) :
    (a.gaugeShift p).triangle i j k = a.triangle i j k := by
  unfold triangle gaugeShift;dsimp;abel

def GaugeEquivalent (a b : ComparisonCochain I B) : Prop :=
  ∃ p : I → B, ∀ i j, b.value i j=a.value i j+(p j-p i)

theorem gaugeEquivalent_iff_triangles_equal (a b : ComparisonCochain I B) :
    a.GaugeEquivalent b ↔ ∀ i j k, a.triangle i j k=b.triangle i j k := by
  constructor
  · rintro ⟨p,hp⟩ i j k
    unfold triangle
    rw [hp i j,hp j k,hp k i]
    abel
  · intro h
    let d : ComparisonCochain I B := {
      value := fun i j => b.value i j-a.value i j
      diagonal := fun i => by simp [a.diagonal,b.diagonal]
      reverse := fun i j => by rw [a.reverse i j,b.reverse i j];abel }
    have hz : ∀ i j k, d.triangle i j k=0 := by
      intro i j k
      have ht := h i j k
      unfold triangle at ht ⊢
      change (b.value i j-a.value i j)+(b.value j k-a.value j k)+
        (b.value k i-a.value k i)=0
      calc
        _ = (b.value i j+b.value j k+b.value k i)-
            (a.value i j+a.value j k+a.value k i) := by abel
        _ = 0 := sub_eq_zero.mpr ht.symm
    obtain ⟨p,hp⟩ := d.isGradient_iff_triangles_zero.mpr hz
    refine ⟨p,?_⟩
    intro i j
    have hh := hp i j
    change b.value i j-a.value i j=p j-p i at hh
    exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)

def LiveSupport (a : ComparisonCochain I B) (S : Set I) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, a.triangle i j k ≠ 0

theorem live_triangle_distinct (a : ComparisonCochain I B) (i j k : I)
    (h : a.triangle i j k ≠ 0) : i≠j ∧ j≠k ∧ k≠i := by
  refine ⟨?_,?_,?_⟩
  · intro e;subst j;exact h (a.triangle_repeat_left i k)
  · intro e;subst k;exact h (a.triangle_repeat_middle i j)
  · intro e;subst k;exact h (a.triangle_repeat_right i j)

theorem liveSupport_mono (a : ComparisonCochain I B) {S T : Set I}
    (h : S⊆T) : a.LiveSupport S → a.LiveSupport T := by
  rintro ⟨i,hi,j,hj,k,hk,live⟩
  exact ⟨i,h hi,j,h hj,k,h hk,live⟩

theorem not_live_pair (a : ComparisonCochain I B) (i j : I) :
    ¬a.LiveSupport {i,j} := by
  rintro ⟨x,hx,y,hy,z,hz,live⟩
  obtain ⟨hxy,hyz,hzx⟩ := a.live_triangle_distinct x y z live
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy hz
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hz with rfl|rfl <;> simp_all

theorem live_triangle_at_every_vertex (a : ComparisonCochain I B)
    (h : ¬a.IsGradient) (v : I) :
    ∃ i j, a.triangle v i j ≠ 0 := by
  by_contra hn
  push_neg at hn
  apply h
  apply a.isGradient_iff_triangles_zero.mpr
  intro i j k
  rw [a.tetrahedral_identity i j k v,hn,hn,hn]
  simp

end ComparisonCochain
end AASCKleinGordon.StructuralSM
