import SSMLiveSupport

/-! Actual quotient and capacity witnesses. A temporary ordered triple constructs
a witness; the quotient does not retain or designate that triple as a selector. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ComparisonCochain
universe u v
variable {I : Type u} {B : Type v} [AddCommGroup B]

def gaugeSetoid (I : Type u) (B : Type v) [AddCommGroup B] :
    Setoid (ComparisonCochain I B) where
  r := GaugeEquivalent
  iseqv := {
    refl := fun a => (a.gaugeEquivalent_iff_triangles_equal a).mpr (fun _ _ _ => rfl)
    symm := fun {a b} h => (b.gaugeEquivalent_iff_triangles_equal a).mpr
      (fun i j k => ((a.gaugeEquivalent_iff_triangles_equal b).mp h i j k).symm)
    trans := fun {a b c} hab hbc => (a.gaugeEquivalent_iff_triangles_equal c).mpr
      (fun i j k => ((a.gaugeEquivalent_iff_triangles_equal b).mp hab i j k).trans
        ((b.gaugeEquivalent_iff_triangles_equal c).mp hbc i j k)) }

abbrev ComparisonClass (I : Type u) (B : Type v) [AddCommGroup B] :=
  Quotient (gaugeSetoid I B)

def classOf (a : ComparisonCochain I B) : ComparisonClass I B :=
  Quotient.mk (gaugeSetoid I B) a

def triangleOnClass (i j k : I) : ComparisonClass I B → B :=
  Quotient.lift (fun a => a.triangle i j k) (fun a b h =>
    (a.gaugeEquivalent_iff_triangles_equal b).mp h i j k)

@[simp] theorem triangleOnClass_mk (a : ComparisonCochain I B) (i j k : I) :
    triangleOnClass i j k (classOf a)=a.triangle i j k := rfl

theorem class_eq_iff_triangles_equal (a b : ComparisonCochain I B) :
    classOf a=classOf b ↔ ∀ i j k, a.triangle i j k=b.triangle i j k := by
  change Quotient.mk (gaugeSetoid I B) a=Quotient.mk (gaugeSetoid I B) b ↔ _
  rw [Quotient.eq]
  exact a.gaugeEquivalent_iff_triangles_equal b

theorem class_eq_zero_iff_gradient (a : ComparisonCochain I B) :
    classOf a=classOf (gradient (fun _ : I => (0:B))) ↔ a.IsGradient := by
  rw [a.class_eq_iff_triangles_equal]
  have hz := (gradient (fun _ : I => (0:B))).gradient_triangles_zero
    ⟨fun _ => 0,fun _ _ => rfl⟩
  simp only [hz]
  exact a.isGradient_iff_triangles_zero.symm

def singleEdge (i j : I) (hij : i≠j) (b : B) : ComparisonCochain I B where
  value x y := by
    classical
    exact if x=i ∧ y=j then b else if x=j ∧ y=i then -b else 0
  diagonal x := by
    classical
    by_cases hi : x=i <;> by_cases hj : x=j <;> simp_all
  reverse x y := by
    classical
    split_ifs <;> simp_all

theorem singleEdge_triangle (i j k : I) (hij : i≠j) (hjk : j≠k) (hki : k≠i)
    (b : B) : (singleEdge i j hij b).triangle i j k=b := by
  simp [triangle,singleEdge,hij,hij.symm,hjk.symm,hki]

def Capacity (I : Type u) (B : Type v) [AddCommGroup B] : Prop :=
  ∃ a : ComparisonCochain I B, ¬a.IsGradient

theorem capacity_iff : Capacity I B ↔
    (∃ b : B, b≠0) ∧ ∃ i j k : I, i≠j ∧ j≠k ∧ k≠i := by
  constructor
  · rintro ⟨a,live⟩
    have hex : ∃ i j k, a.triangle i j k≠0 := by
      by_contra hn
      push_neg at hn
      exact live (a.isGradient_iff_triangles_zero.mpr hn)
    obtain ⟨i,j,k,h⟩ := hex
    exact ⟨⟨a.triangle i j k,h⟩,⟨i,j,k,a.live_triangle_distinct i j k h⟩⟩
  · rintro ⟨⟨b,hb⟩,i,j,k,hij,hjk,hki⟩
    refine ⟨singleEdge i j hij b,?_⟩
    intro hg
    have hz := (singleEdge i j hij b).gradient_triangles_zero hg i j k
    rw [singleEdge_triangle i j k hij hjk hki] at hz
    exact hb hz

def ReversalCapacity (I : Type u) (B : Type v) [AddCommGroup B] : Prop :=
  ∃ a : ComparisonCochain I B, ∃ i j k, a.triangle i j k≠-a.triangle i j k

theorem reversalCapacity_iff : ReversalCapacity I B ↔
    (∃ b : B, b+b≠0) ∧ ∃ i j k : I, i≠j ∧ j≠k ∧ k≠i := by
  constructor
  · rintro ⟨a,i,j,k,h⟩
    have hn : a.triangle i j k≠0 := by intro hz;apply h;simp [hz]
    have hsum : a.triangle i j k+a.triangle i j k≠0 := by
      intro hz
      exact h (eq_neg_of_add_eq_zero_left hz)
    exact ⟨⟨a.triangle i j k,hsum⟩,⟨i,j,k,a.live_triangle_distinct i j k hn⟩⟩
  · rintro ⟨⟨b,hb⟩,i,j,k,hij,hjk,hki⟩
    refine ⟨singleEdge i j hij b,i,j,k,?_⟩
    rw [singleEdge_triangle i j k hij hjk hki]
    intro he
    apply hb
    calc
      b+b = -b+b := congrArg (fun x => x+b) he
      _ = 0 := neg_add_cancel b

end AASCKleinGordon.StructuralSM.ComparisonCochain
