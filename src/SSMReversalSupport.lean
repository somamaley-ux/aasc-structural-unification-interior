import SSMComparisonReindexing

/-! Source §3.3 uses reversal-sensitive support. Its exact connection with
ordinary live support is the doubled cochain, with no assumption excluding
2-torsion in the whole coefficient group. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ComparisonCochain
universe u v
variable {I : Type u} {B : Type v} [AddCommGroup B]

def doubled (a : ComparisonCochain I B) : ComparisonCochain I B where
  value i j := a.value i j+a.value i j
  diagonal i := by simp [a.diagonal]
  reverse i j := by rw [a.reverse i j];abel

theorem doubled_triangle (a : ComparisonCochain I B) (i j k : I) :
    a.doubled.triangle i j k=a.triangle i j k+a.triangle i j k := by
  unfold triangle doubled
  dsimp
  abel

theorem triangle_reversal_iff_double_nonzero (a : ComparisonCochain I B) (i j k : I) :
    a.triangle i j k≠-a.triangle i j k ↔ a.doubled.triangle i j k≠0 := by
  rw [doubled_triangle]
  constructor
  · intro h hz
    exact h (eq_neg_of_add_eq_zero_left hz)
  · intro h he
    apply h
    calc
      a.triangle i j k+a.triangle i j k = -a.triangle i j k+a.triangle i j k :=
        congrArg (fun x => x+a.triangle i j k) he
      _ = 0 := neg_add_cancel _

def ReversalLiveSupport (a : ComparisonCochain I B) (S : Set I) : Prop :=
  ∃ i∈S,∃ j∈S,∃ k∈S,a.triangle i j k≠-a.triangle i j k

def MinimalReversalSupport (a : ComparisonCochain I B) (S : Set I) : Prop :=
  a.ReversalLiveSupport S ∧ ∀ T : Set I,T⊆S → a.ReversalLiveSupport T → S⊆T

theorem reversalLiveSupport_iff_doubled (a : ComparisonCochain I B) (S : Set I) :
    a.ReversalLiveSupport S ↔ a.doubled.LiveSupport S := by
  simp only [ReversalLiveSupport,LiveSupport,triangle_reversal_iff_double_nonzero]

theorem minimalReversalSupport_iff_doubled (a : ComparisonCochain I B) (S : Set I) :
    a.MinimalReversalSupport S ↔ a.doubled.MinimalLiveSupport S := by
  simp only [MinimalReversalSupport,MinimalLiveSupport,reversalLiveSupport_iff_doubled]

theorem minimalReversalSupport_iff_triangle (a : ComparisonCochain I B) (S : Set I) :
    a.MinimalReversalSupport S ↔
      ∃ i j k,a.triangle i j k≠-a.triangle i j k ∧ S={i,j,k} := by
  rw [minimalReversalSupport_iff_doubled,minimalLiveSupport_iff_triangle]
  simp only [triangle_reversal_iff_double_nonzero]

theorem minimalReversalSupport_ncard (a : ComparisonCochain I B) (S : Set I)
    (h : a.MinimalReversalSupport S) : S.ncard=3 :=
  a.doubled.minimalLiveSupport_ncard S ((a.minimalReversalSupport_iff_doubled S).mp h)

theorem minimalReversalSupport_finite (a : ComparisonCochain I B) (S : Set I)
    (h : a.MinimalReversalSupport S) : S.Finite :=
  a.doubled.minimalLiveSupport_finite S ((a.minimalReversalSupport_iff_doubled S).mp h)

theorem reversal_live_union (a : ComparisonCochain I B) (h : ¬a.doubled.IsGradient) :
    (Set.univ : Set I)={v | ∃ i j,a.triangle v i j≠-a.triangle v i j} := by
  simpa only [triangle_reversal_iff_double_nonzero] using a.doubled.union_of_live_triangles h

end AASCKleinGordon.StructuralSM.ComparisonCochain
