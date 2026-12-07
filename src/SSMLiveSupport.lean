import SSMComparisonCochain

/-! Minimal *live comparison support* is a triangle. This is an arbitrary-set
result; finiteness is a conclusion of minimality. It is not yet joint adequacy
for any full licensed source or a physical family/particle count. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ComparisonCochain
universe u v
variable {I : Type u} {B : Type v} [AddCommGroup B]

def MinimalLiveSupport (a : ComparisonCochain I B) (S : Set I) : Prop :=
  a.LiveSupport S ∧ ∀ T : Set I, T⊆S → a.LiveSupport T → S⊆T

theorem live_triple (a : ComparisonCochain I B) (i j k : I)
    (live : a.triangle i j k≠0) : a.LiveSupport {i,j,k} := by
  exact ⟨i,by simp,j,by simp,k,by simp,live⟩

theorem live_subset_triple_eq (a : ComparisonCochain I B)
    (i j k : I) {T : Set I} (sub : T⊆{i,j,k}) (live : a.LiveSupport T) :
    T={i,j,k} := by
  have hi : i∈T := by
    by_contra hn
    apply a.not_live_pair j k
    apply a.liveSupport_mono (S:=T) (T:={j,k}) ?_ live
    intro x hx
    have hs := sub hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs ⊢
    rcases hs with h|h|h
    · subst x;exact False.elim (hn hx)
    · exact Or.inl h
    · exact Or.inr h
  have hj : j∈T := by
    by_contra hn
    apply a.not_live_pair i k
    apply a.liveSupport_mono (S:=T) (T:={i,k}) ?_ live
    intro x hx
    have hs := sub hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs ⊢
    rcases hs with h|h|h
    · exact Or.inl h
    · subst x;exact False.elim (hn hx)
    · exact Or.inr h
  have hk : k∈T := by
    by_contra hn
    apply a.not_live_pair i j
    apply a.liveSupport_mono (S:=T) (T:={i,j}) ?_ live
    intro x hx
    have hs := sub hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs ⊢
    rcases hs with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · subst x;exact False.elim (hn hx)
  exact Set.Subset.antisymm sub (by simpa only [Set.insert_subset_iff,
    Set.singleton_subset_iff] using And.intro hi (And.intro hj hk))

theorem minimalLiveSupport_iff_triangle (a : ComparisonCochain I B) (S : Set I) :
    a.MinimalLiveSupport S ↔ ∃ i j k, a.triangle i j k≠0 ∧ S={i,j,k} := by
  constructor
  · rintro ⟨live,minimal⟩
    obtain ⟨i,hi,j,hj,k,hk,h⟩ := live
    have sub : ({i,j,k} : Set I)⊆S := by
      simpa only [Set.insert_subset_iff,Set.singleton_subset_iff] using
        And.intro hi (And.intro hj hk)
    exact ⟨i,j,k,h,Set.Subset.antisymm (minimal _ sub (a.live_triple i j k h)) sub⟩
  · rintro ⟨i,j,k,h,rfl⟩
    refine ⟨a.live_triple i j k h,?_⟩
    intro T sub live
    exact (a.live_subset_triple_eq i j k sub live).symm.subset

theorem minimalLiveSupport_ncard (a : ComparisonCochain I B) (S : Set I)
    (h : a.MinimalLiveSupport S) : S.ncard=3 := by
  obtain ⟨i,j,k,live,rfl⟩ := (a.minimalLiveSupport_iff_triangle S).mp h
  obtain ⟨hij,hjk,hki⟩ := a.live_triangle_distinct i j k live
  exact Set.ncard_eq_three.mpr ⟨i,j,k,hij,hki.symm,hjk,rfl⟩

theorem minimalLiveSupport_finite (a : ComparisonCochain I B) (S : Set I)
    (h : a.MinimalLiveSupport S) : S.Finite := by
  obtain ⟨i,j,k,_,rfl⟩ := (a.minimalLiveSupport_iff_triangle S).mp h
  exact (Set.finite_singleton k).insert j |>.insert i

theorem live_support_has_minimal_triangle (a : ComparisonCochain I B)
    (S : Set I) (h : a.LiveSupport S) :
    ∃ T⊆S, a.MinimalLiveSupport T ∧ T.ncard=3 := by
  obtain ⟨i,hi,j,hj,k,hk,live⟩ := h
  have hm : a.MinimalLiveSupport {i,j,k} :=
    (a.minimalLiveSupport_iff_triangle _).mpr ⟨i,j,k,live,rfl⟩
  refine ⟨{i,j,k},?_,hm,a.minimalLiveSupport_ncard _ hm⟩
  simpa only [Set.insert_subset_iff,Set.singleton_subset_iff] using
    And.intro hi (And.intro hj hk)

theorem union_of_live_triangles (a : ComparisonCochain I B) (h : ¬a.IsGradient) :
    (Set.univ : Set I) = {v | ∃ i j, a.triangle v i j≠0} := by
  ext v
  simp only [Set.mem_univ,Set.mem_setOf_eq,true_iff]
  exact a.live_triangle_at_every_vertex h v

end AASCKleinGordon.StructuralSM.ComparisonCochain
