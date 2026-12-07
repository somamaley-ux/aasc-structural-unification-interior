import SSMReversalSupport
import Mathlib.Logic.Equiv.Fin.Rotate

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ComparisonCochain
universe u
variable {B : Type u} [AddCommGroup B]

def fourCycle (b : B) : ComparisonCochain (Fin 4) B where
  value i j := ![![0,b,0,-b],![-b,0,b,0],![0,-b,0,b],![b,0,-b,0]] i j
  diagonal i := by fin_cases i <;> simp
  reverse i j := by fin_cases i <;> fin_cases j <;> simp

theorem fourCycle_triangle (b : B) : (fourCycle b).triangle 0 1 2=b+b := by
  simp [triangle,fourCycle]

theorem fourCycle_rotation_fixed (b : B) : reindex (finRotate 4) (fourCycle b)=fourCycle b := by
  apply value_ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reindex,fourCycle,finRotate_succ_apply,Fin.add_def]

theorem nonempty_rotation_invariant_set_eq_univ (S : Set (Fin 4))
    (hS : S.Nonempty) (h : ∀ i, i∈S ↔ finRotate 4 i∈S) : S=Set.univ := by
  have h01 : (0:Fin 4)∈S ↔ (1:Fin 4)∈S := by simpa using h 0
  have h12 : (1:Fin 4)∈S ↔ (2:Fin 4)∈S := by norm_num [finRotate_succ_apply,Fin.add_def] at h;exact h 1
  have h23 : (2:Fin 4)∈S ↔ (3:Fin 4)∈S := by norm_num [finRotate_succ_apply,Fin.add_def] at h;exact h 2
  have h30 : (3:Fin 4)∈S ↔ (0:Fin 4)∈S := by norm_num [finRotate_succ_apply,Fin.add_def] at h;exact h 3
  obtain ⟨i,hi⟩ := hS
  have h0 : (0:Fin 4)∈S := by fin_cases i <;> tauto
  apply Set.eq_univ_of_forall
  intro j
  fin_cases j <;> tauto

theorem no_equivariant_minimal_live_selector (b : B) (hb : b+b≠0) :
    ¬∃ choose : ComparisonCochain (Fin 4) B → Set (Fin 4),
      (∀ a : ComparisonCochain (Fin 4) B, ¬a.IsGradient → a.MinimalLiveSupport (choose a)) ∧
      (∀ (e : Equiv.Perm (Fin 4)) a, choose (reindex e a)=e ⁻¹' choose a) := by
  rintro ⟨choose,hmin,hnat⟩
  have hn : ¬(fourCycle b).IsGradient := by
    intro hg
    have h := (fourCycle b).gradient_triangles_zero hg 0 1 2
    rw [fourCycle_triangle] at h
    exact hb h
  have hm := hmin (fourCycle b) hn
  have hs := hnat (finRotate 4) (fourCycle b)
  rw [fourCycle_rotation_fixed] at hs
  have hrot : ∀ i, i∈choose (fourCycle b) ↔ finRotate 4 i∈choose (fourCycle b) := by
    intro i
    exact Iff.of_eq (congrArg (fun S : Set (Fin 4) => i∈S) hs)
  obtain ⟨i,hi,_,_,_,_,_⟩ := hm.1
  have hu := nonempty_rotation_invariant_set_eq_univ (choose (fourCycle b)) ⟨i,hi⟩ hrot
  have hc := (fourCycle b).minimalLiveSupport_ncard _ hm
  rw [hu] at hc
  norm_num at hc

theorem no_equivariant_minimal_reversal_selector (b : B) (hb : (b+b)+(b+b)≠0) :
    ¬∃ choose : ComparisonCochain (Fin 4) B → Set (Fin 4),
      (∀ a : ComparisonCochain (Fin 4) B, ¬a.doubled.IsGradient → a.MinimalReversalSupport (choose a)) ∧
      (∀ (e : Equiv.Perm (Fin 4)) a, choose (reindex e a)=e ⁻¹' choose a) := by
  rintro ⟨choose,hmin,hnat⟩
  have hn : ¬(fourCycle b).doubled.IsGradient := by
    intro hg
    have h := (fourCycle b).doubled.gradient_triangles_zero hg 0 1 2
    rw [doubled_triangle,fourCycle_triangle] at h
    exact hb h
  have hm := hmin (fourCycle b) hn
  have hs := hnat (finRotate 4) (fourCycle b)
  rw [fourCycle_rotation_fixed] at hs
  have hrot : ∀ i, i∈choose (fourCycle b) ↔ finRotate 4 i∈choose (fourCycle b) := by
    intro i
    exact Iff.of_eq (congrArg (fun S : Set (Fin 4) => i∈S) hs)
  have hl := ((fourCycle b).reversalLiveSupport_iff_doubled _).mp hm.1
  obtain ⟨i,hi,_,_,_,_,_⟩ := hl
  have hu := nonempty_rotation_invariant_set_eq_univ (choose (fourCycle b)) ⟨i,hi⟩ hrot
  have hc := (fourCycle b).minimalReversalSupport_ncard _ hm
  rw [hu] at hc
  norm_num at hc

end AASCKleinGordon.StructuralSM.ComparisonCochain
