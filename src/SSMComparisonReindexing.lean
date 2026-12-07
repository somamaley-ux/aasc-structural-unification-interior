import SSMGaugeQuotient
import Mathlib.Data.Fintype.EquivFin

/-! Whole cochain transport. A marking supplies presentation coordinates only;
it does not make a permutation a symmetry of a fixed cochain or richer source. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ComparisonCochain
universe u v w
variable {I : Type u} {J : Type v} {B : Type w} [AddCommGroup B]

theorem value_ext {a b : ComparisonCochain I B}
    (h : ∀ i j, a.value i j=b.value i j) : a=b := by
  cases a with
  | mk av ad ar =>
    cases b with
    | mk bv bd br =>
      have hv : av=bv := funext (fun i => funext (h i))
      subst bv
      rfl

def reindex (e : I ≃ J) (a : ComparisonCochain J B) : ComparisonCochain I B where
  value i j := a.value (e i) (e j)
  diagonal i := a.diagonal (e i)
  reverse i j := a.reverse (e i) (e j)

@[simp] theorem reindex_triangle (e : I ≃ J) (a : ComparisonCochain J B)
    (i j k : I) : (reindex e a).triangle i j k=a.triangle (e i) (e j) (e k) := rfl

theorem reindex_gaugeEquivalent (e : I ≃ J) (a b : ComparisonCochain J B)
    (h : a.GaugeEquivalent b) : (reindex e a).GaugeEquivalent (reindex e b) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p∘e,fun i j => hp (e i) (e j)⟩

@[simp] theorem reindex_inverse (e : I ≃ J) (a : ComparisonCochain J B) :
    reindex e.symm (reindex e a)=a := by
  apply value_ext
  intro i j
  simp [reindex]

def classReindex (e : I ≃ J) : ComparisonClass J B → ComparisonClass I B :=
  Quotient.map (reindex e) (fun a b h => reindex_gaugeEquivalent e a b h)

def classReindexEquiv (e : I ≃ J) : ComparisonClass J B ≃ ComparisonClass I B where
  toFun := classReindex e
  invFun := classReindex e.symm
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h a => change classOf (reindex e.symm (reindex e a))=classOf a
             rw [reindex_inverse]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h a => change classOf (reindex e (reindex e.symm a))=classOf a
             have h := reindex_inverse e.symm a
             simpa only [Equiv.symm_symm] using congrArg classOf h

theorem triangleOnClass_reindex (e : I ≃ J) (q : ComparisonClass J B) (i j k : I) :
    triangleOnClass i j k (classReindex e q)=triangleOnClass (e i) (e j) (e k) q := by
  induction q using Quotient.inductionOn with
  | h a => rfl

theorem reindex_liveSupport (e : I ≃ J) (a : ComparisonCochain J B) (S : Set I) :
    (reindex e a).LiveSupport S ↔ a.LiveSupport (e '' S) := by
  constructor
  · rintro ⟨i,hi,j,hj,k,hk,h⟩
    exact ⟨e i,⟨i,hi,rfl⟩,e j,⟨j,hj,rfl⟩,e k,⟨k,hk,rfl⟩,h⟩
  · rintro ⟨i,⟨ii,hii,rfl⟩,j,⟨jj,hjj,rfl⟩,k,⟨kk,hkk,rfl⟩,h⟩
    exact ⟨ii,hii,jj,hjj,kk,hkk,h⟩

theorem minimal_live_markings_exist (a : ComparisonCochain I B) (S : Set I)
    (h : a.MinimalLiveSupport S) : Nonempty (S ≃ Fin 3) := by
  letI := (a.minimalLiveSupport_finite S h).fintype
  have card : Fintype.card S=3 := by
    rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact a.minimalLiveSupport_ncard S h
  exact ⟨Fintype.equivFinOfCardEq card⟩

theorem markings_form_permutation_torsor (m n : I ≃ Fin 3) :
    ∃! p : Equiv.Perm (Fin 3), m.trans p=n := by
  refine ⟨m.symm.trans n,?_,?_⟩
  · ext x;simp
  · intro p hp
    apply Equiv.ext
    intro x
    have h := congrArg (fun q : I ≃ Fin 3 => q (m.symm x)) hp
    simpa using h

end AASCKleinGordon.StructuralSM.ComparisonCochain
