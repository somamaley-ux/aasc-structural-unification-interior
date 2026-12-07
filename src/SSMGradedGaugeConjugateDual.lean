import SSMGradedGaugeConjugateScalars

/-! Conjugation on the coordinate pullback is derived from physical-profile
conjugation. The actual representation later discharges the physical premise
using its proved Hermitian preservation. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable {K : Type u}

theorem conjugate_free_swap_apply (σ : K → K) (hσ : Function.Involutive σ)
    (x : K →₀ ℂ) (j : K) : conjugateFreeSwap σ x j=star (x (σ j)) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single k c =>
    rw [conjugate_free_swap_single]
    by_cases hj : j=σ k
    · subst j;simp [hσ k]
    · have hk : σ j≠k := fun h => hj ((hσ j).symm.trans (congrArg σ h))
      simp [hj,hk]

variable {G : Type*} [Group G] [Fintype K] [DecidableEq K]

theorem conjugate_free_dual_commutes
    (ρ : G →* ((K → ℂ) ≃ₗ[ℂ] (K → ℂ)))
    (σ : K → K) (hσ : Function.Involutive σ)
    (hρ : ∀ (g : G) (x : K → ℂ),
      ρ g (fun k => star (x (σ k)))=fun k => star (ρ g x (σ k)))
    (g : G) (x : K →₀ ℂ) :
    conjugateFreeSwap σ (freeCoordinateDualRepresentation K ρ g x)=
      freeCoordinateDualRepresentation K ρ g (conjugateFreeSwap σ x) := by
  classical
  have hb : ∀ k : K,
      conjugateFreeSwap σ (freeCoordinateDualRepresentation K ρ g (Finsupp.single k 1))=
        freeCoordinateDualRepresentation K ρ g (Finsupp.single (σ k) 1) := by
    intro k
    ext j
    rw [conjugate_free_swap_apply σ hσ,coordinate_dual_basis,coordinate_dual_basis]
    have hJ : (fun r => star ((Pi.single (σ j) 1 : K → ℂ) (σ r)))=Pi.single j 1 := by
      funext r
      by_cases hr : r=j
      · subst r;simp
      · have hn : σ r≠σ j := fun e => hr (hσ.injective e)
        simp [hr,hn]
    have h := congrFun (hρ g⁻¹ (Pi.single (σ j) 1)) (σ k)
    rw [hJ,hσ k] at h
    exact h.symm
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,conjugate_free_swap_add,hx,hy]
  | single k c =>
    have h : Finsupp.single k c=c • Finsupp.single k (1:ℂ) := by simp
    rw [h,map_smul,conjugate_free_swap_smul,hb,
      conjugate_free_swap_smul,conjugate_free_swap_single,map_smul]
    simp

end AASCKleinGordon.StructuralSM.GradedGauge
