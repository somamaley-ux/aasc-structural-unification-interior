import SSMSpecialUnitaryCommonKernel

/-! Actual quotients of the full SU3 x SU2 x U1 cover by EVERY subgroup
of its computed common kernel, with all six carrier actions descending.
These are cover-group quotients, not just quotients of the central kernel.
Selection of a particular global form and original source admission remain
separate obligations. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualGauge
open InvariantTrilinears

theorem scale_commutes {V : Type*} [AddCommGroup V] [Module ℂ V]
    (z : ℂˣ) (U : V ≃ₗ[ℂ] V) : Commute (scale z) U := by
  change scale z*U=U*scale z
  apply LinearEquiv.ext
  intro x
  change (z:ℂ) • U x=U ((z:ℂ) • x)
  exact (U.map_smul _ _).symm

theorem ambient_center_commutes (z : ℂˣ) (g : Gauge) : Commute (central z) g := by
  change central z*g=g*central z
  apply Prod.ext
  · exact (scale_commutes (z^2) g.1).eq
  · apply Prod.ext
    · exact (scale_commutes (z^3) g.2.1).eq
    · exact mul_comm z g.2.2

theorem actual_kernel_is_central (x : smCommonKernel) (g : SMGroup) : Commute x.val g := by
  change x.val*g=g*x.val
  apply ambientInclusion_injective
  rw [map_mul,map_mul]
  have h := (commonKernel_iff (ambientInclusion x.val)).mp x.property
  rw [h.2]
  exact (ambient_center_commutes _ _).eq

def coverSubgroup (H : Subgroup smCommonKernel) : Subgroup SMGroup :=
  H.map smCommonKernel.subtype

instance coverSubgroup_normal (H : Subgroup smCommonKernel) : (coverSubgroup H).Normal where
  conj_mem n hn g := by
    obtain ⟨x,hx,rfl⟩ := hn
    have he : g*x.val*g⁻¹=x.val := by
      rw [(actual_kernel_is_central x g).eq.symm,mul_assoc,mul_inv_cancel,mul_one]
    change g*x.val*g⁻¹∈coverSubgroup H
    rw [he]
    exact ⟨x,hx,rfl⟩

def coverQuark (H : Subgroup smCommonKernel) :
    (SMGroup ⧸ coverSubgroup H) →* (Quark ≃ₗ[ℂ] Quark) :=
  QuotientGroup.lift (coverSubgroup H) smQuark (by
    rintro _ ⟨x,_hx,rfl⟩
    exact x.property.1)
def coverUp (H : Subgroup smCommonKernel) :
    (SMGroup ⧸ coverSubgroup H) →* (ColorDual ≃ₗ[ℂ] ColorDual) :=
  QuotientGroup.lift (coverSubgroup H) smUp (by
    rintro _ ⟨x,_hx,rfl⟩
    exact x.property.2.1)
def coverDown (H : Subgroup smCommonKernel) :
    (SMGroup ⧸ coverSubgroup H) →* (ColorDual ≃ₗ[ℂ] ColorDual) :=
  QuotientGroup.lift (coverSubgroup H) smDown (by
    rintro _ ⟨x,_hx,rfl⟩
    exact x.property.2.2.1)
def coverLepton (H : Subgroup smCommonKernel) :
    (SMGroup ⧸ coverSubgroup H) →* (Doublet ≃ₗ[ℂ] Doublet) :=
  QuotientGroup.lift (coverSubgroup H) smLepton (by
    rintro _ ⟨x,_hx,rfl⟩
    exact x.property.2.2.2.1)
def coverCharged (H : Subgroup smCommonKernel) :
    (SMGroup ⧸ coverSubgroup H) →* (ℂ ≃ₗ[ℂ] ℂ) :=
  QuotientGroup.lift (coverSubgroup H) smCharged (by
    rintro _ ⟨x,_hx,rfl⟩
    exact x.property.2.2.2.2.1)
def coverHiggs (H : Subgroup smCommonKernel) :
    (SMGroup ⧸ coverSubgroup H) →* (Doublet ≃ₗ[ℂ] Doublet) :=
  QuotientGroup.lift (coverSubgroup H) smHiggs (by
    rintro _ ⟨x,_hx,rfl⟩
    exact x.property.2.2.2.2.2)

theorem every_cover_quotient_receives_all_actions (H : Subgroup smCommonKernel) (g : SMGroup) :
    coverQuark H (QuotientGroup.mk g)=smQuark g ∧
    coverUp H (QuotientGroup.mk g)=smUp g ∧
    coverDown H (QuotientGroup.mk g)=smDown g ∧
    coverLepton H (QuotientGroup.mk g)=smLepton g ∧
    coverCharged H (QuotientGroup.mk g)=smCharged g ∧
    coverHiggs H (QuotientGroup.mk g)=smHiggs g := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end AASCKleinGordon.StructuralSM.ActualGauge
