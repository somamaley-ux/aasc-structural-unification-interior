import SSMActualGaugeActions
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! The common kernel is computed from actual actions on entire carriers.
The characterization below uses the down, lepton and charged-singlet
actions; the remaining actions are then proved trivial on that kernel.
It is a mathematical fixed-load result, not an original admission theorem. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualGauge
open InvariantTrilinears

theorem down_identity_forces_color (g : Gauge) (h : downRepresentation g=1) :
    g.1=scale (g.2.2^2) := by
  apply LinearEquiv.ext
  intro x
  ext i
  have hh := congrArg (fun U : ColorDual ≃ₗ[ℂ] ColorDual =>
    U (LinearMap.proj i) (g.1 x)) h
  simp only [down_action,LinearEquiv.symm_apply_apply] at hh
  change (g.1 x) i=(↑(g.2.2^2):ℂ)*x i
  simpa using hh.symm

theorem lepton_identity_forces_weak (g : Gauge) (h : leptonRepresentation g=1) :
    g.2.1=scale (g.2.2^3) := by
  apply LinearEquiv.ext
  intro x
  have hh := congrArg (fun U : Doublet ≃ₗ[ℂ] Doublet => U x) h
  change (↑(g.2.2^(-3:ℤ)):ℂ) • g.2.1 x=x at hh
  have hh' := congrArg (fun y : Doublet => (↑(g.2.2^3):ℂ) • y) hh
  have hc : (↑(g.2.2^3):ℂ)*(↑(g.2.2^(-3:ℤ)):ℂ)=1 := by
    have hu : g.2.2^3*g.2.2^(-3:ℤ)=1 := by group
    exact congrArg (fun u : ℂˣ => (u:ℂ)) hu
  change g.2.1 x=(↑(g.2.2^3):ℂ) • x
  simpa only [smul_smul,hc,one_smul] using hh'

theorem charged_identity_forces_period (g : Gauge) (h : chargedRepresentation g=1) :
    g.2.2^6=1 := by
  have hh := congrArg (fun U : ℂ ≃ₗ[ℂ] ℂ => U 1) h
  change (↑(g.2.2^(6:ℤ)):ℂ)*1=1 at hh
  apply Units.ext
  simpa using hh

theorem three_carriers_compute_common_kernel (g : Gauge)
    (hd : downRepresentation g=1) (hl : leptonRepresentation g=1)
    (he : chargedRepresentation g=1) :
    g.2.2^6=1 ∧ g=central g.2.2 := by
  refine ⟨charged_identity_forces_period g he,?_⟩
  exact Prod.ext (down_identity_forces_color g hd)
    (Prod.ext (lepton_identity_forces_weak g hl) rfl)

def commonKernel : Subgroup Gauge :=
  quarkRepresentation.ker ⊓ (upRepresentation.ker ⊓ (downRepresentation.ker ⊓
    (leptonRepresentation.ker ⊓ (chargedRepresentation.ker ⊓ higgsRepresentation.ker))))

theorem commonKernel_iff (g : Gauge) : g∈commonKernel ↔
    g.2.2^6=1 ∧ g=central g.2.2 := by
  constructor
  · intro h
    exact three_carriers_compute_common_kernel g h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  · rintro ⟨hz,hg⟩
    have hq := central_quark_trivial g.2.2 hz
    have hu := central_up_trivial g.2.2 hz
    have hd := central_down_trivial g.2.2
    have hl := central_lepton_trivial g.2.2
    have he := central_charged_trivial g.2.2 hz
    have hh := central_higgs_trivial g.2.2 hz
    rw [hg]
    exact ⟨hq,hu,hd,hl,he,hh⟩

instance commonKernel_normal : commonKernel.Normal := by
  delta commonKernel
  infer_instance

def descendedQuark : (Gauge ⧸ commonKernel) →* (Quark ≃ₗ[ℂ] Quark) :=
  QuotientGroup.lift commonKernel quarkRepresentation (fun _ h => h.1)
def descendedUp : (Gauge ⧸ commonKernel) →* (ColorDual ≃ₗ[ℂ] ColorDual) :=
  QuotientGroup.lift commonKernel upRepresentation (fun _ h => h.2.1)
def descendedDown : (Gauge ⧸ commonKernel) →* (ColorDual ≃ₗ[ℂ] ColorDual) :=
  QuotientGroup.lift commonKernel downRepresentation (fun _ h => h.2.2.1)
def descendedLepton : (Gauge ⧸ commonKernel) →* (Doublet ≃ₗ[ℂ] Doublet) :=
  QuotientGroup.lift commonKernel leptonRepresentation (fun _ h => h.2.2.2.1)
def descendedCharged : (Gauge ⧸ commonKernel) →* (ℂ ≃ₗ[ℂ] ℂ) :=
  QuotientGroup.lift commonKernel chargedRepresentation (fun _ h => h.2.2.2.2.1)
def descendedHiggs : (Gauge ⧸ commonKernel) →* (Doublet ≃ₗ[ℂ] Doublet) :=
  QuotientGroup.lift commonKernel higgsRepresentation (fun _ h => h.2.2.2.2.2)

@[simp] theorem descended_quark_receives (g : Gauge) :
    descendedQuark (QuotientGroup.mk g)=quarkRepresentation g := rfl
@[simp] theorem descended_up_receives (g : Gauge) :
    descendedUp (QuotientGroup.mk g)=upRepresentation g := rfl
@[simp] theorem descended_down_receives (g : Gauge) :
    descendedDown (QuotientGroup.mk g)=downRepresentation g := rfl
@[simp] theorem descended_lepton_receives (g : Gauge) :
    descendedLepton (QuotientGroup.mk g)=leptonRepresentation g := rfl
@[simp] theorem descended_charged_receives (g : Gauge) :
    descendedCharged (QuotientGroup.mk g)=chargedRepresentation g := rfl
@[simp] theorem descended_higgs_receives (g : Gauge) :
    descendedHiggs (QuotientGroup.mk g)=higgsRepresentation g := rfl

end AASCKleinGordon.StructuralSM.ActualGauge
