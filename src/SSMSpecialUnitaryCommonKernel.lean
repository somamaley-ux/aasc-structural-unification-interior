import SSMCommonRepresentationKernel
import SSMActualCentralQuotient

/-! The common kernel inside the actual SU(3) x SU(2) x U(1) group.
The diagonal sixth-root description is derived from entire carrier actions,
and all six representations descend to the actual common-kernel quotient.
Original admission and classification of its possible chosen subquotients
remain distinct source obligations. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualGauge
open InvariantTrilinears

theorem specialLinearAction_injective (n : ℕ) :
    Function.Injective (specialLinearAction n) := by
  intro U V h
  apply Subtype.ext
  apply Matrix.mulVec_injective
  funext x
  exact congrArg (fun W : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) => W x) h

theorem ambientInclusion_injective : Function.Injective ambientInclusion := by
  intro g h e
  apply Prod.ext
  · apply specialLinearAction_injective 3
    exact congrArg (fun a : Gauge => a.1) e
  · apply Prod.ext
    · apply specialLinearAction_injective 2
      exact congrArg (fun a : Gauge => a.2.1) e
    · apply Unitary.toUnits_injective
      exact congrArg (fun a : Gauge => a.2.2) e

def smCommonKernel : Subgroup SMGroup := commonKernel.comap ambientInclusion

instance smCommonKernel_normal : smCommonKernel.Normal := by
  delta smCommonKernel
  infer_instance

theorem smCommonKernel_iff (g : SMGroup) : g∈smCommonKernel ↔
    ∃ hz : g.2.2^6=1, g=centralSM g.2.2 hz := by
  constructor
  · intro h
    have ha := (commonKernel_iff (ambientInclusion g)).mp h
    have hz : g.2.2^6=1 := by
      apply Unitary.toUnits_injective
      simpa using ha.1
    refine ⟨hz,ambientInclusion_injective ?_⟩
    exact ha.2.trans (centralSM_ambient g.2.2 hz).symm
  · rintro ⟨hz,hg⟩
    have hu : (Unitary.toUnits g.2.2)^6=1 := by rw [← map_pow,hz,map_one]
    apply (commonKernel_iff (ambientInclusion g)).mpr
    refine ⟨hu,?_⟩
    exact (congrArg ambientInclusion hg).trans (centralSM_ambient g.2.2 hz)

def smDescendedQuark : (SMGroup ⧸ smCommonKernel) →* (Quark ≃ₗ[ℂ] Quark) :=
  QuotientGroup.lift smCommonKernel smQuark (fun _ h => h.1)
def smDescendedUp : (SMGroup ⧸ smCommonKernel) →* (ColorDual ≃ₗ[ℂ] ColorDual) :=
  QuotientGroup.lift smCommonKernel smUp (fun _ h => h.2.1)
def smDescendedDown : (SMGroup ⧸ smCommonKernel) →* (ColorDual ≃ₗ[ℂ] ColorDual) :=
  QuotientGroup.lift smCommonKernel smDown (fun _ h => h.2.2.1)
def smDescendedLepton : (SMGroup ⧸ smCommonKernel) →* (Doublet ≃ₗ[ℂ] Doublet) :=
  QuotientGroup.lift smCommonKernel smLepton (fun _ h => h.2.2.2.1)
def smDescendedCharged : (SMGroup ⧸ smCommonKernel) →* (ℂ ≃ₗ[ℂ] ℂ) :=
  QuotientGroup.lift smCommonKernel smCharged (fun _ h => h.2.2.2.2.1)
def smDescendedHiggs : (SMGroup ⧸ smCommonKernel) →* (Doublet ≃ₗ[ℂ] Doublet) :=
  QuotientGroup.lift smCommonKernel smHiggs (fun _ h => h.2.2.2.2.2)

theorem sm_quotient_receives_all_actions (g : SMGroup) :
    smDescendedQuark (QuotientGroup.mk g)=smQuark g ∧
    smDescendedUp (QuotientGroup.mk g)=smUp g ∧
    smDescendedDown (QuotientGroup.mk g)=smDown g ∧
    smDescendedLepton (QuotientGroup.mk g)=smLepton g ∧
    smDescendedCharged (QuotientGroup.mk g)=smCharged g ∧
    smDescendedHiggs (QuotientGroup.mk g)=smHiggs g := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end AASCKleinGordon.StructuralSM.ActualGauge
