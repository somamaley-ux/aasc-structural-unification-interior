import SSMLocalLawParameters
import SSMSpecialUnitarySubquotients

/-! The declared n=1,2,3,6 law really selects its n-th-phase subgroup
inside the computed common representation kernel. All six actual carrier
actions descend to the resulting cover-group quotient. No global form is
predicted, and original standing/line-operator admission is not assumed. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualLawReception
open LocalLaw ActualGauge InvariantTrilinears

def divisorExponent : CentralDivisor → ℕ
  | .one => 1 | .two => 2 | .three => 3 | .six => 6

theorem divisor_exponent_matches_declared_integer (d : CentralDivisor) :
    (divisorExponent d : ℤ) = d.value := by cases d <;> rfl

theorem divisor_exponent_positive (d : CentralDivisor) : 0 < divisorExponent d := by
  cases d <;> decide

theorem divisor_exponent_divides_six (d : CentralDivisor) :
    ∃ m : ℕ, 6 = divisorExponent d * m := by
  cases d
  · exact ⟨6,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨1,rfl⟩

def unitaryPhaseRoots (n : ℕ) : Subgroup (unitary ℂ) where
  carrier := {z | z^n=1}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change x^n=1 at hx
    change y^n=1 at hy
    change (x*y)^n=1
    rw [mul_pow,hx,hy,mul_one]
  inv_mem' := by
    intro x hx
    change x^n=1 at hx
    change (x⁻¹)^n=1
    rw [inv_pow,hx,inv_one]

def commonKernelPhase : smCommonKernel →* unitary ℂ where
  toFun x := x.val.2.2
  map_one' := rfl
  map_mul' _ _ := rfl

def selectedCentralKernel (law : LocalLawParameters) : Subgroup smCommonKernel :=
  (unitaryPhaseRoots (divisorExponent law.centralDivisor)).comap commonKernelPhase

@[simp] theorem selected_central_kernel_exact (law : LocalLawParameters)
    (x : smCommonKernel) :
    x ∈ selectedCentralKernel law ↔ x.val.2.2 ^ divisorExponent law.centralDivisor = 1 := Iff.rfl

theorem declared_phase_root_is_sixth_root (d : CentralDivisor) (z : unitary ℂ)
    (root : z ^ divisorExponent d = 1) : z^6=1 := by
  obtain ⟨m,hm⟩ := divisor_exponent_divides_six d
  rw [hm,pow_mul,root,one_pow]

abbrev ActualLawGaugeGroup (law : LocalLawParameters) :=
  SMGroup ⧸ coverSubgroup (selectedCentralKernel law)

def lawQuarkAction (law : LocalLawParameters) := coverQuark (selectedCentralKernel law)
def lawUpAction (law : LocalLawParameters) := coverUp (selectedCentralKernel law)
def lawDownAction (law : LocalLawParameters) := coverDown (selectedCentralKernel law)
def lawLeptonAction (law : LocalLawParameters) := coverLepton (selectedCentralKernel law)
def lawChargedAction (law : LocalLawParameters) := coverCharged (selectedCentralKernel law)
def lawHiggsAction (law : LocalLawParameters) := coverHiggs (selectedCentralKernel law)

theorem declared_global_form_receives_all_actual_carriers (law : LocalLawParameters)
    (g : SMGroup) :
    lawQuarkAction law (QuotientGroup.mk g)=smQuark g ∧
    lawUpAction law (QuotientGroup.mk g)=smUp g ∧
    lawDownAction law (QuotientGroup.mk g)=smDown g ∧
    lawLeptonAction law (QuotientGroup.mk g)=smLepton g ∧
    lawChargedAction law (QuotientGroup.mk g)=smCharged g ∧
    lawHiggsAction law (QuotientGroup.mk g)=smHiggs g :=
  every_cover_quotient_receives_all_actions (selectedCentralKernel law) g

theorem common_kernel_phase_injective : Function.Injective commonKernelPhase := by
  intro x y h
  apply Subtype.ext
  apply ambientInclusion_injective
  change x.val.2.2 = y.val.2.2 at h
  obtain ⟨hx,ex⟩ := (smCommonKernel_iff x.val).mp x.property
  obtain ⟨hy,ey⟩ := (smCommonKernel_iff y.val).mp y.property
  calc
    ambientInclusion x.val = central (Unitary.toUnits x.val.2.2) :=
      (congrArg ambientInclusion ex).trans (centralSM_ambient _ _)
    _ = central (Unitary.toUnits y.val.2.2) :=
      congrArg (fun z => central (Unitary.toUnits z)) h
    _ = ambientInclusion y.val :=
      ((congrArg ambientInclusion ey).trans (centralSM_ambient _ _)).symm

def selectedKernelPhase (law : LocalLawParameters) :
    selectedCentralKernel law →* unitaryPhaseRoots (divisorExponent law.centralDivisor) where
  toFun x := ⟨commonKernelPhase x.val,x.property⟩
  map_one' := Subtype.ext (map_one commonKernelPhase)
  map_mul' x y := Subtype.ext (map_mul commonKernelPhase x.val y.val)

theorem selected_kernel_phase_bijective (law : LocalLawParameters) :
    Function.Bijective (selectedKernelPhase law) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply common_kernel_phase_injective
    exact congrArg Subtype.val h
  · intro z
    have hz : (z : unitary ℂ)^6=1 :=
      declared_phase_root_is_sixth_root law.centralDivisor z.val z.property
    let x : smCommonKernel := ⟨centralSM z.val hz,
      (smCommonKernel_iff _).mpr ⟨hz,rfl⟩⟩
    have hx : x ∈ selectedCentralKernel law := by
      change (z : unitary ℂ)^divisorExponent law.centralDivisor=1
      exact z.property
    exact ⟨⟨x,hx⟩,Subtype.ext rfl⟩

def selectedKernelEquivPhaseRoots (law : LocalLawParameters) :
    selectedCentralKernel law ≃* unitaryPhaseRoots (divisorExponent law.centralDivisor) :=
  MulEquiv.ofBijective (selectedKernelPhase law) (selected_kernel_phase_bijective law)

end AASCKleinGordon.StructuralSM.ActualLawReception
