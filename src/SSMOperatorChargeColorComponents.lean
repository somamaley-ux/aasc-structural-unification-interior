import SSMOperatorChargeRaw
import SSMActualCentralQuotient

/-! The pure color center on the actual original chiral representations.
In particular, all-left conjugate singlets and independent conjugate slots
receive opposite weights. These are derived carrier equations, not assumed
whole-polynomial selection or invariant-contraction certificates. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorCharge
open ActualGauge InvariantTrilinears GradedGauge LocalLaw
open scoped TensorProduct
universe u

def pureColorCenter (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) : SMGroup :=
  (scalarSpecial 3 z hz, 1, 1)

theorem pure_color_ambient (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    ambientInclusion (pureColorCenter z hz) = (scale (Unitary.toUnits z), 1, 1) := by
  simp [ambientInclusion, pureColorCenter, scalarSpecial_action]

theorem native_quark_color_scalar (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    smQuark (pureColorCenter z hz) = scale (Unitary.toUnits z) := by
  apply LinearEquiv.ext
  intro x
  change quarkRepresentation (ambientInclusion (pureColorCenter z hz)) x = _
  rw [pure_color_ambient]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c w => simp [quark_pure_tensor, TensorProduct.smul_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

theorem native_up_color_scalar (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    smUp (pureColorCenter z hz) = scale ((Unitary.toUnits z)⁻¹) := by
  apply LinearEquiv.ext
  intro f
  apply LinearMap.ext
  intro x
  change upRepresentation (ambientInclusion (pureColorCenter z hz)) f x = _
  rw [pure_color_ambient]
  simp [up_action, map_smul, smul_eq_mul]

theorem native_down_color_scalar (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    smDown (pureColorCenter z hz) = scale ((Unitary.toUnits z)⁻¹) := by
  apply LinearEquiv.ext
  intro f
  apply LinearMap.ext
  intro x
  change downRepresentation (ambientInclusion (pureColorCenter z hz)) f x = _
  rw [pure_color_ambient]
  simp [down_action, map_smul, smul_eq_mul]

theorem native_lepton_color_one (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    smLepton (pureColorCenter z hz) = 1 := by
  apply LinearEquiv.ext
  intro x
  change leptonRepresentation (ambientInclusion (pureColorCenter z hz)) x = x
  rw [pure_color_ambient]
  simp [leptonRepresentation, hyperchargeCharacter, weakRepresentation]

theorem native_charged_color_one (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    smCharged (pureColorCenter z hz) = 1 := by
  apply LinearEquiv.ext
  intro x
  change chargedRepresentation (ambientInclusion (pureColorCenter z hz)) x = x
  rw [pure_color_ambient]
  simp [chargedRepresentation, hyperchargeCharacter, trivialRepresentation]

theorem native_higgs_color_one (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    smHiggs (pureColorCenter z hz) = 1 := by
  apply LinearEquiv.ext
  intro x
  change higgsRepresentation (ambientInclusion (pureColorCenter z hz)) x = x
  rw [pure_color_ambient]
  simp [higgsRepresentation, hyperchargeCharacter, weakRepresentation]

theorem scale_one_is_identity {V : Type*} [AddCommGroup V] [Module ℂ V] :
    scale (V := V) (1 : ℂˣ) = 1 := by
  ext x
  simp

theorem transported_scalar {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (rho : G →* (V ≃ₗ[ℂ] V)) (e : V ≃ₗ[ℂ] W) (g : G) (a : ℂˣ)
    (h : rho g = scale a) : transportRepresentation rho e g = scale a := by
  apply LinearEquiv.ext
  intro x
  simp [transport_representation_apply, h]

theorem transported_one {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (rho : G →* (V ≃ₗ[ℂ] V)) (e : V ≃ₗ[ℂ] W) (g : G)
    (h : rho g = 1) : transportRepresentation rho e g = 1 := by
  have hs : rho g = scale (1 : ℂˣ) := h.trans scale_one_is_identity.symm
  simpa only [scale_one_is_identity] using transported_scalar rho e g 1 hs

theorem coordinate_dual_scalar {G K : Type*} [Group G] [Fintype K]
    (rho : G →* ((K → ℂ) ≃ₗ[ℂ] (K → ℂ))) (g : G) (a : ℂˣ)
    (h : rho g = scale a) : coordinateDualRepresentation K rho g = scale a⁻¹ := by
  apply transported_scalar
  change contragredient (rho g) = scale a⁻¹
  rw [h]
  apply LinearEquiv.ext
  intro f
  apply LinearMap.ext
  intro x
  simp [contragredient_apply, map_smul]

theorem coordinate_dual_one {G K : Type*} [Group G] [Fintype K]
    (rho : G →* ((K → ℂ) ≃ₗ[ℂ] (K → ℂ))) (g : G)
    (h : rho g = 1) : coordinateDualRepresentation K rho g = 1 := by
  have hs : rho g = scale (1 : ℂˣ) := h.trans scale_one_is_identity.symm
  simpa only [inv_one, scale_one_is_identity] using coordinate_dual_scalar rho g 1 hs

theorem component_quark_color_scalar (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    componentQuark (pureColorCenter z hz) = scale (Unitary.toUnits z) :=
  transported_scalar _ _ _ _ (native_quark_color_scalar z hz)

theorem component_up_color_scalar (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    componentUp (pureColorCenter z hz) = scale ((Unitary.toUnits z)⁻¹) :=
  transported_scalar _ _ _ _ (native_up_color_scalar z hz)

theorem component_down_color_scalar (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    componentDown (pureColorCenter z hz) = scale ((Unitary.toUnits z)⁻¹) :=
  transported_scalar _ _ _ _ (native_down_color_scalar z hz)

theorem physical_even_color_one (z : unitary ℂ) (hz : (z : ℂ)^3 = 1) :
    physicalEvenRepresentation (pureColorCenter z hz) = 1 := by
  have hc : componentConjugateHiggs (pureColorCenter z hz) = 1 := by
    apply transported_one
    change contragredient (smHiggs (pureColorCenter z hz)) = 1
    rw [native_higgs_color_one, map_one]
  apply transported_one
  apply LinearEquiv.ext
  rintro ⟨x,y⟩
  change (componentHiggs (pureColorCenter z hz) x,
    componentConjugateHiggs (pureColorCenter z hz) y) = (x,y)
  rw [show componentHiggs (pureColorCenter z hz) = 1 from native_higgs_color_one z hz, hc]
  rfl

theorem physical_odd_color_scalar (I : Type u) (z : unitary ℂ)
    (hz : (z : ℂ)^3 = 1) (x : OddIndex I → ℂ) (k : OddIndex I) :
    physicalOddRepresentation I (pureColorCenter z hz) x k =
      (((Unitary.toUnits z)^(oddBaryon3 k) : ℂˣ) : ℂ) * x k := by
  have hq := component_quark_color_scalar z hz
  have hu := component_up_color_scalar z hz
  have hd := component_down_color_scalar z hz
  have hl : componentLepton (pureColorCenter z hz) = 1 := native_lepton_color_one z hz
  have he : componentCharged (pureColorCenter z hz) = 1 := native_charged_color_one z hz
  have hqc := coordinate_dual_scalar componentQuark (pureColorCenter z hz) _ hq
  have huc := coordinate_dual_scalar componentUp (pureColorCenter z hz) _ hu
  have hdc := coordinate_dual_scalar componentDown (pureColorCenter z hz) _ hd
  have hlc := coordinate_dual_one componentLepton (pureColorCenter z hz) hl
  have hec : transportRepresentation (contragredient.comp componentCharged)
      scalarDualCoordinates (pureColorCenter z hz) = 1 := by
    apply transported_one
    change contragredient (componentCharged (pureColorCenter z hz)) = 1
    rw [he, map_one]
  rcases k with (⟨k,b⟩ | ⟨k,b⟩)
  · rcases k with (k | k)
    · rcases k with ⟨i,c,a,s⟩
      cases b
      · change componentQuark (pureColorCenter z hz)
          (fun ca => x (.inl (.inl (i,ca.1,ca.2,s),false))) (c,a) =
          (((Unitary.toUnits z)^(1 : ℤ) : ℂˣ) : ℂ) * x (.inl (.inl (i,c,a,s),false))
        rw [zpow_one, hq]
        rfl
      · change coordinateDualRepresentation (Fin 3 × Fin 2) componentQuark
          (pureColorCenter z hz)
          (fun ca => x (.inl (.inl (i,ca.1,ca.2,s),true))) (c,a) =
          (((Unitary.toUnits z)^(-1 : ℤ) : ℂˣ) : ℂ) * x (.inl (.inl (i,c,a,s),true))
        rw [zpow_neg_one, hqc]
        rfl
    · rcases k with ⟨i,a,s⟩
      cases b
      · change componentLepton (pureColorCenter z hz)
          (fun a => x (.inl (.inr (i,a,s),false))) a =
          1 * x (.inl (.inr (i,a,s),false))
        rw [hl]
        simp
      · change coordinateDualRepresentation (Fin 2) componentLepton
          (pureColorCenter z hz) (fun a => x (.inl (.inr (i,a,s),true))) a =
          1 * x (.inl (.inr (i,a,s),true))
        rw [hlc]
        simp
  · rcases k with (k | k)
    · rcases k with ⟨i,c,s⟩
      cases b
      · change componentUp (pureColorCenter z hz)
          (fun c => x (.inr (.inl (i,c,s),false))) c =
          (((Unitary.toUnits z)^(-1 : ℤ) : ℂˣ) : ℂ) * x (.inr (.inl (i,c,s),false))
        rw [zpow_neg_one, hu]
        rfl
      · change coordinateDualRepresentation (Fin 3) componentUp (pureColorCenter z hz)
          (fun c => x (.inr (.inl (i,c,s),true))) c =
          (((Unitary.toUnits z)^(1 : ℤ) : ℂˣ) : ℂ) * x (.inr (.inl (i,c,s),true))
        rw [zpow_one, huc, inv_inv]
        rfl
    · rcases k with (k | k)
      · rcases k with ⟨i,c,s⟩
        cases b
        · change componentDown (pureColorCenter z hz)
            (fun c => x (.inr (.inr (.inl (i,c,s)),false))) c =
            (((Unitary.toUnits z)^(-1 : ℤ) : ℂˣ) : ℂ) * x (.inr (.inr (.inl (i,c,s)),false))
          rw [zpow_neg_one, hd]
          rfl
        · change coordinateDualRepresentation (Fin 3) componentDown (pureColorCenter z hz)
            (fun c => x (.inr (.inr (.inl (i,c,s)),true))) c =
            (((Unitary.toUnits z)^(1 : ℤ) : ℂˣ) : ℂ) * x (.inr (.inr (.inl (i,c,s)),true))
          rw [zpow_one, hdc, inv_inv]
          rfl
      · rcases k with ⟨i,s⟩
        cases b
        · change componentCharged (pureColorCenter z hz)
            (x (.inr (.inr (.inr (i,s)),false))) =
            1 * x (.inr (.inr (.inr (i,s)),false))
          rw [he]
          simp
        · change transportRepresentation (contragredient.comp componentCharged)
            scalarDualCoordinates (pureColorCenter z hz)
            (x (.inr (.inr (.inr (i,s)),true))) =
            1 * x (.inr (.inr (.inr (i,s)),true))
          rw [hec]
          simp

/-- Raw color field-strength matrix components really are center neutral by
the actual adjoint matrix formula; they are not assigned a desired charge by
an invariant-basis certificate. Weak/Abelian curvature is unaffected by pure
color. Antisymmetry/tracelessness restrictions may later be imposed separately. -/
theorem color_strength_center_conjugation (z : unitary ℂ) (hz : (z : ℂ)^3 = 1)
    (X : Matrix (Fin 3) (Fin 3) ℂ) :
    (pureColorCenter z hz).1.val * X *
      ((pureColorCenter z hz).1.val).conjTranspose = X := by
  change Matrix.diagonal (fun _ : Fin 3 => (z : ℂ)) * X *
    (Matrix.diagonal (fun _ : Fin 3 => (z : ℂ))).conjTranspose = X
  rw [Matrix.diagonal_conjTranspose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (z : ℂ) * X i j * star (z : ℂ) = X i j
  have h : (z : ℂ) * star (z : ℂ) = 1 := by
    simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self z
  calc
    (z : ℂ) * X i j * star (z : ℂ) = ((z : ℂ) * star (z : ℂ)) * X i j := by ring
    _ = X i j := by rw [h, one_mul]

end AASCKleinGordon.StructuralSM.OperatorCharge
