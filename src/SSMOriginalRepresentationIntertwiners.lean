import SSMOriginalSourceFieldComparison

/-! Frozen N2: full original chiral representation maps, extracted from the
same730 cell/whole-source comparison. Four observed role pairs are not full
weak representations. No finished intertwiner, gauge-factor-preservation or
Eq6 premise is introduced. Source authority and original54/239 remain inputs;
the neutral right carrier remains absent and charged colors remain all-left
ColorDual. No full richRcf/If/physical-source classification is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AASC.SMOriginalRepresentationIntertwiners
open AASC.SMOriginalPolynomialRoles AASC.SMOriginalRootedRestrictions
open AASC.SMOriginalSourceFieldComparison
open AASCKleinGordon.StructuralSM
  AASCKleinGordon.StructuralSM.ActualGauge
  AASCKleinGordon.StructuralSM.InvariantTrilinears
  AASCKleinGordon.StructuralSM.GradedGauge
  AASCKleinGordon.StructuralSM.GenerationPacket
  AASCKleinGordon.StructuralSM.ActualLawReception
open scoped TensorProduct Matrix

/-- The existing product of the five actual chiral actions. -/
def cellAction : SMGroup →* (CellFields ≃ₗ[ℂ] CellFields) :=
  productRepresentation smQuark (productRepresentation smLepton
    (productRepresentation smUp (productRepresentation smDown smCharged)))

theorem cell_action_components (g : SMGroup) (x : CellFields) :
    cellAction g x = (smQuark g x.1, smLepton g x.2.1,
      smUp g x.2.2.1, smDown g x.2.2.2.1, smCharged g x.2.2.2.2) := rfl

def constantFields {I : Type} (x : CellFields) : ActualFieldTuple I :=
  (fun _ => x.1, fun _ => x.2.1, fun _ => x.2.2.1,
    fun _ => x.2.2.2.1, fun _ => x.2.2.2.2)

theorem fieldAt_constant {I : Type} (x : CellFields) (i : I) (spin : Fin 2) :
    fieldAt (constantFields x) i spin = x := rfl

theorem fieldAt_action {I : Type} (g : SMGroup) (x : ActualFieldTuple I)
    (i : I) (spin : Fin 2) :
    fieldAt (actualFieldRepresentation I g x) i spin = cellAction g (fieldAt x i spin) := rfl

/-- Local covariance is derived from the actual WHOLE field covariance. -/
theorem native_cell_action {I : Type} (s : NativeSourceComparison I)
    (i : I) (g : SMGroup) (x : CellFields) :
    s.cell i (cellAction g x) = cellAction (s.gauge g) (s.cell i x) := by
  calc
    _ = fieldAt (s.field (actualFieldRepresentation I g (constantFields x)))
        (s.family i) 0 := (s.local_readback _ i 0).symm
    _ = fieldAt (actualFieldRepresentation I (s.gauge g) (s.field (constantFields x)))
        (s.family i) 0 := congrArg (fun y => fieldAt y (s.family i) 0) (s.intertwines g _)
    _ = _ := by rw [fieldAt_action, s.local_readback]; rfl

def roleProject (f : MatterKind) (x : CellFields) : Operand f := selectOperand f (splitCell x)
def zeroOperand (f : MatterKind) : Operand f := roleProject f 0

def roleInsert : (f : MatterKind) → Operand f → CellPorts
  | .neutralWeak, x => (x, (0,0), (0,0), (0,0))
  | .colorlessCharged, x => (0, x, (0,0), (0,0))
  | .coloredUp, x => (0, (0,0), x, (0,0))
  | .coloredDown, x => (0, (0,0), (0,0), x)

def roleEmbed (f : MatterKind) (x : Operand f) : CellFields := mergeCell (roleInsert f x)

theorem cell_role_ext {x y : CellFields}
    (h : ∀ f : MatterKind, roleProject f x = roleProject f y) : x = y := by
  apply cellEquiv.injective
  exact Prod.ext (h .neutralWeak)
    (Prod.ext (h .colorlessCharged) (Prod.ext (h .coloredUp) (h .coloredDown)))

/-- A local working package. Its actual-source constructor below computes
every field/law from730; this record's name does not confer source authority. -/
structure CellComparison where
  gauge : SMGroup ≃* SMGroup
  field : CellFields ≃ₗ[ℂ] CellFields
  role : (f : MatterKind) → Operand f ≃ Operand f
  action_square : ∀ g x, field (cellAction g x) = cellAction (gauge g) (field x)
  role_square : ∀ x f, roleProject f (field x) = role f (roleProject f x)

namespace CellComparison
variable (d : CellComparison)

theorem role_zero (f : MatterKind) : d.role f (zeroOperand f) = zeroOperand f := by
  simpa only [zeroOperand, map_zero] using (d.role_square 0 f).symm

@[simp] theorem neutral_zero : d.role .neutralWeak (0 : ℂ) = (0 : ℂ) := by
  simpa [zeroOperand, roleProject, selectOperand, splitCell] using d.role_zero .neutralWeak
@[simp] theorem charged_zero : d.role .colorlessCharged (0,0) = (0,0) := by
  simpa [zeroOperand, roleProject, selectOperand, splitCell] using d.role_zero .colorlessCharged
@[simp] theorem up_zero : d.role .coloredUp (0,0) = (0,0) := by
  simpa [zeroOperand, roleProject, selectOperand, splitCell] using d.role_zero .coloredUp
@[simp] theorem down_zero : d.role .coloredDown (0,0) = (0,0) := by
  simpa [zeroOperand, roleProject, selectOperand, splitCell] using d.role_zero .coloredDown

theorem role_embed_square (f : MatterKind) (x : Operand f) :
    d.field (roleEmbed f x) = roleEmbed f (d.role f x) := by
  apply cell_role_ext
  intro k
  rw [d.role_square]
  cases f <;> cases k <;>
    simp [roleProject, roleEmbed, roleInsert, selectOperand, split_merge_cell]

/-- Reverse role and action laws are derived, not new input premises. -/
def inverse : CellComparison where
  gauge := d.gauge.symm
  field := d.field.symm
  role := fun f => (d.role f).symm
  action_square := by
    intro g x
    apply d.field.injective
    rw [d.action_square]
    simp
  role_square := by
    intro x f
    apply (d.role f).injective
    simpa only [Equiv.apply_symm_apply, LinearEquiv.apply_symm_apply] using
      (d.role_square (d.field.symm x) f).symm

def comp (e : CellComparison) : CellComparison where
  gauge := d.gauge.trans e.gauge
  field := d.field.trans e.field
  role := fun f => (d.role f).trans (e.role f)
  action_square := by
    intro g x
    change e.field (d.field (cellAction g x)) =
      cellAction (e.gauge (d.gauge g)) (e.field (d.field x))
    rw [d.action_square, e.action_square]
  role_square := by
    intro x f
    change roleProject f (e.field (d.field x)) = e.role f (d.role f (roleProject f x))
    rw [e.role_square, d.role_square]

end CellComparison

/-! Concrete weak exchange in the EXISTING actual gauge group. It is used only
as a mathematical separator of complete chiral blocks, never as an assumption
that a selected weak component is itself an invariant representation. -/
def weakSwapMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0,1; -1,0]

def weakSwapSU : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨weakSwapMatrix, by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [weakSwapMatrix, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · norm_num [weakSwapMatrix, Matrix.det_fin_two]⟩

def weakSwap : SMGroup := (1, weakSwapSU, 1)

theorem weak_swap_zero (x : Doublet) : specialLinearAction 2 weakSwapSU x 0 = x 1 := by
  rw [actual_weak_matrix_action]
  simp [weakSwapSU, weakSwapMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem weak_swap_one (x : Doublet) : specialLinearAction 2 weakSwapSU x 1 = -x 0 := by
  rw [actual_weak_matrix_action]
  simp [weakSwapSU, weakSwapMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem lepton_swap_zero (x : Doublet) : smLepton weakSwap x 0 = x 1 := by
  simpa [smLepton, leptonRepresentation, weighted_apply, hyperchargeCharacter,
    weakRepresentation, ambientInclusion, weakSwap] using weak_swap_zero x

theorem lepton_swap_one (x : Doublet) : smLepton weakSwap x 1 = -x 0 := by
  simpa [smLepton, leptonRepresentation, weighted_apply, hyperchargeCharacter,
    weakRepresentation, ambientInclusion, weakSwap] using weak_swap_one x

theorem quark_swap_zero (x : Quark) (c : Fin 3) :
    quarkCoordinates (smQuark weakSwap x) (c,0) = quarkCoordinates x (c,1) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [smQuark, MonoidHom.comp_apply, quark_pure_tensor, ambientInclusion,
      weakSwap, quark_coordinates_pure, weak_swap_zero]
  | add x y hx hy => simp [map_add, hx, hy]

theorem quark_swap_one (x : Quark) (c : Fin 3) :
    quarkCoordinates (smQuark weakSwap x) (c,1) = -quarkCoordinates x (c,0) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [smQuark, MonoidHom.comp_apply, quark_pure_tensor, ambientInclusion,
      weakSwap, quark_coordinates_pure, weak_swap_one]
  | add x y hx hy => simp [map_add, hx, hy, add_comm]

theorem cell_swap_neutral (x : ℂ) :
    cellAction weakSwap (roleEmbed .neutralWeak x) = roleEmbed .colorlessCharged (-x,0) := by
  apply cell_role_ext
  intro f
  cases f <;> simp [roleProject, selectOperand, cell_action_components, roleEmbed, roleInsert,
    mergeCell, splitCell, lepton_swap_zero, lepton_swap_one, ← Pi.zero_def]

theorem cell_swap_up_left (x : Color) :
    cellAction weakSwap (roleEmbed .coloredUp (x,0)) = roleEmbed .coloredDown (-x,0) := by
  apply cell_role_ext
  intro f
  cases f <;> simp [roleProject, selectOperand, cell_action_components, roleEmbed, roleInsert,
    mergeCell, splitCell, quark_swap_zero, quark_swap_one, ← Pi.zero_def]

theorem cell_swap_down_left (x : Color) :
    cellAction weakSwap (roleEmbed .coloredDown (x,0)) = roleEmbed .coloredUp (x,0) := by
  apply cell_role_ext
  intro f
  cases f <;> simp [roleProject, selectOperand, cell_action_components, roleEmbed, roleInsert,
    mergeCell, splitCell, quark_swap_zero, quark_swap_one, ← Pi.zero_def]

theorem cell_action_up_singlet (g : SMGroup) (x : ColorDual) :
    cellAction g (roleEmbed .coloredUp (0,x)) = roleEmbed .coloredUp (0,smUp g x) := by
  apply cell_role_ext
  intro f
  cases f <;> simp [roleProject, selectOperand, cell_action_components, roleEmbed, roleInsert, mergeCell, splitCell, ← Pi.zero_def]

theorem cell_action_down_singlet (g : SMGroup) (x : ColorDual) :
    cellAction g (roleEmbed .coloredDown (0,x)) = roleEmbed .coloredDown (0,smDown g x) := by
  apply cell_role_ext
  intro f
  cases f <;> simp [roleProject, selectOperand, cell_action_components, roleEmbed, roleInsert, mergeCell, splitCell, ← Pi.zero_def]

theorem cell_action_charged_singlet (g : SMGroup) (x : ℂ) :
    cellAction g (roleEmbed .colorlessCharged (0,x)) =
      roleEmbed .colorlessCharged (0,smCharged g x) := by
  apply cell_role_ext
  intro f
  cases f <;> simp [roleProject, selectOperand, cell_action_components, roleEmbed, roleInsert, mergeCell, splitCell, ← Pi.zero_def]

namespace CellComparison
variable (d : CellComparison)

/-- A source weak exchange separates the two slots in the charged pair. -/
theorem charged_left_has_no_singlet (x : ℂ) :
    (d.field (roleEmbed .colorlessCharged (x,0))).2.2.2.2 = 0 := by
  have h := congrArg (fun y : CellFields => y.2.2.2.2)
    (d.action_square weakSwap (roleEmbed .neutralWeak (-x)))
  rw [cell_swap_neutral] at h
  simp only [d.role_embed_square] at h ⊢
  simpa [roleEmbed, roleInsert, mergeCell, cell_action_components, ← Pi.zero_def] using h

theorem up_left_has_no_singlet (x : Color) :
    (d.field (roleEmbed .coloredUp (x,0))).2.2.1 = 0 := by
  have h := congrArg (fun y : CellFields => y.2.2.1)
    (d.action_square weakSwap (roleEmbed .coloredUp (x,0)))
  rw [cell_swap_up_left] at h
  have hz : smUp (d.gauge weakSwap) ((d.field (roleEmbed .coloredUp (x,0))).2.2.1) = 0 := by
    simp only [d.role_embed_square] at h ⊢
    simpa [roleEmbed, roleInsert, mergeCell, cell_action_components, ← Pi.zero_def] using h.symm
  apply (smUp (d.gauge weakSwap)).injective
  simpa only [map_zero] using hz

theorem down_left_has_no_singlet (x : Color) :
    (d.field (roleEmbed .coloredDown (x,0))).2.2.2.1 = 0 := by
  have h := congrArg (fun y : CellFields => y.2.2.2.1)
    (d.action_square weakSwap (roleEmbed .coloredDown (x,0)))
  rw [cell_swap_down_left] at h
  have hz : smDown (d.gauge weakSwap) ((d.field (roleEmbed .coloredDown (x,0))).2.2.2.1) = 0 := by
    simp only [d.role_embed_square] at h ⊢
    simpa [roleEmbed, roleInsert, mergeCell, cell_action_components, ← Pi.zero_def] using h.symm
  apply (smDown (d.gauge weakSwap)).injective
  simpa only [map_zero] using hz

/-- Target exchange is pulled back through the actual gauge isomorphism.
No claim that that isomorphism fixes the weak factor is needed. -/
theorem up_singlet_has_no_left (x : ColorDual) (c : Fin 3) :
    quarkCoordinates (d.field (roleEmbed .coloredUp (0,x))).1 (c,0) = 0 := by
  have h := congrArg (fun y : CellFields => quarkCoordinates y.1 (c,1))
    (d.action_square (d.gauge.symm weakSwap) (roleEmbed .coloredUp (0,x)))
  have hz : 0 = -quarkCoordinates (d.field (roleEmbed .coloredUp (0,x))).1 (c,0) := by
    rw [cell_action_up_singlet] at h
    simp only [d.role_embed_square] at h ⊢
    simpa [cell_action_components, quark_swap_one, roleEmbed, roleInsert, mergeCell, ← Pi.zero_def] using h
  exact neg_eq_zero.mp hz.symm

theorem down_singlet_has_no_left (x : ColorDual) (c : Fin 3) :
    quarkCoordinates (d.field (roleEmbed .coloredDown (0,x))).1 (c,1) = 0 := by
  have h := congrArg (fun y : CellFields => quarkCoordinates y.1 (c,0))
    (d.action_square (d.gauge.symm weakSwap) (roleEmbed .coloredDown (0,x)))
  have hz : 0 = quarkCoordinates (d.field (roleEmbed .coloredDown (0,x))).1 (c,1) := by
    rw [cell_action_down_singlet] at h
    simp only [d.role_embed_square] at h ⊢
    simpa [cell_action_components, quark_swap_zero, roleEmbed, roleInsert, mergeCell, ← Pi.zero_def] using h
  exact hz.symm

theorem charged_singlet_has_no_left (x : ℂ) :
    (d.field (roleEmbed .colorlessCharged (0,x))).2.1 1 = 0 := by
  have h := congrArg (fun y : CellFields => y.2.1 0)
    (d.action_square (d.gauge.symm weakSwap) (roleEmbed .colorlessCharged (0,x)))
  have hz : 0 = (d.field (roleEmbed .colorlessCharged (0,x))).2.1 1 := by
    rw [cell_action_charged_singlet] at h
    simp only [d.role_embed_square] at h ⊢
    simpa [cell_action_components, lepton_swap_zero, roleEmbed, roleInsert, mergeCell, ← Pi.zero_def] using h
  exact hz.symm

end CellComparison

def quarkIncl : Quark →ₗ[ℂ] CellFields where
  toFun x := (x,0,0,0,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
def leptonIncl : Doublet →ₗ[ℂ] CellFields where
  toFun x := (0,x,0,0,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
def upIncl : ColorDual →ₗ[ℂ] CellFields where
  toFun x := (0,0,x,0,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
def downIncl : ColorDual →ₗ[ℂ] CellFields where
  toFun x := (0,0,0,x,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
def chargedIncl : ℂ →ₗ[ℂ] CellFields where
  toFun x := (0,0,0,0,x)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def quarkProj : CellFields →ₗ[ℂ] Quark where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def leptonProj : CellFields →ₗ[ℂ] Doublet where
  toFun x := x.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def upProj : CellFields →ₗ[ℂ] ColorDual where
  toFun x := x.2.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def downProj : CellFields →ₗ[ℂ] ColorDual where
  toFun x := x.2.2.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def chargedProj : CellFields →ₗ[ℂ] ℂ where
  toFun x := x.2.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem quark_incl_decompose (x : Quark) :
    quarkIncl x = roleEmbed .coloredUp ((fun c => quarkCoordinates x (c,0)),0) +
      roleEmbed .coloredDown ((fun c => quarkCoordinates x (c,1)),0) := by
  apply cell_role_ext
  intro f
  cases f <;> simp [roleProject, splitCell, quarkIncl, roleEmbed, roleInsert, mergeCell, map_add]

theorem lepton_incl_decompose (x : Doublet) :
    leptonIncl x = roleEmbed .neutralWeak (x 0) + roleEmbed .colorlessCharged (x 1,0) := by
  apply cell_role_ext
  intro f
  cases f <;> simp [roleProject, splitCell, leptonIncl, roleEmbed, roleInsert, mergeCell, map_add]

theorem up_incl_role (x : ColorDual) : upIncl x = roleEmbed .coloredUp (0,x) := by
  simp [upIncl, roleEmbed, roleInsert, mergeCell, ← Pi.zero_def]
theorem down_incl_role (x : ColorDual) : downIncl x = roleEmbed .coloredDown (0,x) := by
  simp [downIncl, roleEmbed, roleInsert, mergeCell, ← Pi.zero_def]
theorem charged_incl_role (x : ℂ) : chargedIncl x = roleEmbed .colorlessCharged (0,x) := by
  simp [chargedIncl, roleEmbed, roleInsert, mergeCell, ← Pi.zero_def]

namespace CellComparison
variable (d : CellComparison)

theorem neutral_is_lepton (x : ℂ) :
    d.field (roleEmbed .neutralWeak x) = leptonIncl (d.field (roleEmbed .neutralWeak x)).2.1 := by
  simp only [d.role_embed_square]
  simp [roleEmbed, roleInsert, mergeCell, leptonIncl, ← Pi.zero_def]

theorem charged_left_is_lepton (x : ℂ) :
    d.field (roleEmbed .colorlessCharged (x,0)) =
      leptonIncl (d.field (roleEmbed .colorlessCharged (x,0))).2.1 := by
  have h := d.charged_left_has_no_singlet x
  simp only [d.role_embed_square] at h ⊢
  simp [roleEmbed, roleInsert, mergeCell] at h
  simp [roleEmbed, roleInsert, mergeCell, leptonIncl, h, ← Pi.zero_def]

theorem up_left_is_quark (x : Color) :
    d.field (roleEmbed .coloredUp (x,0)) = quarkIncl (d.field (roleEmbed .coloredUp (x,0))).1 := by
  have h := d.up_left_has_no_singlet x
  simp only [d.role_embed_square] at h ⊢
  simp [roleEmbed, roleInsert, mergeCell] at h
  simp [roleEmbed, roleInsert, mergeCell, quarkIncl, h, ← Pi.zero_def]

theorem down_left_is_quark (x : Color) :
    d.field (roleEmbed .coloredDown (x,0)) = quarkIncl (d.field (roleEmbed .coloredDown (x,0))).1 := by
  have h := d.down_left_has_no_singlet x
  simp only [d.role_embed_square] at h ⊢
  simp [roleEmbed, roleInsert, mergeCell] at h
  simp [roleEmbed, roleInsert, mergeCell, quarkIncl, h, ← Pi.zero_def]

/-- Full tensor and doublet blocks, not invariant scalar weak marginals. -/
theorem preserves_quark (x : Quark) : d.field (quarkIncl x) = quarkIncl (quarkProj (d.field (quarkIncl x))) := by
  have h : d.field (quarkIncl x) =
      quarkIncl (d.field (roleEmbed .coloredUp ((fun c => quarkCoordinates x (c,0)),0))).1 +
      quarkIncl (d.field (roleEmbed .coloredDown ((fun c => quarkCoordinates x (c,1)),0))).1 := by
    conv_lhs => rw [quark_incl_decompose, map_add, d.up_left_is_quark, d.down_left_is_quark]
  simp only [h]
  simp [quarkIncl, quarkProj]

theorem preserves_lepton (x : Doublet) :
    d.field (leptonIncl x) = leptonIncl (leptonProj (d.field (leptonIncl x))) := by
  have h : d.field (leptonIncl x) =
      leptonIncl (d.field (roleEmbed .neutralWeak (x 0))).2.1 +
      leptonIncl (d.field (roleEmbed .colorlessCharged (x 1,0))).2.1 := by
    conv_lhs => rw [lepton_incl_decompose, map_add, d.neutral_is_lepton, d.charged_left_is_lepton]
  simp only [h]
  simp [leptonIncl, leptonProj]

theorem preserves_up (x : ColorDual) : d.field (upIncl x) = upIncl (upProj (d.field (upIncl x))) := by
  have h : (d.role .coloredUp (0,x)).1 = 0 := by
    funext c
    have hh := d.up_singlet_has_no_left x c
    simp only [d.role_embed_square] at hh
    simpa [roleEmbed, roleInsert, mergeCell, ← Pi.zero_def] using hh
  simp only [up_incl_role, d.role_embed_square]
  simp [roleEmbed, roleInsert, mergeCell, upProj, h, ← Pi.zero_def]

theorem preserves_down (x : ColorDual) :
    d.field (downIncl x) = downIncl (downProj (d.field (downIncl x))) := by
  have h : (d.role .coloredDown (0,x)).1 = 0 := by
    funext c
    have hh := d.down_singlet_has_no_left x c
    simp only [d.role_embed_square] at hh
    simpa [roleEmbed, roleInsert, mergeCell, ← Pi.zero_def] using hh
  simp only [down_incl_role, d.role_embed_square]
  simp [roleEmbed, roleInsert, mergeCell, downProj, h, ← Pi.zero_def]

theorem preserves_charged (x : ℂ) :
    d.field (chargedIncl x) = chargedIncl (chargedProj (d.field (chargedIncl x))) := by
  have h : (d.role .colorlessCharged (0,x)).1 = 0 := by
    have hh := d.charged_singlet_has_no_left x
    simp only [d.role_embed_square] at hh
    simpa [roleEmbed, roleInsert, mergeCell, ← Pi.zero_def] using hh
  simp only [charged_incl_role, d.role_embed_square]
  simp [roleEmbed, roleInsert, mergeCell, chargedProj, h, ← Pi.zero_def]

end CellComparison

/-- Algebraic restriction helper. In the actual-source use, both support laws
are THEOREMS above, not additional original hypotheses. -/
def restrictEquiv {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : CellFields ≃ₗ[ℂ] CellFields) (inc : V →ₗ[ℂ] CellFields) (proj : CellFields →ₗ[ℂ] V)
    (hi : ∀ x, proj (inc x) = x)
    (hf : ∀ x, e (inc x) = inc (proj (e (inc x))))
    (hb : ∀ x, e.symm (inc x) = inc (proj (e.symm (inc x)))) : V ≃ₗ[ℂ] V where
  toFun x := proj (e (inc x))
  invFun x := proj (e.symm (inc x))
  left_inv x := by
    change proj (e.symm (inc (proj (e (inc x))))) = x
    rw [← hf x, LinearEquiv.symm_apply_apply, hi]
  right_inv x := by
    change proj (e (inc (proj (e.symm (inc x))))) = x
    rw [← hb x, LinearEquiv.apply_symm_apply, hi]
  map_add' _ _ := by simp only [map_add]
  map_smul' _ _ := by simp only [map_smul, RingHom.id_apply]

theorem quark_incl_action (g : SMGroup) (x : Quark) :
    cellAction g (quarkIncl x) = quarkIncl (smQuark g x) := by
  simp [cell_action_components, quarkIncl]
theorem lepton_incl_action (g : SMGroup) (x : Doublet) :
    cellAction g (leptonIncl x) = leptonIncl (smLepton g x) := by
  simp [cell_action_components, leptonIncl]
theorem up_incl_action (g : SMGroup) (x : ColorDual) :
    cellAction g (upIncl x) = upIncl (smUp g x) := by
  simp [cell_action_components, upIncl]
theorem down_incl_action (g : SMGroup) (x : ColorDual) :
    cellAction g (downIncl x) = downIncl (smDown g x) := by
  simp [cell_action_components, downIncl]
theorem charged_incl_action (g : SMGroup) (x : ℂ) :
    cellAction g (chargedIncl x) = chargedIncl (smCharged g x) := by
  simp [cell_action_components, chargedIncl]

namespace CellComparison
variable (d : CellComparison)

def quarkMap : Quark ≃ₗ[ℂ] Quark := restrictEquiv d.field quarkIncl quarkProj
  (fun _ => rfl) d.preserves_quark d.inverse.preserves_quark
def leptonMap : Doublet ≃ₗ[ℂ] Doublet := restrictEquiv d.field leptonIncl leptonProj
  (fun _ => rfl) d.preserves_lepton d.inverse.preserves_lepton
def upMap : ColorDual ≃ₗ[ℂ] ColorDual := restrictEquiv d.field upIncl upProj
  (fun _ => rfl) d.preserves_up d.inverse.preserves_up
def downMap : ColorDual ≃ₗ[ℂ] ColorDual := restrictEquiv d.field downIncl downProj
  (fun _ => rfl) d.preserves_down d.inverse.preserves_down
def chargedMap : ℂ ≃ₗ[ℂ] ℂ := restrictEquiv d.field chargedIncl chargedProj
  (fun _ => rfl) d.preserves_charged d.inverse.preserves_charged

theorem quark_intertwines (g : SMGroup) (x : Quark) :
    d.quarkMap (smQuark g x) = smQuark (d.gauge g) (d.quarkMap x) := by
  change quarkProj (d.field (quarkIncl (smQuark g x))) =
    smQuark (d.gauge g) (quarkProj (d.field (quarkIncl x)))
  calc
    _ = quarkProj (d.field (cellAction g (quarkIncl x))) := by rw [quark_incl_action]
    _ = quarkProj (cellAction (d.gauge g) (d.field (quarkIncl x))) :=
      congrArg quarkProj (d.action_square g _)
    _ = _ := rfl

theorem lepton_intertwines (g : SMGroup) (x : Doublet) :
    d.leptonMap (smLepton g x) = smLepton (d.gauge g) (d.leptonMap x) := by
  change leptonProj (d.field (leptonIncl (smLepton g x))) =
    smLepton (d.gauge g) (leptonProj (d.field (leptonIncl x)))
  calc
    _ = leptonProj (d.field (cellAction g (leptonIncl x))) := by rw [lepton_incl_action]
    _ = leptonProj (cellAction (d.gauge g) (d.field (leptonIncl x))) :=
      congrArg leptonProj (d.action_square g _)
    _ = _ := rfl

theorem up_intertwines (g : SMGroup) (x : ColorDual) :
    d.upMap (smUp g x) = smUp (d.gauge g) (d.upMap x) := by
  change upProj (d.field (upIncl (smUp g x))) =
    smUp (d.gauge g) (upProj (d.field (upIncl x)))
  calc
    _ = upProj (d.field (cellAction g (upIncl x))) := by rw [up_incl_action]
    _ = upProj (cellAction (d.gauge g) (d.field (upIncl x))) := congrArg upProj (d.action_square g _)
    _ = _ := rfl

theorem down_intertwines (g : SMGroup) (x : ColorDual) :
    d.downMap (smDown g x) = smDown (d.gauge g) (d.downMap x) := by
  change downProj (d.field (downIncl (smDown g x))) =
    smDown (d.gauge g) (downProj (d.field (downIncl x)))
  calc
    _ = downProj (d.field (cellAction g (downIncl x))) := by rw [down_incl_action]
    _ = downProj (cellAction (d.gauge g) (d.field (downIncl x))) := congrArg downProj (d.action_square g _)
    _ = _ := rfl

theorem charged_intertwines (g : SMGroup) (x : ℂ) :
    d.chargedMap (smCharged g x) = smCharged (d.gauge g) (d.chargedMap x) := by
  change chargedProj (d.field (chargedIncl (smCharged g x))) =
    smCharged (d.gauge g) (chargedProj (d.field (chargedIncl x)))
  calc
    _ = chargedProj (d.field (cellAction g (chargedIncl x))) := by rw [charged_incl_action]
    _ = chargedProj (cellAction (d.gauge g) (d.field (chargedIncl x))) :=
      congrArg chargedProj (d.action_square g _)
    _ = _ := rfl

theorem quark_inverse (x : Quark) : d.inverse.quarkMap x = d.quarkMap.symm x := rfl
theorem lepton_inverse (x : Doublet) : d.inverse.leptonMap x = d.leptonMap.symm x := rfl
theorem up_inverse (x : ColorDual) : d.inverse.upMap x = d.upMap.symm x := rfl
theorem down_inverse (x : ColorDual) : d.inverse.downMap x = d.downMap.symm x := rfl
theorem charged_inverse (x : ℂ) : d.inverse.chargedMap x = d.chargedMap.symm x := rfl

theorem quark_composition (e : CellComparison) (x : Quark) :
    (d.comp e).quarkMap x = e.quarkMap (d.quarkMap x) :=
  congrArg (fun y => quarkProj (e.field y)) (d.preserves_quark x)
theorem lepton_composition (e : CellComparison) (x : Doublet) :
    (d.comp e).leptonMap x = e.leptonMap (d.leptonMap x) :=
  congrArg (fun y => leptonProj (e.field y)) (d.preserves_lepton x)
theorem up_composition (e : CellComparison) (x : ColorDual) :
    (d.comp e).upMap x = e.upMap (d.upMap x) :=
  congrArg (fun y => upProj (e.field y)) (d.preserves_up x)
theorem down_composition (e : CellComparison) (x : ColorDual) :
    (d.comp e).downMap x = e.downMap (d.downMap x) :=
  congrArg (fun y => downProj (e.field y)) (d.preserves_down x)
theorem charged_composition (e : CellComparison) (x : ℂ) :
    (d.comp e).chargedMap x = e.chargedMap (d.chargedMap x) :=
  congrArg (fun y => chargedProj (e.field y)) (d.preserves_charged x)

end CellComparison

theorem cell_decompose (x : CellFields) :
    x = quarkIncl x.1 + leptonIncl x.2.1 + upIncl x.2.2.1 +
      downIncl x.2.2.2.1 + chargedIncl x.2.2.2.2 := by
  simp [quarkIncl, leptonIncl, upIncl, downIncl, chargedIncl]

abbrev LeftLinearPort := Sum (Doublet ≃ₗ[ℂ] Doublet) (Quark ≃ₗ[ℂ] Quark)
abbrev RightLinearPort := Option (Sum (ℂ ≃ₗ[ℂ] ℂ) (ColorDual ≃ₗ[ℂ] ColorDual))

def LeftIntertwining (γ : SMGroup ≃* SMGroup) :
    LeftLinearPort → CurrentMatter.LeftActionPort → Prop
  | .inl e, .inl ρ => ∀ g x, e (ρ g x) = ρ (γ g) (e x)
  | .inr e, .inr ρ => ∀ g x, e (ρ g x) = ρ (γ g) (e x)
  | _, _ => False

def RightIntertwining (γ : SMGroup ≃* SMGroup) :
    RightLinearPort → CurrentMatter.RightActionPort → Prop
  | none, none => True
  | some (.inl e), some (.inl ρ) => ∀ g x, e (ρ g x) = ρ (γ g) (e x)
  | some (.inr e), some (.inr ρ) => ∀ g x, e (ρ g x) = ρ (γ g) (e x)
  | _, _ => False

namespace CellComparison
variable (d : CellComparison)

theorem quark_graph (x : Quark) : d.field (quarkIncl x) = quarkIncl (d.quarkMap x) := d.preserves_quark x
theorem lepton_graph (x : Doublet) : d.field (leptonIncl x) = leptonIncl (d.leptonMap x) := d.preserves_lepton x
theorem up_graph (x : ColorDual) : d.field (upIncl x) = upIncl (d.upMap x) := d.preserves_up x
theorem down_graph (x : ColorDual) : d.field (downIncl x) = downIncl (d.downMap x) := d.preserves_down x
theorem charged_graph (x : ℂ) : d.field (chargedIncl x) = chargedIncl (d.chargedMap x) := d.preserves_charged x

/-- All extracted maps reconstruct the SAME actual normalized cell map. -/
theorem field_graph (x : CellFields) :
    d.field x = (d.quarkMap x.1, d.leptonMap x.2.1, d.upMap x.2.2.1,
      d.downMap x.2.2.2.1, d.chargedMap x.2.2.2.2) := by
  have h := congrArg d.field (cell_decompose x)
  simp only [map_add, d.quark_graph, d.lepton_graph, d.up_graph, d.down_graph, d.charged_graph] at h
  simpa [quarkIncl, leptonIncl, upIncl, downIncl, chargedIncl] using h

theorem extracted_role_square (x : CellFields) (f : MatterKind) :
    roleProject f (d.quarkMap x.1, d.leptonMap x.2.1, d.upMap x.2.2.1,
      d.downMap x.2.2.2.1, d.chargedMap x.2.2.2.2) = d.role f (roleProject f x) :=
  (congrArg (roleProject f) (d.field_graph x)).symm.trans (d.role_square x f)

/-- Nonidentity is not replaced by equality of the four role observations. -/
theorem nonidentity_retained (x : CellFields) (h : d.field x ≠ x) :
    d.quarkMap x.1 ≠ x.1 ∨ d.leptonMap x.2.1 ≠ x.2.1 ∨
      d.upMap x.2.2.1 ≠ x.2.2.1 ∨ d.downMap x.2.2.2.1 ≠ x.2.2.2.1 ∨
      d.chargedMap x.2.2.2.2 ≠ x.2.2.2.2 := by
  by_contra hn
  have hs : d.quarkMap x.1 = x.1 ∧ d.leptonMap x.2.1 = x.2.1 ∧
      d.upMap x.2.2.1 = x.2.2.1 ∧ d.downMap x.2.2.2.1 = x.2.2.2.1 ∧
      d.chargedMap x.2.2.2.2 = x.2.2.2.2 := by simpa only [not_or, not_not] using hn
  apply h
  rw [d.field_graph, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]

def leftPort : MatterKind → LeftLinearPort
  | .neutralWeak | .colorlessCharged => .inl d.leptonMap
  | .coloredUp | .coloredDown => .inr d.quarkMap

def rightPort : MatterKind → RightLinearPort
  | .neutralWeak => none
  | .colorlessCharged => some (.inl d.chargedMap)
  | .coloredUp => some (.inr d.upMap)
  | .coloredDown => some (.inr d.downMap)

theorem actual_left_intertwiner (f : MatterKind) :
    LeftIntertwining d.gauge (d.leftPort f) (CurrentMatter.leftActionPort f) := by
  cases f <;> first | exact d.lepton_intertwines | exact d.quark_intertwines

theorem actual_right_intertwiner (f : MatterKind) :
    RightIntertwining d.gauge (d.rightPort f) (CurrentMatter.rightActionPort f) := by
  cases f
  · exact True.intro
  · exact d.charged_intertwines
  · exact d.up_intertwines
  · exact d.down_intertwines

theorem neutral_right_absent : d.rightPort .neutralWeak = none := rfl

end CellComparison


/-- Mathematical family infrastructure. The actual-source constructor below
derives every cell and its uniform gauge from one original comparison. -/
structure ComparisonFamily (I : Type) where
  family : I ≃ I
  gauge : SMGroup ≃* SMGroup
  cells : I → CellComparison
  gauge_readback : ∀ i, (cells i).gauge = gauge

namespace ComparisonFamily
variable {I : Type} (s : ComparisonFamily I)

def inverse : ComparisonFamily I where
  family := s.family.symm
  gauge := s.gauge.symm
  cells := fun j => (s.cells (s.family.symm j)).inverse
  gauge_readback := by
    intro j
    change (s.cells (s.family.symm j)).gauge.symm = s.gauge.symm
    rw [s.gauge_readback]

def comp (t : ComparisonFamily I) : ComparisonFamily I where
  family := s.family.trans t.family
  gauge := s.gauge.trans t.gauge
  cells := fun i => (s.cells i).comp (t.cells (s.family i))
  gauge_readback := by
    intro i
    change (s.cells i).gauge.trans (t.cells (s.family i)).gauge = s.gauge.trans t.gauge
    rw [s.gauge_readback, t.gauge_readback]

/-- The target cell is evaluated at the actually transported family. -/
theorem quark_composition (t : ComparisonFamily I) (i : I) (x : Quark) :
    ((s.comp t).cells i).quarkMap x = (t.cells (s.family i)).quarkMap ((s.cells i).quarkMap x) :=
  (s.cells i).quark_composition (t.cells (s.family i)) x
theorem lepton_composition (t : ComparisonFamily I) (i : I) (x : Doublet) :
    ((s.comp t).cells i).leptonMap x = (t.cells (s.family i)).leptonMap ((s.cells i).leptonMap x) :=
  (s.cells i).lepton_composition (t.cells (s.family i)) x
theorem up_composition (t : ComparisonFamily I) (i : I) (x : ColorDual) :
    ((s.comp t).cells i).upMap x = (t.cells (s.family i)).upMap ((s.cells i).upMap x) :=
  (s.cells i).up_composition (t.cells (s.family i)) x
theorem down_composition (t : ComparisonFamily I) (i : I) (x : ColorDual) :
    ((s.comp t).cells i).downMap x = (t.cells (s.family i)).downMap ((s.cells i).downMap x) :=
  (s.cells i).down_composition (t.cells (s.family i)) x
theorem charged_composition (t : ComparisonFamily I) (i : I) (x : ℂ) :
    ((s.comp t).cells i).chargedMap x = (t.cells (s.family i)).chargedMap ((s.cells i).chargedMap x) :=
  (s.cells i).charged_composition (t.cells (s.family i)) x

theorem quark_roundtrip (i : I) (x : Quark) :
    (s.inverse.cells (s.family i)).quarkMap ((s.cells i).quarkMap x) = x := by
  simp only [inverse, Equiv.symm_apply_apply, CellComparison.quark_inverse, LinearEquiv.symm_apply_apply]
theorem lepton_roundtrip (i : I) (x : Doublet) :
    (s.inverse.cells (s.family i)).leptonMap ((s.cells i).leptonMap x) = x := by
  simp only [inverse, Equiv.symm_apply_apply, CellComparison.lepton_inverse, LinearEquiv.symm_apply_apply]
theorem up_roundtrip (i : I) (x : ColorDual) :
    (s.inverse.cells (s.family i)).upMap ((s.cells i).upMap x) = x := by
  simp only [inverse, Equiv.symm_apply_apply, CellComparison.up_inverse, LinearEquiv.symm_apply_apply]
theorem down_roundtrip (i : I) (x : ColorDual) :
    (s.inverse.cells (s.family i)).downMap ((s.cells i).downMap x) = x := by
  simp only [inverse, Equiv.symm_apply_apply, CellComparison.down_inverse, LinearEquiv.symm_apply_apply]
theorem charged_roundtrip (i : I) (x : ℂ) :
    (s.inverse.cells (s.family i)).chargedMap ((s.cells i).chargedMap x) = x := by
  simp only [inverse, Equiv.symm_apply_apply, CellComparison.charged_inverse, LinearEquiv.symm_apply_apply]

end ComparisonFamily

namespace SourceBinding
open AASC.SMOriginalSourceFieldComparison.SourceBinding
open AASC.SMOriginalRootedChain AASC.SMOriginalOldNativeIncidence
open AASC.SMOriginalMarkedRoleIncidence AASC.SMOriginalCouplingQuotient
  AASC.SMOriginalCouplingBinding AASC.SMA5 AASC.SMA6 AASC.SMChargeAttachment
  AASC.SMOriginalBridgeWitnessReduction AASC.SMOriginalNativeSourceBinding
  AASC.SMOriginalJointSourceBridge AASC.SMOriginalNeutralSourceInputs
  AASC.SMOriginalNeutralInventory AASC.SMOriginalNeutralCanonicalCore
  AASC.SMOriginalNeutralContextTransport AASC.SMOriginalNeutralReceipt
  AASC.SMOriginalNeutralField
open AASCKleinGordon.StructuralSM.ActualLawReception
  AASCKleinGordon.StructuralSM.LocalLaw

variable {I : Type} {U : Type} {D : U} {y : OriginalYD U D}
  {b : BaselineTypes y} {vs : VacuumSchema y b} {v : VacuumContext vs}
  {assemble : (t : OriginalFiniteTest y) → OriginalAssembly t → SourceLedger y.roles y.target}
  {m : SourceModules y} {red : ReductionData y b vs v assemble} {rs : ResidualSchema red}
  {src : SourceCandidate m red rs} {d : DeformationInput src}
  {o : OriginalOrderInput d} {a : OriginalBridgeInput o}
  {owner : y.a1.Presentation y.target} {entry : SourceEntry y owner}
  [Fintype I] [DecidableEq I] {z : EdgePhases I} {p : OriginalFamilyParameters}
  {formed : entry.CopyDomain I z p} {F : OldFixedTarget} {T H : Type}
  {marking : T ≃ I}
  (old : CompleteSource (a := a) (entry := entry) (z := z) (p := p) (formed := formed))
  (q : OriginalQuotientOutputs F T)
  (betaSource : OriginalBetaVertex old q marking H)
  {V₀ V₁ C₀ C₁ G₀ G₁ : Type}
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup C₀] [Module ℂ C₀] [AddCommGroup C₁] [Module ℂ C₁]
  [Group G₀] [Group G₁]


variable {rows : OriginalBetaPayload (a := a) (F := F) (T := T) (I := I) (y := y)}
  (endpoints : OriginalFieldEndpoints (V₀ := V₀) (V₁ := V₁) (C₀ := C₀) (C₁ := C₁)
    (G₀ := G₀) (G₁ := G₁) old rows)
  (comparison : OriginalOperationComparison old endpoints)

/-- Local role law derived from the independently fixed original endpoint
readers and actual whole-field comparison, not a new block assumption. -/
theorem original_local_role (i : I) (x : CellFields) (f : MatterKind) :
    roleProject f ((nativeComparison old endpoints comparison).cell i x) =
      comparison.role i f (roleProject f x) := by
  have h := original_endpoint_role_square old endpoints comparison (constantFields x) i 0 f
  rw [NativeSourceComparison.whole_field_port_square] at h
  rw [target_endpoint_reader_is_original, source_endpoint_reader_is_original] at h
  change roleProject f (fieldAt ((nativeComparison old endpoints comparison).field (constantFields x))
      ((nativeComparison old endpoints comparison).family i) 0) =
    comparison.role i f (roleProject f x) at h
  rw [NativeSourceComparison.local_readback] at h
  exact h

/-- This package is an OUTPUT of the SAME received original comparison.
No independently supplied native field map or finished intertwiner is used. -/
def originalCell (i : I) : CellComparison where
  gauge := (nativeComparison old endpoints comparison).gauge
  field := (nativeComparison old endpoints comparison).cell i
  role := comparison.role i
  action_square := native_cell_action (nativeComparison old endpoints comparison) i
  role_square := original_local_role old endpoints comparison i

theorem original_cell_map (i : I) :
    (originalCell old endpoints comparison i).field = normalizedCell old endpoints comparison i := rfl

theorem original_gauge_map (i : I) :
    (originalCell old endpoints comparison i).gauge = normalizedGauge old endpoints comparison := rfl

/-- The actual full Doublet/Quark and right singlet ports, at the existing
original source hypotheses and original all-left convention. -/
theorem actual_original_intertwiners (i : I) (f : MatterKind) :
    LeftIntertwining (normalizedGauge old endpoints comparison)
        ((originalCell old endpoints comparison i).leftPort f) (CurrentMatter.leftActionPort f) ∧
      RightIntertwining (normalizedGauge old endpoints comparison)
        ((originalCell old endpoints comparison i).rightPort f) (CurrentMatter.rightActionPort f) :=
  ⟨(originalCell old endpoints comparison i).actual_left_intertwiner f,
    (originalCell old endpoints comparison i).actual_right_intertwiner f⟩

theorem original_role_transport_retained (i : I) (x : CellFields) (f : MatterKind) :
    let d := originalCell old endpoints comparison i
    roleProject f (d.quarkMap x.1, d.leptonMap x.2.1, d.upMap x.2.2.1,
      d.downMap x.2.2.2.1, d.chargedMap x.2.2.2.2) = comparison.role i f (roleProject f x) :=
  (originalCell old endpoints comparison i).extracted_role_square x f

theorem raw_cell_intertwiner_graph (i : I) (x : C₀) :
    let d := originalCell old endpoints comparison i
    let y := endpoints.sourceCellChart i x
    (d.quarkMap y.1, d.leptonMap y.2.1, d.upMap y.2.2.1,
      d.downMap y.2.2.2.1, d.chargedMap y.2.2.2.2) =
        endpoints.targetCellChart (comparison.family i) (comparison.cell i x) :=
  ((originalCell old endpoints comparison i).field_graph _).symm.trans
    (original_cell_graph_readback old endpoints comparison i x)

theorem original_neutral_right_absent (i : I) :
    (originalCell old endpoints comparison i).rightPort .neutralWeak = none := rfl

def originalFamily : ComparisonFamily I where
  family := comparison.family
  gauge := normalizedGauge old endpoints comparison
  cells := originalCell old endpoints comparison
  gauge_readback := fun _ => rfl

theorem original_family_root : (originalFamily old endpoints comparison).family rows.nativeFamily = rows.nativeFamily :=
  comparison.original_root

theorem original_family_uniform_gauge (i : I) :
    ((originalFamily old endpoints comparison).cells i).gauge = normalizedGauge old endpoints comparison := rfl

end SourceBinding

end AASC.SMOriginalRepresentationIntertwiners
