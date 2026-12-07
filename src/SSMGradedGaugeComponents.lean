import SSMSpecialUnitaryRestriction
import SSMChargedSMOperations
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Dual.Defs

/-! Canonical component maps for the received fixed chiral load. Color/weak
indices are actual finite tensor coordinates; family and Weyl-spin indices are
spectators. No family count or exterior basis is received as an assumption. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open ActualGauge InvariantTrilinears
open scoped TensorProduct
universe u

def quarkCoordinates : Quark ≃ₗ[ℂ] (Fin 3 × Fin 2 → ℂ) :=
  (TensorProduct.piScalarRight ℂ ℂ Color (Fin 2)).trans {
    toFun := fun x p => x p.2 p.1
    invFun := fun x a c => x (c,a)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem quark_coordinates_pure (c : Color) (w : Doublet) (i : Fin 3) (a : Fin 2) :
    quarkCoordinates (c ⊗ₜ[ℂ] w) (i,a)=c i*w a := by
  simp [quarkCoordinates,TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul,mul_comm]

def dualCoordinates (K : Type u) [Fintype K] :
    Module.Dual ℂ (K → ℂ) ≃ₗ[ℂ] (K → ℂ) := by
  classical
  exact {
    toFun := fun f k => f (Pi.single k 1)
    invFun := fun x => ∑ k : K,x k • LinearMap.proj k
    left_inv := by
      intro f
      apply LinearMap.ext
      intro x
      have hx : ∑ k : K,x k • (Pi.single k (1:ℂ) : K → ℂ)=x := by ext k;simp [Pi.single_apply]
      conv_rhs => rw [← hx]
      simp [map_sum,map_smul,smul_eq_mul,mul_comm]
    right_inv := by intro x;ext k;simp [Pi.single_apply]
    map_add' := by intros;ext k;rfl
    map_smul' := by intros;ext k;rfl }

@[simp] theorem dual_coordinates_apply (K : Type u) [Fintype K] [DecidableEq K]
    (f : Module.Dual ℂ (K → ℂ)) (k : K) : dualCoordinates K f k=f (Pi.single k 1) := by
  unfold dualCoordinates
  apply congrArg f
  ext j
  by_cases h : j=k <;> simp [Pi.single_apply,h]

def transportRepresentation {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : G →* (V ≃ₗ[ℂ] V)) (e : V ≃ₗ[ℂ] W) : G →* (W ≃ₗ[ℂ] W) where
  toFun g := e.symm.trans ((ρ g).trans e)
  map_one' := by ext x;simp
  map_mul' g h := by ext x;simp

@[simp] theorem transport_representation_apply {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : G →* (V ≃ₗ[ℂ] V)) (e : V ≃ₗ[ℂ] W) (g : G) (x : W) :
    transportRepresentation ρ e g x=e (ρ g (e.symm x)) := rfl

def componentQuark := transportRepresentation smQuark quarkCoordinates
def componentUp := transportRepresentation smUp (dualCoordinates (Fin 3))
def componentDown := transportRepresentation smDown (dualCoordinates (Fin 3))
def componentLepton := smLepton
def componentCharged := smCharged
def componentHiggs := smHiggs
def componentConjugateHiggs :=
  transportRepresentation (contragredient.comp smHiggs) (dualCoordinates (Fin 2))

theorem actual_quark_component_square (g : SMGroup) (x : Quark) :
    componentQuark g (quarkCoordinates x)=quarkCoordinates (smQuark g x) := by
  simp [componentQuark]

theorem actual_up_component_square (g : SMGroup) (x : ColorDual) :
    componentUp g (dualCoordinates (Fin 3) x)=dualCoordinates (Fin 3) (smUp g x) := by
  simp [componentUp]

theorem actual_down_component_square (g : SMGroup) (x : ColorDual) :
    componentDown g (dualCoordinates (Fin 3) x)=dualCoordinates (Fin 3) (smDown g x) := by
  simp [componentDown]

def pointwiseRepresentation {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (J : Type*) (ρ : G →* (V ≃ₗ[ℂ] V)) :
    G →* ((J → V) ≃ₗ[ℂ] (J → V)) where
  toFun g := {
    toFun := fun f i => ρ g (f i)
    invFun := fun f i => (ρ g).symm (f i)
    left_inv := by intro f;ext i;simp
    right_inv := by intro f;ext i;simp
    map_add' := by intros;ext i;simp
    map_smul' := by intros;ext i;simp }
  map_one' := by ext f i;simp
  map_mul' g h := by ext f i;simp

def productRepresentation {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : G →* (V ≃ₗ[ℂ] V)) (σ : G →* (W ≃ₗ[ℂ] W)) :
    G →* ((V × W) ≃ₗ[ℂ] (V × W)) where
  toFun g := LinearEquiv.prodCongr (ρ g) (σ g)
  map_one' := by ext x <;> simp
  map_mul' g h := by ext x <;> simp

abbrev FieldTuple (I : Type u) :=
  (I × Fin 2 → Fin 3 × Fin 2 → ℂ) ×
  (I × Fin 2 → Fin 2 → ℂ) × (I × Fin 2 → Fin 3 → ℂ) ×
  (I × Fin 2 → Fin 3 → ℂ) × (I × Fin 2 → ℂ)

abbrev OddIndex (I : Type u) := Sum (ChargedSM.LeftOdd I) (ChargedSM.RightOdd I)

def oddComponentCoordinates (I : Type u) :
    (OddIndex I → ℂ) ≃ₗ[ℂ] (FieldTuple I × FieldTuple I) where
  toFun x := (
    (fun (i,s) (c,a) => x (.inl (.inl (i,c,a,s),false)),
     fun (i,s) a => x (.inl (.inr (i,a,s),false)),
     fun (i,t) c => x (.inr (.inl (i,c,t),false)),
     fun (i,t) c => x (.inr (.inr (.inl (i,c,t)),false)),
     fun (i,t) => x (.inr (.inr (.inr (i,t)),false))),
    (fun (i,s) (c,a) => x (.inl (.inl (i,c,a,s),true)),
     fun (i,s) a => x (.inl (.inr (i,a,s),true)),
     fun (i,t) c => x (.inr (.inl (i,c,t),true)),
     fun (i,t) c => x (.inr (.inr (.inl (i,c,t)),true)),
     fun (i,t) => x (.inr (.inr (.inr (i,t)),true))))
  invFun x := fun
    | .inl (.inl (i,c,a,s),false) => x.1.1 (i,s) (c,a)
    | .inl (.inr (i,a,s),false) => x.1.2.1 (i,s) a
    | .inr (.inl (i,c,t),false) => x.1.2.2.1 (i,t) c
    | .inr (.inr (.inl (i,c,t)),false) => x.1.2.2.2.1 (i,t) c
    | .inr (.inr (.inr (i,t)),false) => x.1.2.2.2.2 (i,t)
    | .inl (.inl (i,c,a,s),true) => x.2.1 (i,s) (c,a)
    | .inl (.inr (i,a,s),true) => x.2.2.1 (i,s) a
    | .inr (.inl (i,c,t),true) => x.2.2.2.1 (i,t) c
    | .inr (.inr (.inl (i,c,t)),true) => x.2.2.2.2.1 (i,t) c
    | .inr (.inr (.inr (i,t)),true) => x.2.2.2.2.2 (i,t)
  left_inv := by
    intro x;funext k
    rcases k with (⟨k,b⟩|⟨k,b⟩) <;> cases b
    · cases k <;> rfl
    · cases k <;> rfl
    · rcases k with (k|k)
      · rfl
      · cases k <;> rfl
    · rcases k with (k|k)
      · rfl
      · cases k <;> rfl
  right_inv := by intro x;rcases x with ⟨⟨q,l,u,d,e⟩,⟨qc,lc,uc,dc,ec⟩⟩;rfl
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def fieldTupleRepresentation (I : Type u) : SMGroup →* (FieldTuple I ≃ₗ[ℂ] FieldTuple I) :=
  productRepresentation (pointwiseRepresentation (I × Fin 2) componentQuark)
    (productRepresentation (pointwiseRepresentation (I × Fin 2) componentLepton)
      (productRepresentation (pointwiseRepresentation (I × Fin 2) componentUp)
        (productRepresentation (pointwiseRepresentation (I × Fin 2) componentDown)
          (pointwiseRepresentation (I × Fin 2) componentCharged))))

/-- Conjugate coordinates are independent dual representation coordinates,
not relations identifying a Grassmann generator with a complex scalar. -/
def coordinateDualRepresentation {G : Type*} [Group G] (K : Type u) [Fintype K]
    (ρ : G →* ((K → ℂ) ≃ₗ[ℂ] (K → ℂ))) : G →* ((K → ℂ) ≃ₗ[ℂ] (K → ℂ)) :=
  transportRepresentation (contragredient.comp ρ) (dualCoordinates K)

def scalarDualCoordinates : Module.Dual ℂ ℂ ≃ₗ[ℂ] ℂ where
  toFun f := f 1
  invFun c := LinearMap.id.smulRight c
  left_inv f := by
    apply LinearMap.ext
    intro x
    change x*f 1=f x
    rw [← smul_eq_mul,← map_smul]
    simp
  right_inv c := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def conjugateFieldTupleRepresentation (I : Type u) : SMGroup →* (FieldTuple I ≃ₗ[ℂ] FieldTuple I) :=
  productRepresentation (pointwiseRepresentation (I × Fin 2)
      (coordinateDualRepresentation (Fin 3 × Fin 2) componentQuark))
    (productRepresentation (pointwiseRepresentation (I × Fin 2)
        (coordinateDualRepresentation (Fin 2) componentLepton))
      (productRepresentation (pointwiseRepresentation (I × Fin 2)
          (coordinateDualRepresentation (Fin 3) componentUp))
        (productRepresentation (pointwiseRepresentation (I × Fin 2)
            (coordinateDualRepresentation (Fin 3) componentDown))
          (pointwiseRepresentation (I × Fin 2)
            (transportRepresentation (contragredient.comp componentCharged) scalarDualCoordinates)))))

def physicalOddRepresentation (I : Type u) :
    SMGroup →* ((OddIndex I → ℂ) ≃ₗ[ℂ] (OddIndex I → ℂ)) :=
  transportRepresentation
    (productRepresentation (fieldTupleRepresentation I) (conjugateFieldTupleRepresentation I))
    (oddComponentCoordinates I).symm

def evenComponentCoordinates : (ChargedSM.EvenIndex → ℂ) ≃ₗ[ℂ] (Doublet × Doublet) where
  toFun x := (fun a => x (.inl a),fun a => x (.inr a))
  invFun x := Sum.elim x.1 x.2
  left_inv x := by funext i;cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def physicalEvenRepresentation :
    SMGroup →* ((ChargedSM.EvenIndex → ℂ) ≃ₗ[ℂ] (ChargedSM.EvenIndex → ℂ)) :=
  transportRepresentation (productRepresentation componentHiggs componentConjugateHiggs)
    evenComponentCoordinates.symm

end AASCKleinGordon.StructuralSM.GradedGauge
