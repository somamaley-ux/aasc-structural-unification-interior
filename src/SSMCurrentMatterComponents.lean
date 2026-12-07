import SSMActualWeylSourceLawReception

/-! Actual current fixed-load cell coordinates, CSP-S sections 6.2-6.3.
The four kinds reorganize the received Q/L/u^c/d^c/e^c component carrier.
They are not four invariant weak subrepresentations.  The entire actual action
is transported through a proved coordinate equivalence, including conjugate
and spin slots.  The neutral kind has no right-handed slot in this load.
No old complete FCGS record, original admission or Lorentz-spinor equivalence
is assumed or inferred. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASCKleinGordon.StructuralSM.CurrentMatter
open ActualLawReception ActualGauge GradedGauge

variable (I : Type)

def LeftColor : MatterKind → Type
  | .neutralWeak | .colorlessCharged => Unit
  | .coloredUp | .coloredDown => Fin 3

def RightColor : MatterKind → Type
  | .neutralWeak => Empty
  | .colorlessCharged => Unit
  | .coloredUp | .coloredDown => Fin 3

abbrev LeftIndex := (kind : MatterKind) × (I × LeftColor kind × Fin 2)
abbrev RightIndex := (kind : MatterKind) × (I × RightColor kind × Fin 2)

def leftToCurrent : ChargedSM.LeftComponent I → LeftIndex I
  | .inl (i,c,a,s) => if a=0 then ⟨.coloredUp,i,c,s⟩ else ⟨.coloredDown,i,c,s⟩
  | .inr (i,a,s) => if a=0 then ⟨.neutralWeak,i,(),s⟩ else ⟨.colorlessCharged,i,(),s⟩

def currentToLeft : LeftIndex I → ChargedSM.LeftComponent I
  | ⟨.neutralWeak,i,_,s⟩ => .inr (i,0,s)
  | ⟨.colorlessCharged,i,_,s⟩ => .inr (i,1,s)
  | ⟨.coloredUp,i,c,s⟩ => .inl (i,c,0,s)
  | ⟨.coloredDown,i,c,s⟩ => .inl (i,c,1,s)

def leftIndexEquiv : ChargedSM.LeftComponent I ≃ LeftIndex I where
  toFun := leftToCurrent I
  invFun := currentToLeft I
  left_inv x := by
    rcases x with ⟨i,c,a,s⟩ | ⟨i,a,s⟩ <;> fin_cases a <;>
      simp [leftToCurrent,currentToLeft]
  right_inv x := by
    rcases x with ⟨kind,i,c,s⟩
    cases kind <;> cases c <;> simp [leftToCurrent,currentToLeft]

def rightToCurrent : ChargedSM.RightComponent I → RightIndex I
  | .inl (i,c,s) => ⟨.coloredUp,i,c,s⟩
  | .inr (.inl (i,c,s)) => ⟨.coloredDown,i,c,s⟩
  | .inr (.inr (i,s)) => ⟨.colorlessCharged,i,(),s⟩

def currentToRight : RightIndex I → ChargedSM.RightComponent I
  | ⟨.neutralWeak,_,c,_⟩ => nomatch c
  | ⟨.colorlessCharged,i,_,s⟩ => .inr (.inr (i,s))
  | ⟨.coloredUp,i,c,s⟩ => .inl (i,c,s)
  | ⟨.coloredDown,i,c,s⟩ => .inr (.inl (i,c,s))

def rightIndexEquiv : ChargedSM.RightComponent I ≃ RightIndex I where
  toFun := rightToCurrent I
  invFun := currentToRight I
  left_inv x := by
    rcases x with x | x
    · rcases x with ⟨i,c,s⟩; rfl
    · rcases x with x | x
      · rcases x with ⟨i,c,s⟩; rfl
      · rcases x with ⟨i,s⟩; rfl
  right_inv x := by
    rcases x with ⟨kind,i,c,s⟩
    cases kind <;> cases c <;> rfl

abbrev OddIndex := Sum (LeftIndex I × Bool) (RightIndex I × Bool)

def oddIndexEquiv : GradedGauge.OddIndex I ≃ OddIndex I :=
  Equiv.sumCongr (Equiv.prodCongr (leftIndexEquiv I) (Equiv.refl Bool))
    (Equiv.prodCongr (rightIndexEquiv I) (Equiv.refl Bool))

def oddCoordinates : (GradedGauge.OddIndex I → ℂ) ≃ₗ[ℂ] (OddIndex I → ℂ) where
  toFun x k := x ((oddIndexEquiv I).symm k)
  invFun x k := x (oddIndexEquiv I k)
  left_inv x := by funext k; simp
  right_inv x := by funext k; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def actualRepresentation [Fintype I] : SMGroup →* ((OddIndex I → ℂ) ≃ₗ[ℂ] (OddIndex I → ℂ)) :=
  transportRepresentation (physicalOddRepresentation I) (oddCoordinates I)

theorem actual_action_coordinate_square [Fintype I] (g : SMGroup)
    (x : GradedGauge.OddIndex I → ℂ) :
    actualRepresentation I g (oddCoordinates I x)=oddCoordinates I (physicalOddRepresentation I g x) := by
  simp [actualRepresentation,transport_representation_apply]

theorem actual_neutral_slot (x : GradedGauge.OddIndex I → ℂ) (i : I) (s : Fin 2) (b : Bool) :
    oddCoordinates I x (.inl (⟨.neutralWeak,i,(),s⟩,b))=x (.inl ((.inr (i,0,s)),b)) := rfl

theorem actual_charged_left_slot (x : GradedGauge.OddIndex I → ℂ) (i : I) (s : Fin 2) (b : Bool) :
    oddCoordinates I x (.inl (⟨.colorlessCharged,i,(),s⟩,b))=x (.inl ((.inr (i,1,s)),b)) := rfl

theorem actual_up_left_slot (x : GradedGauge.OddIndex I → ℂ) (i : I) (c : Fin 3) (s : Fin 2) (b : Bool) :
    oddCoordinates I x (.inl (⟨.coloredUp,i,c,s⟩,b))=x (.inl ((.inl (i,c,0,s)),b)) := rfl

theorem actual_down_left_slot (x : GradedGauge.OddIndex I → ℂ) (i : I) (c : Fin 3) (s : Fin 2) (b : Bool) :
    oddCoordinates I x (.inl (⟨.coloredDown,i,c,s⟩,b))=x (.inl ((.inl (i,c,1,s)),b)) := rfl

theorem actual_up_conjugate_slot (x : GradedGauge.OddIndex I → ℂ) (i : I) (c : Fin 3) (s : Fin 2) (b : Bool) :
    oddCoordinates I x (.inr (⟨.coloredUp,i,c,s⟩,b))=x (.inr ((.inl (i,c,s)),b)) := rfl

theorem actual_down_conjugate_slot (x : GradedGauge.OddIndex I → ℂ) (i : I) (c : Fin 3) (s : Fin 2) (b : Bool) :
    oddCoordinates I x (.inr (⟨.coloredDown,i,c,s⟩,b))=x (.inr ((.inr (.inl (i,c,s))),b)) := rfl

theorem actual_charged_conjugate_slot (x : GradedGauge.OddIndex I → ℂ) (i : I) (s : Fin 2) (b : Bool) :
    oddCoordinates I x (.inr (⟨.colorlessCharged,i,(),s⟩,b))=x (.inr ((.inr (.inr (i,s))),b)) := rfl

theorem no_right_neutral_slot (r : RightIndex I) : r.1≠.neutralWeak := by
  rcases r with ⟨kind,i,c,s⟩
  cases kind with
  | neutralWeak => exact Empty.elim c
  | colorlessCharged => simp
  | coloredUp => simp
  | coloredDown => simp

end AASCKleinGordon.StructuralSM.CurrentMatter
