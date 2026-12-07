import SSMCurrentMatterComponents

/-! Typed representation/charge ports of the current fixed-load restriction.
The homomorphisms are the actual existing actions,not desired action axioms.
Each left port retains its ENTIRE weak doublet. Its selected component is
display data in the proved component equivalence,not an invariant subspace.
The charge normalization/table is received at this branch;this does not derive
original standing charge probes or add a right-handed neutral carrier. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASCKleinGordon.StructuralSM.CurrentMatter
open ActualLawReception ActualGauge GradedGauge InvariantTrilinears LocalLaw

def leftSpecies : MatterKind → ChiralSpecies
  | .neutralWeak | .colorlessCharged => .leptonDoublet
  | .coloredUp | .coloredDown => .quarkDoublet

def rightSpecies : MatterKind → Option ChiralSpecies
  | .neutralWeak => none
  | .colorlessCharged => some .chargedConjugate
  | .coloredUp => some .upConjugate
  | .coloredDown => some .downConjugate

def weakComponent : MatterKind → Fin 2
  | .neutralWeak | .coloredUp => 0
  | .colorlessCharged | .coloredDown => 1

abbrev LeftActionPort :=
  Sum (SMGroup →* (Doublet ≃ₗ[ℂ] Doublet)) (SMGroup →* (Quark ≃ₗ[ℂ] Quark))

abbrev RightActionPort :=
  Option (Sum (SMGroup →* (ℂ ≃ₗ[ℂ] ℂ)) (SMGroup →* (ColorDual ≃ₗ[ℂ] ColorDual)))

def leftActionPort : MatterKind → LeftActionPort
  | .neutralWeak | .colorlessCharged => .inl smLepton
  | .coloredUp | .coloredDown => .inr smQuark

def rightActionPort : MatterKind → RightActionPort
  | .neutralWeak => none
  | .colorlessCharged => some (.inl smCharged)
  | .coloredUp => some (.inr smUp)
  | .coloredDown => some (.inr smDown)

theorem actual_left_action_charge_port (kind : MatterKind) :
    leftActionPort kind = match kind with
      | .neutralWeak | .colorlessCharged => .inl
          ((weighted weakRepresentation (hyperchargeCharacter (hypercharge (leftSpecies kind)))).comp ambientInclusion)
      | .coloredUp | .coloredDown => .inr
          ((weighted unweightedQuark (hyperchargeCharacter (hypercharge (leftSpecies kind)))).comp ambientInclusion) := by
  cases kind <;> rfl

theorem actual_right_action_charge_port (kind : MatterKind) :
    rightActionPort kind = match kind with
      | .neutralWeak => none
      | .colorlessCharged => some (.inl
          ((weighted (trivialRepresentation (G:=Gauge) (V:=ℂ))
            (hyperchargeCharacter (hypercharge .chargedConjugate))).comp ambientInclusion))
      | .coloredUp => some (.inr
          ((weighted (contragredient.comp colorRepresentation)
            (hyperchargeCharacter (hypercharge .upConjugate))).comp ambientInclusion))
      | .coloredDown => some (.inr
          ((weighted (contragredient.comp colorRepresentation)
            (hyperchargeCharacter (hypercharge .downConjugate))).comp ambientInclusion)) := by
  cases kind <;> rfl

instance leftColorFintype (kind : MatterKind) : Fintype (LeftColor kind) := by
  cases kind <;> dsimp [LeftColor] <;> exact inferInstance

instance rightColorFintype (kind : MatterKind) : Fintype (RightColor kind) := by
  cases kind <;> dsimp [RightColor] <;> exact inferInstance

theorem actual_left_color_dimension_port (kind : MatterKind) :
    Fintype.card (LeftColor kind)=(colorDimension (leftSpecies kind)).toNat := by
  cases kind with
  | neutralWeak =>
    change Fintype.card (LeftColor .neutralWeak)=1
    calc
      _=Fintype.card Unit := Fintype.card_congr (Equiv.refl Unit)
      _=1 := by decide
  | colorlessCharged =>
    change Fintype.card (LeftColor .colorlessCharged)=1
    calc
      _=Fintype.card Unit := Fintype.card_congr (Equiv.refl Unit)
      _=1 := by decide
  | coloredUp =>
    change Fintype.card (LeftColor .coloredUp)=3
    calc
      _=Fintype.card (Fin 3) := Fintype.card_congr (Equiv.refl (Fin 3))
      _=3 := by decide
  | coloredDown =>
    change Fintype.card (LeftColor .coloredDown)=3
    calc
      _=Fintype.card (Fin 3) := Fintype.card_congr (Equiv.refl (Fin 3))
      _=3 := by decide

theorem actual_neutral_right_color_empty : Fintype.card (RightColor .neutralWeak)=0 := by
  simp [RightColor]

theorem actual_left_weak_dimension_port (kind : MatterKind) :
    weakDimension (leftSpecies kind)=2 := by cases kind <;> rfl

theorem actual_right_species_has_weak_dimension_one (kind : MatterKind) (f : ChiralSpecies)
    (received : rightSpecies kind=some f) : weakDimension f=1 := by
  cases kind <;> simp [rightSpecies] at received <;> subst f <;> rfl

theorem actual_current_left_neutral_embedding (I : Type) (i : I) (s : Fin 2) :
    currentToLeft I ⟨.neutralWeak,i,(),s⟩=.inr (i,weakComponent .neutralWeak,s) := rfl

theorem actual_current_left_charged_embedding (I : Type) (i : I) (s : Fin 2) :
    currentToLeft I ⟨.colorlessCharged,i,(),s⟩=.inr (i,weakComponent .colorlessCharged,s) := rfl

theorem actual_current_left_up_embedding (I : Type) (i : I) (c : Fin 3) (s : Fin 2) :
    currentToLeft I ⟨.coloredUp,i,c,s⟩=.inl (i,c,weakComponent .coloredUp,s) := rfl

theorem actual_current_left_down_embedding (I : Type) (i : I) (c : Fin 3) (s : Fin 2) :
    currentToLeft I ⟨.coloredDown,i,c,s⟩=.inl (i,c,weakComponent .coloredDown,s) := rfl

end AASCKleinGordon.StructuralSM.CurrentMatter
