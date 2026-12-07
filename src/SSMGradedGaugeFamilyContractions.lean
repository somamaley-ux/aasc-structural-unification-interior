import SSMGradedGaugeComponents
import SSMGradedGaugeFullContractions

/-! Actual arbitrary-finite-family charged trilinear functional. Weyl-spin
indices are spectators under the internal gauge group and are contracted by
exactly the retained alternating epsilon convention. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open ActualGauge InvariantTrilinears
universe u

abbrev ActualFieldTuple (I : Type u) :=
  (I × Fin 2 → Quark) × (I × Fin 2 → Doublet) ×
  (I × Fin 2 → ColorDual) × (I × Fin 2 → ColorDual) × (I × Fin 2 → ℂ)

def actualFieldCoordinates (I : Type u) : ActualFieldTuple I ≃ₗ[ℂ] FieldTuple I where
  toFun x := (fun i => quarkCoordinates (x.1 i),x.2.1,
    fun i => dualCoordinates (Fin 3) (x.2.2.1 i),
    fun i => dualCoordinates (Fin 3) (x.2.2.2.1 i),x.2.2.2.2)
  invFun x := (fun i => quarkCoordinates.symm (x.1 i),x.2.1,
    fun i => (dualCoordinates (Fin 3)).symm (x.2.2.1 i),
    fun i => (dualCoordinates (Fin 3)).symm (x.2.2.2.1 i),x.2.2.2.2)
  left_inv := by intro x;simp
  right_inv := by intro x;simp
  map_add' := by intros;ext <;> simp
  map_smul' := by intros;ext <;> simp

def actualFieldRepresentation (I : Type u) :
    SMGroup →* (ActualFieldTuple I ≃ₗ[ℂ] ActualFieldTuple I) :=
  productRepresentation (pointwiseRepresentation (I × Fin 2) smQuark)
    (productRepresentation (pointwiseRepresentation (I × Fin 2) smLepton)
      (productRepresentation (pointwiseRepresentation (I × Fin 2) smUp)
        (productRepresentation (pointwiseRepresentation (I × Fin 2) smDown)
          (pointwiseRepresentation (I × Fin 2) smCharged))))

theorem actual_field_coordinate_square (I : Type u) (g : SMGroup) (x : ActualFieldTuple I) :
    fieldTupleRepresentation I g (actualFieldCoordinates I x)=
      actualFieldCoordinates I (actualFieldRepresentation I g x) := by
  simp [fieldTupleRepresentation,actualFieldCoordinates,actualFieldRepresentation,
    productRepresentation,pointwiseRepresentation,componentQuark,componentUp,
    componentDown,componentLepton,componentCharged,transportRepresentation]

def fullFamilyContraction (I : Type u) [Fintype I] (Y : ChargedSM.YukawaParameters I)
    (H : Doublet × WeakDual) (x y : ActualFieldTuple I) : ℂ :=
  ∑ i : I,∑ j : I,∑ s : Fin 2,∑ t : Fin 2,ChargedSM.epsilon s t *
    (Y.up i j*fullUp H.1 (y.2.2.1 (j,t)) (x.1 (i,s))+
     Y.down i j*fullDown H.2 (y.2.2.2.1 (j,t)) (x.1 (i,s))+
     Y.chargedLepton i j*(H.2 (x.2.1 (i,s))*y.2.2.2.2 (j,t)))

theorem actual_full_family_contraction_invariant (I : Type u) [Fintype I]
    (Y : ChargedSM.YukawaParameters I) (g : SMGroup)
    (H : Doublet × WeakDual) (x y : ActualFieldTuple I) :
    fullFamilyContraction I Y (smHiggs g H.1,actualConjugateHiggs g H.2)
      (actualFieldRepresentation I g x) (actualFieldRepresentation I g y)=
        fullFamilyContraction I Y H x y := by
  unfold fullFamilyContraction
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  change ChargedSM.epsilon s t *
    (Y.up i j*fullUp (smHiggs g H.1) (smUp g (y.2.2.1 (j,t))) (smQuark g (x.1 (i,s)))+
     Y.down i j*fullDown (actualConjugateHiggs g H.2)
       (smDown g (y.2.2.2.1 (j,t))) (smQuark g (x.1 (i,s)))+
     Y.chargedLepton i j*((actualConjugateHiggs g H.2) (smLepton g (x.2.1 (i,s)))*
       smCharged g (y.2.2.2.2 (j,t))))=_
  rw [actual_full_up_invariant,actual_full_down_invariant,actual_full_lepton_invariant]


/-- Evaluates the same fixed role in its actual tensor/dual coordinates.
Both copies of odd fields remain independent; the holomorphic half reads
only the false-tagged copies declared by the retained law. -/
def coordinateFamilyContraction (I : Type u) [Fintype I]
    (Y : ChargedSM.YukawaParameters I) (H : ChargedSM.EvenIndex → ℂ)
    (x y : OddIndex I → ℂ) : ℂ :=
  fullFamilyContraction I Y
    ((evenComponentCoordinates H).1,(dualCoordinates (Fin 2)).symm (evenComponentCoordinates H).2)
    ((actualFieldCoordinates I).symm (oddComponentCoordinates I x).1)
    ((actualFieldCoordinates I).symm (oddComponentCoordinates I y).1)

theorem physical_odd_field_square (I : Type u) (g : SMGroup) (x : OddIndex I → ℂ) :
    (actualFieldCoordinates I).symm
      (oddComponentCoordinates I (physicalOddRepresentation I g x)).1=
    actualFieldRepresentation I g
      ((actualFieldCoordinates I).symm (oddComponentCoordinates I x).1) := by
  apply (actualFieldCoordinates I).injective
  simp only [LinearEquiv.apply_symm_apply]
  rw [← actual_field_coordinate_square]
  simp [physicalOddRepresentation,transportRepresentation,productRepresentation]

attribute [local irreducible] fullFamilyContraction actualFieldRepresentation actualFieldCoordinates

theorem coordinate_family_contraction_invariant (I : Type u) [Fintype I]
    (Y : ChargedSM.YukawaParameters I) (g : SMGroup)
    (H : ChargedSM.EvenIndex → ℂ) (x y : OddIndex I → ℂ) :
    coordinateFamilyContraction I Y (physicalEvenRepresentation g H)
      (physicalOddRepresentation I g x) (physicalOddRepresentation I g y)=
        coordinateFamilyContraction I Y H x y := by
  unfold coordinateFamilyContraction
  rw [physical_odd_field_square,physical_odd_field_square]
  have hH :
      ((evenComponentCoordinates (physicalEvenRepresentation g H)).1,
       (dualCoordinates (Fin 2)).symm (evenComponentCoordinates (physicalEvenRepresentation g H)).2)=
      (smHiggs g (evenComponentCoordinates H).1,
       actualConjugateHiggs g ((dualCoordinates (Fin 2)).symm (evenComponentCoordinates H).2)) := by
    simp [physicalEvenRepresentation,transportRepresentation,productRepresentation,
      componentHiggs,componentConjugateHiggs,actualConjugateHiggs]
  rw [hH]
  exact actual_full_family_contraction_invariant I Y g
    ((evenComponentCoordinates H).1,(dualCoordinates (Fin 2)).symm (evenComponentCoordinates H).2)
    ((actualFieldCoordinates I).symm (oddComponentCoordinates I x).1)
    ((actualFieldCoordinates I).symm (oddComponentCoordinates I y).1)

end AASCKleinGordon.StructuralSM.GradedGauge
