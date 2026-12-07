import SSMFermionJetGaugeCoordinates
import SSMFermionJetTensorAction

/-! The actual source representations act on the SAME component profiles
that label the universal odd jets. This square precedes the potential and
current interpretation; the latter is not obtained by naming a new matrix. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open RetainedSource RetainedSource.GaugeFactorCommutant RetainedSource.GaugeTori
open ActualGauge LocalLaw
universe u
variable (I : Type u)

def fermionSpeciesProfile (x : OddIndex I → ℂ) (f : ChiralSpecies) (i : I) (s : Fin 2) :
    ChiralGaugeIndex f → ℂ :=
  fun k => x (fermionFieldIndex I (fermionSpeciesSlot I f i k,s))

def fermionSpeciesComponentAction (f : ChiralSpecies) (g : SMGroup)
    (x : ChiralGaugeIndex f → ℂ) : ChiralGaugeIndex f → ℂ :=
  chiralGaugeCoordinates f (chiralGaugeRepresentation f g ((chiralGaugeCoordinates f).symm x))

theorem actual_fermion_species_profile_square (g : SMGroup) (x : OddIndex I → ℂ)
    (f : ChiralSpecies) (i : I) (s : Fin 2) :
    fermionSpeciesProfile I (physicalOddRepresentation I g x) f i s=
      fermionSpeciesComponentAction f g (fermionSpeciesProfile I x f i s) := by
  have h := actual_odd_profile_coordinates I g x
  cases f with
  | quarkDoublet =>
    exact congrArg (fun z : FieldTuple I × FieldTuple I => z.1.1 (i,s)) h
  | upConjugate =>
    exact congrArg (fun z : FieldTuple I × FieldTuple I => z.1.2.2.1 (i,s)) h
  | downConjugate =>
    exact congrArg (fun z : FieldTuple I × FieldTuple I => z.1.2.2.2.1 (i,s)) h
  | leptonDoublet =>
    exact congrArg (fun z : FieldTuple I × FieldTuple I => z.1.2.1 (i,s)) h
  | chargedConjugate =>
    funext k
    cases k
    exact congrArg (fun z : FieldTuple I × FieldTuple I => z.1.2.2.2.2 (i,s)) h

theorem fermion_species_component_basis (f : ChiralSpecies) (g : SMGroup)
    (i j : ChiralGaugeIndex f) :
    fermionSpeciesComponentAction f g (Pi.single j 1) i=actualChiralCoordinateMatrix f g i j := rfl

end AASCKleinGordon.StructuralSM.GradedGauge
