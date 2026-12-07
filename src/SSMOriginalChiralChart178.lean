import SSMOriginalMFVHistory177Validation
import SSMRetainedFiveUnitaryCommutant

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalChiralChart178

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM
open LocalLaw ActualGauge RetainedSource RetainedSource.GaugeFactorCommutant GenerationPacket
open SourceQualified.Stabilizer SourceQualified.FamilyReflection GradedGauge CustodialFamilyReception
open BosonicJet CommonBosonicDensity PhysicalOperative
open AASCMetricConstruction AASCMetricityOriginalAssembly
open SSMOriginalCurrentLawCanonical
open AASC.SMOriginalCurrentLicense165 AASC.SMOriginalEHFamily165
open AASC.SMOriginalPhaseExperiments173 AASC.SMOriginalNeutralBoundary166

variable (I : Type) [Fintype I] [DecidableEq I]
local notation "U" => Matrix.unitaryGroup I ℂ
local notation "Blocks" => ChiralSpecies → U
local notation "Carrier" => ChiralFamilyCarrier I
local notation "Five" => FiveUnitaryCoefficientGroup I

def recoveredChart (F : Blocks) : Five :=
  ⟨⟨F .quarkDoublet, dualBasisUnitary (F .upConjugate), dualBasisUnitary (F .downConjugate)⟩,
   ⟨F .leptonDoublet, dualBasisUnitary (F .chargedConjugate)⟩⟩

def flatten (v : Carrier) (t : FermionInternalIndex I) : ℂ :=
  let s := fermionSpeciesCoordinates I t
  chiralGaugeCoordinates s.1 (v s.1 s.2.1) s.2.2

theorem right_chart_dual_twice (V : U) : dualBasisUnitary (dualBasisUnitary V) = V := by
  apply Subtype.ext
  ext i j
  change star (star (V.val i j)) = V.val i j
  exact star_star _

theorem recovered_chart_action (F : Blocks) (v : Carrier) :
    flatten I (fiveChiralFamilyMix (fun f => (F f).val) v) =
      (internalFamilyMatrix I (originalFamilyBasisOfFive (recoveredChart I F))).mulVec (flatten I v) := by
  rw [actual_internal_family_matrix_action]
  funext t
  obtain ⟨⟨f,i,k⟩,rfl⟩ := (fermionSpeciesCoordinates I).symm.surjective t
  change flatten I (fiveChiralFamilyMix (fun g => (F g).val) v) (fermionSpeciesSlot I f i k) =
    internalFamily I (originalFamilyBasisOfFive (recoveredChart I F)) (flatten I v)
    (fermionSpeciesSlot I f i k)
  have atSlot (x : Carrier) (j : I) :
      flatten I x (fermionSpeciesSlot I f j k) = chiralGaugeCoordinates f (x f j) k := by
    exact congrArg (fun z : FermionSpeciesCoordinate I =>
      chiralGaugeCoordinates z.1 (x z.1 z.2.1) z.2.2)
      ((fermionSpeciesCoordinates I).apply_symm_apply ⟨f,j,k⟩)
  rw [atSlot, actual_family_mix_coordinate]
  cases f <;> cases k <;>
    simp [Matrix.mulVec, dotProduct, fermionSpeciesSlot, fermionSpeciesCoordinates,
      internalFamily, originalFamilyBasisOfFive, recoveredChart, right_chart_dual_twice, flatten]

theorem recover_from_gauge_and_kinetic (M : Carrier →ₗ[ℂ] Carrier)
    (gauge : ∀ g : SMGroup, M.comp (chiralFamilyAction I g) = (chiralFamilyAction I g).comp M)
    (kinetic : ∀ x y, chiralKineticForm (M x) (M y) = chiralKineticForm x y) :
    ∃ F : Blocks, M = fiveChiralFamilyMix (fun f => (F f).val) ∧
      (∀ f i j, (F f).val j i =
        chiralGaugeCoordinates f (M (chiralFamilyInsert f i (chiralUnitProbe f)) f j) (chiralGaugeAnchor f)) ∧
      (∀ G : Blocks, M = fiveChiralFamilyMix (fun f => (G f).val) → G = F) ∧
      ∀ v, flatten I (M v) =
        (internalFamilyMatrix I (originalFamilyBasisOfFive (recoveredChart I F))).mulVec (flatten I v) := by
  obtain ⟨F,formed⟩ := actual_maximal_gauge_kinetic_commutant_constructs_five_unitaries M gauge kinetic
  refine ⟨F,formed,?_,?_,?_⟩
  · intro f i j
    rw [formed, actual_family_mix_same_species]
    simp [chiralUnitProbe,map_smul]
  · intro G same
    have eq := actual_five_family_matrix_presentation_injective (same.symm.trans formed)
    funext f
    exact Subtype.ext (congrFun eq f)
  · intro v
    rw [formed]
    exact recovered_chart_action I F v

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "X" => changeSource a s Ω n I
local notation "Act" => AASC.SMOriginalCurrentLicense165.changeHistory a s Ω n I

theorem licensed_recovered_action (law : LocalLawParameters) (h : Hist) (m : Option MetricField)
    (licensed : constructedLicensing (task a s Ω n I law) h m)
    (M : Carrier →ₗ[ℂ] Carrier)
    (gauge : ∀ g : SMGroup, M.comp (chiralFamilyAction I g) = (chiralFamilyAction I g).comp M)
    (kinetic : ∀ x y, chiralKineticForm (M x) (M y) = chiralKineticForm x y) :
    ∃ (F : Blocks) (y : Src),
      M = fiveChiralFamilyMix (fun f => (F f).val) ∧
      SSMOriginalCurrentLawSource.run a s Ω n I h.program h.original = some y ∧
      m = some (currentMetric a s Ω n I (neutralToRaw a s Ω n I y.original)) ∧
      let b := recoveredChart I F
      let D := originalFamilyBasisOfFive b
      let z := X b y
      (∀ v, flatten I (M v) = (internalFamilyMatrix I D).mulVec (flatten I v)) ∧
      (∀ j : Fin 4, fermionFormedConnection I z.point z.connection j * internalFamilyMatrix I D =
        internalFamilyMatrix I D * fermionFormedConnection I y.point y.connection j) ∧
      familyFirstLawEquiv I D
        (fermionEHKineticDensity I z.original.old.data.metric.val z.original.old.data.metric.property
          z.point (fermionFormedConnection I z.point z.connection)) =
        fermionEHKineticDensity I y.original.old.data.metric.val y.original.old.data.metric.property
          y.point (fermionFormedConnection I y.point y.connection) ∧
      (suffixProfile a s Ω n I law (Act b h) = suffixProfile a s Ω n I law h ↔
        b • actualNeutralCoefficientPacket a s Ω n I law y.original =
          actualNeutralCoefficientPacket a s Ω n I law y.original) := by
  obtain ⟨F,formed,_,_,action⟩ := recover_from_gauge_and_kinetic I M gauge kinetic
  obtain ⟨y,hit,metric⟩ := licensed_current_law_metric_has_actual_endpoint a s Ω n I law h m licensed
  exact ⟨F,y,formed,hit,metric,action,
    formed_connection_commutes a s Ω n I (recoveredChart I F) y,
    source_kinetic_density_pullback a s Ω n I (recoveredChart I F) y,
    AASC.SMOriginalProfileStabilizer175.reached_profile_iff a s Ω n I law (recoveredChart I F) h y hit⟩

end AASC.SMOriginalChiralChart178


#check AASC.SMOriginalChiralChart178.recoveredChart
#print axioms AASC.SMOriginalChiralChart178.recoveredChart
#check AASC.SMOriginalChiralChart178.flatten
#print axioms AASC.SMOriginalChiralChart178.flatten
#check AASC.SMOriginalChiralChart178.right_chart_dual_twice
#print axioms AASC.SMOriginalChiralChart178.right_chart_dual_twice
#check AASC.SMOriginalChiralChart178.recovered_chart_action
#print axioms AASC.SMOriginalChiralChart178.recovered_chart_action
#check AASC.SMOriginalChiralChart178.recover_from_gauge_and_kinetic
#print axioms AASC.SMOriginalChiralChart178.recover_from_gauge_and_kinetic
#check AASC.SMOriginalChiralChart178.licensed_recovered_action
#print axioms AASC.SMOriginalChiralChart178.licensed_recovered_action
