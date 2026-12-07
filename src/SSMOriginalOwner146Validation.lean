import SSMOriginalSpatial145Validation
import OSRProperRebaseTransport
import SRLicensedJointEvolution

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalOwner146

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136
open AASC.SMOriginalSpatial145

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)

/-- The joint continuation parameter is computed in the actual network frame. -/
def clockAmount (x : NetworkSource a s Ω n) (sound : networkSound a s Ω n x.data)
    (δ : {r : ℝ // 0 ≤ r}) : {r : ℝ // 0 ≤ r} :=
  ⟨observerSlope x.data.frame * δ.val,
    mul_nonneg (observer_slope_actually_positive x.data.frame sound.2.1).le δ.property⟩

/-- Invert the original successful extension, transport its actual site-clock
    update through that site's epoch rebase, and reconstruct the original joint warrant. -/
theorem network_extension_warrant (x y : NetworkSource a s Ω n)
    (sound : networkSound a s Ω n x.data) (δ : {r : ℝ // 0 ≤ r})
    (step : networkOperation a s Ω n (.extend δ.val) x = some y) (i : Fin (n+1)) :
    jointContinuationWarrant a s Ω (networkRawJoint a s Ω n x i)
      (.inr (clockAmount a s Ω n x sound δ)) (networkRawJoint a s Ω n y i) := by
  have valid := network_raw_joint_actually_valid a s Ω n y
    (network_operation_preserves_actual_sound_region a s Ω n _ x y sound step) i
  have history := network_all_successful_operations_retain_underlying_histories a s Ω n
    (.extend δ.val) x y step i
  simp only [networkOperation, networkDataOperation, if_pos δ.property, Option.map_some,
    Option.some.injEq] at step
  subst y
  refine ⟨?_, valid, history, rfl⟩
  have equal_from_fields (u v : JointOriginalSource a s Ω) (clock : u.clock = v.clock)
      (scalar : u.scalar = v.scalar) (metric : u.metric = v.metric) : u = v := by
    rcases u with ⟨cu,su,mu⟩
    rcases v with ⟨cv,sv,mv⟩
    change cu = cv at clock
    change su = sv at scalar
    change mu = mv at metric
    subst cv
    subst sv
    subst mv
    rfl
  refine equal_from_fields _ _ ?_ rfl rfl
  change srNativeClockUseRedescription a.mass (observerSlope x.data.frame * x.epoch i)
      (networkBaseJoint a s Ω n {x.data with hi := x.data.hi + δ.val} i).clock =
    srNativeExtendClockUse a.mass (observerSlope x.data.frame * δ.val)
      (srNativeClockUseRedescription a.mass (observerSlope x.data.frame * x.epoch i)
        (networkBaseJoint a s Ω n x.data i).clock)
  rw [network_window_extension_has_actual_coordinate_slope a s Ω n x.data sound i,
    actual_site_passive_slope a.mass x.data.sites i (sound.1 i)]
  exact (sr_native_clock_rebase_extension_commutes a.mass _ _ _).symm

/-- Both licensed network endpoints project to the very joint objects on
    which the original clock continuation acts. -/
theorem licensed_extension_square (x y : NetworkSource a s Ω n)
    (sound : networkSound a s Ω n x.data) (δ : {r : ℝ // 0 ≤ r})
    (step : networkOperation a s Ω n (.extend δ.val) x = some y) (i : Fin (n+1)) :
    let nextSound := network_operation_preserves_actual_sound_region a s Ω n _ x y sound step
    licensedJointSRContinue a s Ω (.inr (clockAmount a s Ω n x sound δ))
      (licensedNetworkToOld a s Ω n (presentLicensedNetwork a s Ω n x sound) i) =
      licensedNetworkToOld a s Ω n (presentLicensedNetwork a s Ω n y nextSound) i := by
  apply licensed_joint_source_injective a s Ω
  exact (network_extension_warrant a s Ω n x y sound δ step i).1.symm

/-- All clauses of the original network operation preserve the stored event region. -/
theorem operation_keeps_region (op : NetworkOperation n) (x y : NetworkSource a s Ω n)
    (step : networkOperation a s Ω n op x = some y) : y.data.region = x.data.region := by
  have projected := network_operation_actual_data_square a s Ω n op x
  rw [step, Option.map_some] at projected
  have dataLaw (o : NetworkOperation n) (d e : NetworkData a s Ω n)
      (dataStep : networkDataOperation a s Ω n o d = some e) : e.region = d.region := by
    cases o <;> simp only [networkDataOperation] at dataStep
    all_goals first | (cases dataStep; rfl) | (split_ifs at dataStep; cases dataStep; rfl)
  exact dataLaw op x.data y.data projected.symm

theorem path_keeps_region (x y : NetworkSource a s Ω n)
    (path : Relation.ReflTransGen (fun u v : NetworkSource a s Ω n =>
      ∃ op, networkOperation a s Ω n op u = some v) x y) : y.data.region = x.data.region := by
  induction path with
  | refl => rfl
  | tail _ last ih =>
    obtain ⟨op,step⟩ := last
    exact (operation_keeps_region a s Ω n op _ _ step).trans ih

variable (I : Type) [Fintype I] [DecidableEq I]
  (z : AASCKleinGordon.StructuralSM.GenerationPacket.EdgePhases I)
  (F : AASCKleinGordon.StructuralSM.GenerationPacket.OriginalFamilyBasis I)
  (μ : {r : ℝ // 0 < r}) (j : Fin (n+1)) (t : Set.Icc (0 : ℝ) 1)
  (hp : markedPoint a s Ω n I z F μ j t ∈ Ω)

local notation "X" => atMarkedSite a s Ω n I z F μ j t hp
local notation "Y" => extendedEndpoint a s Ω n I X

/-- Compute the continuation of the already attained cut network. It acts on
    the old licensed site itself, with the original marked history and metric. -/
theorem marked_cut_joint (J : Opens CoordinatePoint) :
    let x := (cutSource J X).base.old
    let y := (cutSource J Y).base.old
    ∃ (u v : LicensedJointSRReceiver a s Ω) (δ : {r : ℝ // 0 ≤ r}),
      δ.val = observerSlope x.data.frame * (1/2) ∧
      licensedJointSRSource a s Ω u = networkRawJoint a s Ω n x j ∧
      licensedJointSRSource a s Ω v = networkRawJoint a s Ω n y j ∧
      licensedJointSRContinue a s Ω (.inr δ) u = v ∧
      jointContinuationWarrant a s Ω (licensedJointSRSource a s Ω u) (.inr δ)
        (licensedJointSRSource a s Ω v) ∧
      srNativeClockActualInterval a.mass (licensedJointSRSource a s Ω v).clock =
        srNativeClockActualInterval a.mass (licensedJointSRSource a s Ω u).clock +
          δ.val * srNativeClockRate a.mass (licensedJointSRSource a s Ω u).clock.record.2.2 ∧
      srNativeClockActualInterval a.mass (licensedJointSRSource a s Ω u).clock <
        srNativeClockActualInterval a.mass (licensedJointSRSource a s Ω v).clock := by
  let x := (cutSource J X).base.old
  let y := (cutSource J Y).base.old
  have sound : networkSound a s Ω n x.data :=
    (actual_occupied_function_source_gate a s Ω n I z F μ _ hp).2
  have h := (marked_cut_warrant a s Ω n I z F μ j t hp J).1
  let δ : {r : ℝ // 0 ≤ r} := ⟨1/2, by norm_num⟩
  let u := licensedNetworkToOld a s Ω n (presentLicensedNetwork a s Ω n x sound) j
  let v := licensedNetworkToOld a s Ω n (presentLicensedNetwork a s Ω n y h.2) j
  let amount := clockAmount a s Ω n x sound δ
  have square : licensedJointSRContinue a s Ω (.inr amount) u = v :=
    licensed_extension_square a s Ω n x y sound δ h.1 j
  have readout := licensed_joint_sr_clock_continuation_adds_actual_readout a s Ω amount u
  rw [square] at readout
  have positive : 0 < amount.val :=
    mul_pos (observer_slope_actually_positive x.data.frame sound.2.1) (by norm_num : (0 : ℝ) < 1/2)
  have rate := (sr_native_clock_reading_rate_positive_bounded a.mass _
    (licensed_joint_sr_has_actual_valid_source a s Ω u).1).1
  refine ⟨u,v,amount,rfl,rfl,rfl,square,network_extension_warrant a s Ω n x y sound δ h.1 j,
    readout, ?_⟩
  rw [readout]
  exact lt_add_of_pos_right _ (mul_pos positive rate)

section Owner

open AASC.SMA5 AASC.SMOriginalOwnedSourceInputsIndependent731b
open AASC.SMOriginalQualifiedNativeSourceIndependent731b
open AASCKleinGordon.StructuralSM.GenerationPacket AASCKleinGordon.StructuralSM.ActualLawReception
open AASC.SMOriginalOccupiedGeometryOwner109

variable {c : TargetContext} {Interior : Type} {D : Interior}
  {A : Type} [Fintype A] [DecidableEq A] {phases : EdgePhases A} {parameters : OriginalFamilyParameters}
  (stage : AASC.SMOriginalNativeInputBinding.Stage c Interior D A phases parameters)

/-- At the attained proper cut both full network receivers retain their own
    regions. Every licensed site projection agrees, including the marked one.
    Fix the historical owner at that mark and test the same event q on both
    networks. No reader of those projected inputs reproduces both outcomes. -/
theorem two_attained_regions :
    let full := presentLicensedNetwork a s Ω n (Y).base.old
      (marked_continuation_warrant a s Ω n I z F μ j t hp).2
    ∃ (J : Opens CoordinatePoint) (q : CoordinatePoint) (cut : LicensedNetworkReceiver a s Ω n),
      J ≤ Ω ∧ (X).point ∈ J ∧ q ∈ Ω ∧ q 0 = (X).point 0 ∧ (X).point 1 < q 1 ∧
      licensedNetworkSource a s Ω n cut = (cutSource J Y).base.old ∧
      srEventCoordinates.symm q ∈ (licensedNetworkSource a s Ω n full).data.region ∧
      srEventCoordinates.symm q ∉ (licensedNetworkSource a s Ω n cut).data.region ∧
      (∀ i, licensedNetworkToOld a s Ω n full i = licensedNetworkToOld a s Ω n cut i) ∧
      ownerPoint stage (X).point = ownerPoint stage q ∧
      (¬ Relation.ReflTransGen (fun u v : NetworkSource a s Ω n =>
        ∃ op, networkOperation a s Ω n op u = some v)
        (licensedNetworkSource a s Ω n full) (licensedNetworkSource a s Ω n cut)) ∧
      ¬ ∃ read : LicensedJointSRReceiver a s Ω →
          Presentation stage.source stage.receiving.target → CoordinatePoint → Prop,
        ∀ r : LicensedNetworkReceiver a s Ω n, r = full ∨ r = cut →
          (read (licensedNetworkToOld a s Ω n r j) (ownerPoint stage (X).point) q ↔
            srEventCoordinates.symm q ∈ (licensedNetworkSource a s Ω n r).data.region) := by
  obtain ⟨J,q,sub,mark,inside,time,larger,_,inputHas,inputLacks,_⟩ :=
    marked_spatial_execution a s Ω n I z F μ j t hp
  let full := presentLicensedNetwork a s Ω n (Y).base.old
    (marked_continuation_warrant a s Ω n I z F μ j t hp).2
  let cut := presentLicensedNetwork a s Ω n (cutSource J Y).base.old
    (marked_cut_warrant a s Ω n I z F μ j t hp J).1.2
  have yes : srEventCoordinates.symm q ∈ (licensedNetworkSource a s Ω n full).data.region := inputHas
  have no : srEventCoordinates.symm q ∉ (licensedNetworkSource a s Ω n cut).data.region := inputLacks
  have same (i : Fin (n+1)) : licensedNetworkToOld a s Ω n full i =
      licensedNetworkToOld a s Ω n cut i := rfl
  refine ⟨J,q,cut,sub,mark,inside,time,larger,rfl,yes,no,same,rfl,?_,?_⟩
  · intro path
    have eqn := path_keeps_region a s Ω n _ _ path
    apply no
    rw [eqn]
    exact yes
  · rintro ⟨read,faithful⟩
    have answer := (faithful full (Or.inl rfl)).2 yes
    rw [same j] at answer
    exact no ((faithful cut (Or.inr rfl)).1 answer)

end Owner

end AASC.SMOriginalOwner146

#check AASC.SMOriginalOwner146.clockAmount
#print axioms AASC.SMOriginalOwner146.clockAmount
#check AASC.SMOriginalOwner146.network_extension_warrant
#print axioms AASC.SMOriginalOwner146.network_extension_warrant
#check AASC.SMOriginalOwner146.licensed_extension_square
#print axioms AASC.SMOriginalOwner146.licensed_extension_square
#check AASC.SMOriginalOwner146.operation_keeps_region
#print axioms AASC.SMOriginalOwner146.operation_keeps_region
#check AASC.SMOriginalOwner146.path_keeps_region
#print axioms AASC.SMOriginalOwner146.path_keeps_region
#check AASC.SMOriginalOwner146.marked_cut_joint
#print axioms AASC.SMOriginalOwner146.marked_cut_joint
#check AASC.SMOriginalOwner146.two_attained_regions
#print axioms AASC.SMOriginalOwner146.two_attained_regions
