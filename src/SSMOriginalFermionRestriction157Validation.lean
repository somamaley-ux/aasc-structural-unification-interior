import SSMOriginalNablaExtraction156Validation
import SSMFermionFormedSource

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalFermionRestriction157

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.OperationalSR
open AASCKleinGordon.CanonicalLicensing.SRIntegration (srEventCoordinates)
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GradedGauge
open AASCKleinGordon.StructuralSM.PhysicalConnection AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136
open RetainedSource.FlatWeyl RetainedSource.GaugeTori RetainedSource.GaugeFactorCommutant LocalLaw
open SSMOriginalReceivingRawResponseGrammar
open AASC.SMOriginalSpatial145
open scoped Matrix.Norms.Operator BigOperators

variable (I : Type) [Fintype I]

theorem spatial_covariant_operand (J : Opens CoordinatePoint) (p : CoordinatePoint) (inside : p ∈ J)
    (A : FormedConnectionAt p) :
    fermionCovariantDerivative I (fermionResponseConnection I (connectionWithin J p A)) =
      fermionCovariantDerivative I (fermionFormedConnection I p A) := by
  rw [connectionWithin_readback J p inside,actual_fermion_formed_connection_response]

/-- Project degree-one fermion jets to their original coordinate derivative slot.
    The target retains the original family, colour, weak and spin generator. -/
def derivativeSlot (nu : Fin 4) : FermionJetLaw I →ₐ[ℂ] ChargedSM.LawAlgebra I :=
  (ExteriorAlgebra.map (fermionJetProject ChargedSM.EvenPolynomial (OddIndex I) (some nu))).restrictScalars ℂ

omit [Fintype I] in
private theorem slot_generator (nu : Fin 4) (a : FermionSpinIndex I) (slot : FermionJetSlot) :
    derivativeSlot I nu (fermionFieldGenerator I a slot) =
      if slot = some nu then ChargedPolynomial.odd ChargedSM.EvenPolynomial (fermionFieldIndex I a) else 0 := by
  classical
  change ExteriorAlgebra.map (fermionJetProject ChargedSM.EvenPolynomial (OddIndex I) (some nu))
    (ExteriorAlgebra.ι ChargedSM.EvenPolynomial (Finsupp.single (fermionFieldIndex I a,slot) 1)) = _
  rw [ExteriorAlgebra.map_apply_ι,fermion_jet_project_single]
  by_cases same : slot = some nu <;> simp [same,ChargedPolynomial.odd]

/-- The raw first derivative survives and the connection term at value-slot
    none is killed. This reads the derivative operand itself in its jet algebra. -/
theorem covariant_coordinate_readback (A : FermionConnectionOperand I) (nu mu : Fin 4)
    (a : FermionSpinIndex I) :
    derivativeSlot I nu (fermionCovariantDerivative I A mu a) =
      if mu = nu then ChargedPolynomial.odd ChargedSM.EvenPolynomial (fermionFieldIndex I a) else 0 := by
  classical
  simp [fermionCovariantDerivative,fermionRawDerivative,fermionConnectionDirection,
    map_sum,map_smul,slot_generator]

private theorem direction_sum_readback (A : FermionConnectionOperand I) (nu : Fin 4)
    (a : FermionSpinIndex I) (weights : Fin 4 → ℂ) :
    derivativeSlot I nu (∑ mu,weights mu • fermionCovariantDerivative I A mu a) =
      weights nu • ChargedPolynomial.odd ChargedSM.EvenPolynomial (fermionFieldIndex I a) := by
  classical
  have scale (mu : Fin 4) :
      derivativeSlot I nu (weights mu • fermionCovariantDerivative I A mu a) =
        weights mu • derivativeSlot I nu (fermionCovariantDerivative I A mu a) :=
    (derivativeSlot I nu).toLinearMap.map_smul (weights mu) (fermionCovariantDerivative I A mu a)
  rw [map_sum,Finset.sum_eq_single nu]
  · rw [scale,covariant_coordinate_readback,if_pos rfl]
  · intro mu _ different
    rw [scale,covariant_coordinate_readback,if_neg different,smul_zero]
  · intro missing
    exact False.elim (missing (Finset.mem_univ nu))

/-- At any supplied original spin index the four generated derivative rows
    detect all four complex weights, even when the potential vanishes at p. -/
theorem direction_combination_injective (A : FermionConnectionOperand I) (a : FermionSpinIndex I) :
    Function.Injective (fun weights : Fin 4 → ℂ => ∑ mu,weights mu • fermionCovariantDerivative I A mu a) := by
  classical
  have nonzero : ChargedPolynomial.odd ChargedSM.EvenPolynomial (fermionFieldIndex I a) ≠ 0 := by
    intro zero
    have single : (Finsupp.single (fermionFieldIndex I a) 1 : OddIndex I →₀ ChargedSM.EvenPolynomial) = 0 := by
      apply (ExteriorAlgebra.ι_inj ChargedSM.EvenPolynomial _ _).mp
      simpa only [map_zero] using zero
    have value := DFunLike.congr_fun single (fermionFieldIndex I a)
    simp at value
  intro u v equal
  funext nu
  have projected := congrArg (derivativeSlot I nu) equal
  change derivativeSlot I nu (∑ mu,u mu • fermionCovariantDerivative I A mu a) =
    derivativeSlot I nu (∑ mu,v mu • fermionCovariantDerivative I A mu a) at projected
  rw [direction_sum_readback,direction_sum_readback] at projected
  have difference := sub_eq_zero.mpr projected
  rw [← sub_smul,smul_eq_zero] at difference
  exact sub_eq_zero.mp (difference.resolve_right nonzero)

/-- On the original formed gauge function the polynomial frame change of the
    restricted derivative is exactly the frame matrix applied to the original
    covariant row. The derivative of the frame is supplied by the formed data. -/
theorem spatial_frame_row (J : Opens CoordinatePoint) (p : CoordinatePoint) (inside : p ∈ J)
    (A : FormedConnectionAt p) (g : GlobalPhysicalGaugeFunction)
    (mu : Fin 4) (a : FermionInternalIndex I) (spin : Fin 2) :
    actualFermionRowFirstLawEquiv I (g.value p)⁻¹ (fermionFormedCorrection I p g)
      (fermionCovariantDerivative I
        (fermionResponseConnection I (connectionWithin J p (transformedFormedConnection p A g))) mu (a,spin)) =
      fermionRowApply (fermionActualGaugeMatrix I (g.value p))
        (fun k => fermionCovariantDerivative I (fermionFormedConnection I p A) mu (k,spin)) a := by
  classical
  rw [connectionWithin_readback J p inside,actual_fermion_formed_connection_response,
    actual_formed_fermion_connection_image,actual_fermion_first_covariant_image]
  simp only [fermionActualConnectionTransform,inv_inv]
  have square := fermion_covariant_first_row_square
    (fermionActualGaugeMatrix I (g.value p)) (fermionActualGaugeMatrix I (g.value p)⁻¹)
    (fermionFormedCorrection I p g mu) (fermionFormedConnection I p A mu)
    (fermion_actual_gauge_matrix_inverse_left I (g.value p))
    (fun k => fermionFieldGenerator I (k,spin) none) (fun k => fermionRawDerivative I mu (k,spin))
  have row : (fun k => fermionRawDerivative I mu (k,spin)) +
      (-Complex.I) • fermionRowApply (fermionFormedConnection I p A mu)
        (fun k => fermionFieldGenerator I (k,spin) none) =
      fun k => fermionCovariantDerivative I (fermionFormedConnection I p A) mu (k,spin) := by
    funext k
    simp only [fermionCovariantDerivative,fermionConnectionDirection,Pi.add_apply,
      Pi.smul_apply,fermionRowApply,Finset.smul_sum,smul_smul]
  rw [row] at square
  exact congrFun square a

/-- Extend the frame calculation to arbitrary complex linear combinations
    of these occupied derivative generators, including mixed spins and directions. -/
theorem spatial_frame_combination (J : Opens CoordinatePoint) (p : CoordinatePoint) (inside : p ∈ J)
    (A : FormedConnectionAt p) (g : GlobalPhysicalGaugeFunction)
    (weights : Fin 4 → FermionSpinIndex I → ℂ) :
    actualFermionRowFirstLawEquiv I (g.value p)⁻¹ (fermionFormedCorrection I p g)
      (∑ mu,∑ a,weights mu a • fermionCovariantDerivative I
        (fermionResponseConnection I (connectionWithin J p (transformedFormedConnection p A g))) mu a) =
      ∑ mu,∑ a : FermionSpinIndex I,weights mu a • fermionRowApply
        (fermionActualGaugeMatrix I (g.value p))
        (fun k => fermionCovariantDerivative I (fermionFormedConnection I p A) mu (k,a.2)) a.1 := by
  classical
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro mu _
  apply Finset.sum_congr rfl
  rintro ⟨a,spin⟩ _
  rw [spatial_frame_row I J p inside A g mu a spin]

section Source
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) [DecidableEq I]

/-- Read the fermion derivative from the response of the original raw source's
    actual physical projection, at that source's recorded connection. -/
def sourceDerivative (x : RawFormedFieldSource a s Ω n I) : FermionDerivativeOperand I :=
  fermionCovariantDerivative I (fermionResponseConnection I
    (responseConnection (fieldProjection a s Ω n I x).response))

theorem source_derivative_readback (x : RawFormedFieldSource a s Ω n I) :
    sourceDerivative I a s Ω n x = fermionCovariantDerivative I (fermionFormedConnection I x.point x.potential) := by
  change fermionCovariantDerivative I (fermionResponseConnection I
    (responseConnection (physicalResponse (formedConnectionJet x.point x.potential)))) = _
  rw [actual_connection_response_readback,actual_fermion_formed_connection_response]

variable (z : GenerationPacket.EdgePhases I) (F : GenerationPacket.OriginalFamilyBasis I)
  (τ : {r : ℝ // 0 < r}) (j : Fin (n+1)) (t : Set.Icc (0 : ℝ) 1)
  (hp : markedPoint a s Ω n I z F τ j t ∈ Ω)

local notation "X" => atMarkedSite a s Ω n I z F τ j t hp
local notation "Y" => extendedEndpoint a s Ω n I X

/-- One attained proper spatial cut works for every lawful original frame and
    every finite coefficient array. The physical response at the actual gauge
    successor is used on the left and the retained original potential on the right. -/
theorem marked_fermion_execution :
    ∃ (J : Opens CoordinatePoint) (q : CoordinatePoint),
      J ≤ Ω ∧ (X).point ∈ J ∧ q ∈ Ω ∧ q 0 = (X).point 0 ∧ (X).point 1 < q 1 ∧
      srEventCoordinates.symm q ∈ (X).base.old.data.region ∧
      srEventCoordinates.symm q ∉ (cutSource J X).base.old.data.region ∧
      rawFieldExecute a s Ω n I (.compare fieldEntryProbe (1/2)) (cutSource J X) = some (cutSource J Y) ∧
      curvature (connectionWithin J (X).point (X).potential).color 0 1 ≠ 0 ∧
      curvature (connectionWithin J (Y).point (Y).potential).weak 0 1 ≠ 0 ∧
      fermionCovariantDerivative I (fermionResponseConnection I (connectionWithin J (X).point (X).potential)) =
        sourceDerivative I a s Ω n (cutSource J Y) ∧
      ∀ g : GlobalPhysicalGaugeFunction,
        rawFieldRun a s Ω n I [.compare fieldEntryProbe (1/2),.gauge g] (cutSource J X) =
          some (rawFieldGauge a s Ω n I g (cutSource J Y)) ∧
        (∀ mu : Fin 4, ∀ left right : FermionInternalIndex I,
          HasDerivAt (fun u : ℝ => fermionActualGaugeMatrix I
            (g.value (actualGaugeCoordinateLine (Y).point (originalCoordinateDirection mu) u)) left right)
            (fermionFormedCorrection I (Y).point g mu left right) 0) ∧
        ∀ weights : Fin 4 → FermionSpinIndex I → ℂ,
        actualFermionRowFirstLawEquiv I (g.value (Y).point)⁻¹ (fermionFormedCorrection I (Y).point g)
          (∑ mu,∑ v,weights mu v •
            sourceDerivative I a s Ω n (rawFieldGauge a s Ω n I g (cutSource J Y)) mu v) =
          ∑ mu,∑ v : FermionSpinIndex I,weights mu v •
            fermionRowApply (fermionActualGaugeMatrix I (g.value (Y).point))
              (fun k => fermionCovariantDerivative I (fermionFormedConnection I (Y).point (Y).potential)
                mu (k,v.2)) v.1 := by
  classical
  obtain ⟨J,q,sub,inside,qΩ,time,displaced,_,old,lost,run,jet,color,weak,_⟩ :=
    marked_spatial_execution a s Ω n I z F τ j t hp
  refine ⟨J,q,sub,inside,qΩ,time,displaced,old,lost,run,color,weak,?_,?_⟩
  · rw [source_derivative_readback,jet,actual_fermion_formed_connection_response]
    rfl
  · intro g
    refine ⟨?_,?_,?_⟩
    · simp only [rawFieldRun,run,Option.bind_some,
        show rawFieldExecute a s Ω n I (.gauge g) (cutSource J Y) =
          some (rawFieldGauge a s Ω n I g (cutSource J Y)) from rfl]
    · intro mu left right
      exact actual_formed_fermion_entry_derivative I (Y).point g mu left right
    · intro weights
      have frame := spatial_frame_combination I J (Y).point inside (Y).potential g weights
      rw [connectionWithin_readback J (Y).point inside,actual_fermion_formed_connection_response] at frame
      simp only [source_derivative_readback]
      exact frame

end Source
/-- Original spatial coordinate line at the point of the occupied connection. -/
def spatialLine (p : CoordinatePoint) (t : ℝ) : CoordinatePoint :=
  fun j => if j = 1 then p j + t else p j

/-- Both the original coordinate open and its smaller open contain an entire
    germ of this one spatial line at their common point. -/
theorem common_spatial_segment (U J : Opens CoordinatePoint) (sub : J ≤ U)
    (p : CoordinatePoint) (hp : p ∈ J) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Metric.ball (0 : ℝ) r,
      spatialLine p t ∈ J ∧ spatialLine p t ∈ U := by
  have cont : Continuous (spatialLine p) := by
    apply continuous_pi
    intro j
    by_cases h : j = 1
    · simpa only [spatialLine, if_pos h] using
        (continuous_const.add continuous_id : Continuous (fun t : ℝ => p j + t))
    · simpa only [spatialLine, if_neg h] using
        (continuous_const : Continuous (fun _ : ℝ => p j))
  have h0 : spatialLine p 0 = p := by funext j; simp [spatialLine]
  have member : (0 : ℝ) ∈ spatialLine p ⁻¹' (J : Set CoordinatePoint) := by
    change spatialLine p 0 ∈ J
    rwa [h0]
  obtain ⟨r, hr, ball⟩ := Metric.isOpen_iff.mp (J.isOpen.preimage cont) 0 member
  exact ⟨r,hr,fun t ht => ⟨ball ht,sub (ball ht)⟩⟩

/-- The spatial coefficient of the original occupied color connection is
    constant on this line, including away from the marked point. -/
private theorem lineCoefficient (p q : CoordinatePoint) :
    (occupiedConnectionAt p).color 1 q = colorY := by
  simp [occupiedConnectionAt, actualConstantColorPotential, constantNonabelianJet]

private theorem diagonal_action (v : Fin 3 → ℂ) (i : Fin 3) :
    colorY.mulVec v i = colorY i i * v i := by
  fin_cases i <;> simp [colorY, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Coordinate solution of the finite carrier equation for this actual
    diagonal color coefficient in direction 1 of the occupied source. -/
def colorAxisTransport (t : ℝ) (v : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  Complex.exp ((t : ℂ) * (-colorY i i)) * v i

theorem color_transport_composes (s t : ℝ) (v : Fin 3 → ℂ) :
    colorAxisTransport (s + t) v = colorAxisTransport t (colorAxisTransport s v) := by
  funext i
  simp only [colorAxisTransport, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

/-- The finite inverse on the original color carrier is transport for the
    negative increment. These maps are linear on the entire color fibre. -/
def colorAxisEquiv (t : ℝ) : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun := colorAxisTransport t
  invFun := colorAxisTransport (-t)
  left_inv v := by
    rw [← color_transport_composes, add_neg_cancel]
    funext i
    simp [colorAxisTransport]
  right_inv v := by
    rw [← color_transport_composes, neg_add_cancel]
    funext i
    simp [colorAxisTransport]
  map_add' v w := by
    funext i
    simp [colorAxisTransport, mul_add]
  map_smul' z v := by
    funext i
    change _ * (z * v i) = z * (_ * v i)
    ring

/-- The returned map starts at the original vector and solves the
    source-coefficient ODE at every point of the segment. -/
theorem occupied_color_transport_equation (p : CoordinatePoint) (v : Fin 3 → ℂ) :
    colorAxisTransport 0 v = v ∧ ∀ (t : ℝ) (i : Fin 3),
      HasDerivAt (fun u : ℝ => colorAxisTransport u v i)
        (-(((occupiedConnectionAt p).color 1 (spatialLine p t)).mulVec (colorAxisTransport t v) i)) t := by
  constructor
  · funext i
    simp [colorAxisTransport]
  · intro t i
    have lin : HasDerivAt (fun z : ℂ => z * (-colorY i i)) (-colorY i i) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const (-colorY i i)
    rw [lineCoefficient,diagonal_action]
    apply ((lin.cexp.mul_const (v i)).comp_ofReal).congr_deriv
    unfold colorAxisTransport
    ring

/-- Differentiate the actual inverse carrier map applied to a section
    along the common spatial line. Its derivative is the restricted color
    connection on that section, with the same matrix acting on the original
    carrier value at zero. -/
theorem inverse_transport_reads_restricted_jet (J : Opens CoordinatePoint)
    (p : CoordinatePoint) (hp : p ∈ J) (s : ℝ → Fin 3 → ℂ) (ds : Fin 3 → ℂ)
    (hs : ∀ i, HasDerivAt (fun t => s t i) (ds i) 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => (colorAxisEquiv t).symm (s t) i)
      (ds i + ((connectionWithin J p (occupiedConnectionAt p)).color.value 1).mulVec (s 0) i) 0 := by
  have lin : HasDerivAt (fun z : ℂ => z * colorY i i) (colorY i i) ((0 : ℝ) : ℂ) := by
    simpa using (hasDerivAt_id (0 : ℂ)).mul_const (colorY i i)
  have eqfun : (fun t : ℝ => (colorAxisEquiv t).symm (s t) i) =
      (fun t : ℝ => Complex.exp ((t : ℂ) * colorY i i) * s t i) := by
    funext t
    change Complex.exp (((-t : ℝ) : ℂ) * (-colorY i i)) * s t i = _
    rw [Complex.ofReal_neg, neg_mul_neg]
  rw [eqfun,connectionWithin_readback J p hp]
  change HasDerivAt _ (ds i + ((occupiedConnectionAt p).color 1 p).mulVec (s 0) i) 0
  rw [lineCoefficient, diagonal_action]
  apply (lin.cexp.comp_ofReal.mul (hs i)).congr_deriv
  simp [add_comm, mul_comm]

end AASC.SMOriginalFermionRestriction157


#check AASC.SMOriginalFermionRestriction157.spatial_covariant_operand
#print axioms AASC.SMOriginalFermionRestriction157.spatial_covariant_operand
#check AASC.SMOriginalFermionRestriction157.covariant_coordinate_readback
#print axioms AASC.SMOriginalFermionRestriction157.covariant_coordinate_readback
#check AASC.SMOriginalFermionRestriction157.direction_combination_injective
#print axioms AASC.SMOriginalFermionRestriction157.direction_combination_injective
#check AASC.SMOriginalFermionRestriction157.spatial_frame_row
#print axioms AASC.SMOriginalFermionRestriction157.spatial_frame_row
#check AASC.SMOriginalFermionRestriction157.spatial_frame_combination
#print axioms AASC.SMOriginalFermionRestriction157.spatial_frame_combination
#check AASC.SMOriginalFermionRestriction157.source_derivative_readback
#print axioms AASC.SMOriginalFermionRestriction157.source_derivative_readback
#check AASC.SMOriginalFermionRestriction157.marked_fermion_execution
#print axioms AASC.SMOriginalFermionRestriction157.marked_fermion_execution
#check AASC.SMOriginalFermionRestriction157.common_spatial_segment
#print axioms AASC.SMOriginalFermionRestriction157.common_spatial_segment
#check AASC.SMOriginalFermionRestriction157.colorAxisTransport
#print axioms AASC.SMOriginalFermionRestriction157.colorAxisTransport
#check AASC.SMOriginalFermionRestriction157.color_transport_composes
#print axioms AASC.SMOriginalFermionRestriction157.color_transport_composes
#check AASC.SMOriginalFermionRestriction157.colorAxisEquiv
#print axioms AASC.SMOriginalFermionRestriction157.colorAxisEquiv
#check AASC.SMOriginalFermionRestriction157.occupied_color_transport_equation
#print axioms AASC.SMOriginalFermionRestriction157.occupied_color_transport_equation
#check AASC.SMOriginalFermionRestriction157.inverse_transport_reads_restricted_jet
#print axioms AASC.SMOriginalFermionRestriction157.inverse_transport_reads_restricted_jet
