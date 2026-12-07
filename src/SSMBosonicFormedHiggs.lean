import SSMBosonicHiggsKinetic

/-! Actual Higgs functions supply their first jets. Both the Higgs
representation derivative and triangular term are derived, before invoking
the algebraic covariant-jet square. Only scalar-entry line derivatives are
claimed; no Gateaux-to-Frechet inference is used. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.BosonicJet
open Matrix AASCSemanticExhaustion
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.PhysicalOperative

structure FormedHiggsAt (p : CoordinatePoint) where
  value : CoordinatePoint → HiggsValue
  regular : ∀ k, DifferentiableAt ℝ (fun x => value x k) p

def formedHiggsFirstJet (p : CoordinatePoint) (H : FormedHiggsAt p) : HiggsFirstJet :=
  fun mu k => fderiv ℝ (fun x => H.value x k) p (originalCoordinateDirection mu)

theorem actual_formed_higgs_entry_line (p : CoordinatePoint) (H : FormedHiggsAt p)
    (mu : Fin 4) (k : Fin 2) :
    HasDerivAt (fun t => H.value (actualGaugeCoordinateLine p (originalCoordinateDirection mu) t) k)
      (formedHiggsFirstJet p H mu k) 0 :=
  (H.regular k).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (actual_coordinate_line_derivative p (originalCoordinateDirection mu))
    (by simp [actualGaugeCoordinateLine])

def transformedHiggsFunction (g : GlobalPhysicalGaugeFunction)
    (H : CoordinatePoint → HiggsValue) (x : CoordinatePoint) : HiggsValue :=
  (higgsMatrix (g.value x)).mulVec (H x)

theorem actual_higgs_matrix_entry_regular (p : CoordinatePoint)
    (g : GlobalPhysicalGaugeFunction) (i k : Fin 2) :
    DifferentiableAt ℝ (fun x => higgsMatrix (g.value x) i k) p := by
  have hz : DifferentiableAt ℝ (fun x => abelianFunction g.value x ^ 3) p :=
    (g.abelianSmooth.contDiffAt.differentiableAt (by norm_num)).pow 3
  have hw : DifferentiableAt ℝ (fun x => weakFunction g.value x i k) p :=
    (matrixEntryRealCLM i k).differentiableAt.comp p
    (g.weakSmooth.contDiffAt.differentiableAt (by norm_num))
  simpa only [higgsMatrix, Matrix.smul_apply, smul_eq_mul, zpow_ofNat] using hz.mul hw

def transformedFormedHiggs (p : CoordinatePoint) (H : FormedHiggsAt p)
    (g : GlobalPhysicalGaugeFunction) : FormedHiggsAt p where
  value := transformedHiggsFunction g H.value
  regular i := DifferentiableAt.fun_sum (u := Finset.univ)
    (fun k _ => (actual_higgs_matrix_entry_regular p g i k).mul (H.regular k))

def actualHiggsFunctionFirstJet (p : CoordinatePoint) (H : CoordinatePoint → HiggsValue) :
    HiggsFirstJet := fun mu k =>
  deriv (fun t => H (actualGaugeCoordinateLine p (originalCoordinateDirection mu) t) k) 0

theorem actual_formed_higgs_jet_is_derivative (p : CoordinatePoint) (H : FormedHiggsAt p) :
    actualHiggsFunctionFirstJet p H.value = formedHiggsFirstJet p H := by
  funext mu k
  exact (actual_formed_higgs_entry_line p H mu k).deriv

theorem actual_transformed_higgs_entry_derivative (p : CoordinatePoint)
    (H : FormedHiggsAt p) (g : GlobalPhysicalGaugeFunction) (mu : Fin 4) (i : Fin 2) :
    HasDerivAt
      (fun t => transformedHiggsFunction g H.value
        (actualGaugeCoordinateLine p (originalCoordinateDirection mu) t) i)
      (((higgsMatrix (g.value p)).mulVec (formedHiggsFirstJet p H mu) +
        (formedHiggsVelocity p g mu).mulVec (H.value p)) i) 0 := by
  have hd (k : Fin 2) := (actual_smooth_higgs_entry_derivative p g mu i k).mul
    (actual_formed_higgs_entry_line p H mu k)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hd k)
  convert hs using 1
  simp only [actualGaugeCoordinateLine, zero_smul, add_zero, Pi.add_apply,
    Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  exact add_comm _ _

theorem actual_transformed_higgs_first_jet (p : CoordinatePoint)
    (H : FormedHiggsAt p) (g : GlobalPhysicalGaugeFunction) :
    actualHiggsFunctionFirstJet p (transformedHiggsFunction g H.value) =
      fun mu => (higgsMatrix (g.value p)).mulVec (formedHiggsFirstJet p H mu) +
        (formedHiggsVelocity p g mu).mulVec (H.value p) := by
  funext mu k
  exact (actual_transformed_higgs_entry_derivative p H g mu k).deriv

theorem actual_transformed_formed_higgs_first_jet (p : CoordinatePoint)
    (H : FormedHiggsAt p) (g : GlobalPhysicalGaugeFunction) :
    formedHiggsFirstJet p (transformedFormedHiggs p H g) =
      fun mu => (higgsMatrix (g.value p)).mulVec (formedHiggsFirstJet p H mu) +
        (formedHiggsVelocity p g mu).mulVec (H.value p) := by
  rw [← actual_formed_higgs_jet_is_derivative]
  exact actual_transformed_higgs_first_jet p H g

theorem actual_formed_higgs_covariant_derivative_square (p : CoordinatePoint)
    (A : FormedConnectionAt p) (H : FormedHiggsAt p) (g : GlobalPhysicalGaugeFunction) :
    covariantHiggsJet (formedRawHiggsConnection p (transformedFormedConnection p A g))
      (transformedHiggsFunction g H.value p)
      (actualHiggsFunctionFirstJet p (transformedHiggsFunction g H.value)) =
      fun mu => (higgsMatrix (g.value p)).mulVec
        (covariantHiggsJet (formedRawHiggsConnection p A) (H.value p) (formedHiggsFirstJet p H) mu) := by
  have hb := funext (fun mu => actual_formed_raw_higgs_connection_image p A g mu)
  rw [actual_transformed_higgs_first_jet]
  rw [hb]
  exact actual_covariant_higgs_first_jet_square _ _ _ _ _

theorem actual_formed_higgs_density_gauge_invariant (G : NativeRealMatrix) (lam v : ℝ)
    (p : CoordinatePoint) (A : FormedConnectionAt p) (H : FormedHiggsAt p)
    (g : GlobalPhysicalGaugeFunction) :
    fullHiggsDensity G lam v (formedRawHiggsConnection p (transformedFormedConnection p A g))
      (transformedHiggsFunction g H.value p)
      (actualHiggsFunctionFirstJet p (transformedHiggsFunction g H.value)) =
      fullHiggsDensity G lam v (formedRawHiggsConnection p A) (H.value p) (formedHiggsFirstJet p H) := by
  have hb := funext (fun mu => actual_formed_raw_higgs_connection_image p A g mu)
  rw [actual_transformed_higgs_first_jet]
  rw [hb]
  exact actual_full_higgs_density_invariant _ _ _ _ _ _ _ _

end AASCKleinGordon.StructuralSM.BosonicJet
