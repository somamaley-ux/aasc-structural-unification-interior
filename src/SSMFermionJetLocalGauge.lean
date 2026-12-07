import SSMFermionJetFirstGenerators
import SSMFermionJetLocalPolynomial

/-! Whole algebra covariance of the actual universal first-jet kinetic
law, including genuine product-reversing h.c. The coordinate pullback
uses the literal inverse group. Raw C18 connection-image and actual
spacetime jet realization are separate receiving squares. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u v
variable {K : Type u} [Fintype K] {V : Type v} [Ring V] [Algebra ℂ V]

theorem fermion_valued_kinetic_map (F : V ≃ₐ[ℂ] V) (sigma : FermionSpinConvention)
    (bar : K × Fin 2 → V) (D : Fin 4 → K × Fin 2 → V) :
    F (fermionValuedKinetic sigma bar D)=
      fermionValuedKinetic sigma (fun a => F (bar a)) (fun mu a => F (D mu a)) := by
  simp only [fermionValuedKinetic,map_smul,map_sum,map_mul]

variable (I : Type u) [Fintype I]
local instance : DecidableEq I := Classical.decEq I

def fermionActualConnectionTransform (g : ActualGauge.SMGroup)
    (C A : FermionConnectionOperand I) : FermionConnectionOperand I :=
  fun mu => fermionTransformedPotential (fermionActualGaugeMatrix I g⁻¹)
    (fermionActualGaugeMatrix I g) (C mu) (A mu)

theorem actual_fermion_first_covariant_image (g : ActualGauge.SMGroup)
    (C A : FermionConnectionOperand I) (mu : Fin 4) (a : FermionInternalIndex I) (s : Fin 2) :
    actualFermionRowFirstLawEquiv I g C (fermionCovariantDerivative I A mu (a,s))=
      (fermionRowApply (fermionActualGaugeMatrix I g⁻¹) (fun k => fermionRawDerivative I mu (k,s))+
        fermionRowApply (C mu) (fun k => fermionFieldGenerator I (k,s) none)+
        (-Complex.I) • fermionRowApply (A mu)
          (fermionRowApply (fermionActualGaugeMatrix I g⁻¹)
            (fun k => fermionFieldGenerator I (k,s) none))) a := by
  simp only [fermionCovariantDerivative,Pi.add_apply,fermionRawDerivative,
    fermionConnectionDirection,map_add,map_sum,map_smul,
    actual_fermion_first_field_derivative,actual_fermion_first_field_value,
    fermionRowApply,Pi.smul_apply,Finset.smul_sum,smul_smul,mul_assoc]

theorem actual_fermion_first_conjugate_value_pair (g : ActualGauge.SMGroup)
    (C : FermionConnectionOperand I) (a : FermionSpinIndex I) :
    actualFermionRowFirstLawEquiv I g C (fermionConjugateGenerator I a none)=
      fermionRowApply ((fermionActualGaugeMatrix I g⁻¹).map star)
        (fun k => fermionConjugateGenerator I (k,a.2) none) a.1 := by
  rcases a with ⟨a,s⟩
  exact actual_fermion_first_conjugate_value I g C a s

theorem actual_fermion_first_covariant_image_pair (g : ActualGauge.SMGroup)
    (C A : FermionConnectionOperand I) (mu : Fin 4) (a : FermionSpinIndex I) :
    actualFermionRowFirstLawEquiv I g C (fermionCovariantDerivative I A mu a)=
      (fermionRowApply (fermionActualGaugeMatrix I g⁻¹) (fun k => fermionRawDerivative I mu (k,a.2))+
        fermionRowApply (C mu) (fun k => fermionFieldGenerator I (k,a.2) none)+
        (-Complex.I) • fermionRowApply (A mu)
          (fermionRowApply (fermionActualGaugeMatrix I g⁻¹)
            (fun k => fermionFieldGenerator I (k,a.2) none))) a.1 := by
  rcases a with ⟨a,s⟩
  exact actual_fermion_first_covariant_image I g C A mu a s

theorem actual_fermion_first_kinetic_half_covariance (g : ActualGauge.SMGroup)
    (C A : FermionConnectionOperand I) (sigma : FermionSpinConvention) :
    actualFermionRowFirstLawEquiv I g C
      (fermionKineticHalf I sigma (fermionActualConnectionTransform I g C A))=
        fermionKineticHalf I sigma A := by
  unfold fermionKineticHalf
  rw [← fermion_valued_kinetic_actual_square,fermion_valued_kinetic_map]
  simp_rw [actual_fermion_first_conjugate_value_pair,actual_fermion_first_covariant_image_pair]
  exact fermion_local_kinetic_polynomial_square I sigma
    (fermionActualGaugeMatrix I g⁻¹) (fermionActualGaugeMatrix I g) C
    (fermion_actual_gauge_matrix_inverse_right I g) (fermion_actual_gauge_matrix_unitary I g⁻¹) A

theorem actual_fermion_first_real_kinetic_covariance (g : ActualGauge.SMGroup)
    (C A : FermionConnectionOperand I) (sigma : FermionSpinConvention) :
    actualFermionRowFirstLawEquiv I g C
      (fermionRealKinetic I sigma (fermionActualConnectionTransform I g C A))=
        fermionRealKinetic I sigma A := by
  unfold fermionRealKinetic fermionRealCompletion
  rw [map_smul,map_add,← actual_fermion_row_first_law_hc,
    actual_fermion_first_kinetic_half_covariance]

end AASCKleinGordon.StructuralSM.GradedGauge
