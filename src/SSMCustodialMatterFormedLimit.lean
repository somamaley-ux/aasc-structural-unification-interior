import SSMFermionFormedConnection

/-! An explicit original external-coupling-zero target receiver. Color and
weak fields are literally retained, the coupling-weighted abelian input is
zero. This is not a same-target presentation equivalence of full SM data,
and no positive LocalLawParameters are changed. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open Matrix AASCSemanticExhaustion AASCMetricConstruction
open PhysicalOperative GradedGauge
open RetainedSource.FlatWeyl RetainedSource.GaugeTori
open RetainedSource.GaugeFactorCommutant RetainedSource.GaugeConnectionImage

def phaseZeroConnection (p : CoordinatePoint) (A : FormedConnectionAt p) :
    FormedConnectionAt p where
  color := A.color
  weak := A.weak
  abelian := fun _ _ => 0
  colorRegular := A.colorRegular
  weakRegular := A.weakRegular
  abelianRegular := fun _ => differentiableAt_const _
  colorSkew := A.colorSkew
  colorTrace := A.colorTrace
  weakSkew := A.weakSkew
  weakTrace := A.weakTrace
  abelianSkew := by intros;simp

theorem actual_phase_zero_color (p : CoordinatePoint) (A : FormedConnectionAt p) :
    (phaseZeroConnection p A).color=A.color := rfl

theorem actual_phase_zero_weak (p : CoordinatePoint) (A : FormedConnectionAt p) :
    (phaseZeroConnection p A).weak=A.weak := rfl

theorem actual_phase_zero_abelian (p : CoordinatePoint) (A : FormedConnectionAt p) :
    (phaseZeroConnection p A).abelian=0 := rfl

theorem actual_phase_zero_up_color (p : CoordinatePoint) (A : FormedConnectionAt p)
    (mu : Fin 4) :
    formedPhysicalImage p (phaseZeroConnection p A) mu .upConjugate=
      Complex.I • (A.color mu p).map star := by
  simp [formedPhysicalImage,phaseZeroConnection,physicalLieImage,rawLieImage]

theorem actual_phase_zero_down_color (p : CoordinatePoint) (A : FormedConnectionAt p)
    (mu : Fin 4) :
    formedPhysicalImage p (phaseZeroConnection p A) mu .downConjugate=
      Complex.I • (A.color mu p).map star := by
  simp [formedPhysicalImage,phaseZeroConnection,physicalLieImage,rawLieImage]

theorem actual_phase_zero_up_down_equal (p : CoordinatePoint) (A : FormedConnectionAt p)
    (mu : Fin 4) :
    formedPhysicalImage p (phaseZeroConnection p A) mu .upConjugate=
      formedPhysicalImage p (phaseZeroConnection p A) mu .downConjugate := by
  rw [actual_phase_zero_up_color,actual_phase_zero_down_color]

theorem actual_phase_zero_lepton_weak (p : CoordinatePoint) (A : FormedConnectionAt p)
    (mu : Fin 4) :
    formedPhysicalImage p (phaseZeroConnection p A) mu .leptonDoublet=
      Complex.I • A.weak mu p := by
  simp [formedPhysicalImage,phaseZeroConnection,physicalLieImage,rawLieImage]

theorem actual_phase_zero_charged_singlet (p : CoordinatePoint) (A : FormedConnectionAt p)
    (mu : Fin 4) :
    formedPhysicalImage p (phaseZeroConnection p A) mu .chargedConjugate=0 := by
  simp [formedPhysicalImage,phaseZeroConnection,physicalLieImage,rawLieImage]

theorem actual_phase_zero_full_fermion_operand_hermitian
    (I : Type*) [Fintype I] (p : CoordinatePoint) (A : FormedConnectionAt p)
    (mu : Fin 4) :
    (fermionFormedConnection I p (phaseZeroConnection p A) mu).IsHermitian :=
  actual_formed_fermion_connection_hermitian I p (phaseZeroConnection p A) mu

end AASCKleinGordon.StructuralSM.CustodialMatter
