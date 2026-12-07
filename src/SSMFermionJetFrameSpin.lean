import SSMFermionJetWeylSpin
import SSMRetainedPointwiseWeylEH

/-! The actual frame and inverse-frame clock covector are paired before
forming the current. This finite pointwise construction uses the admitted
metric's frame; it supplies neither a preferred metric nor global spin data. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open AASCSemanticExhaustion RetainedSource.FlatWeyl
universe u

def fermionFrameSpin (B : CoordinatePoint ≃L[ℝ] CoordinatePoint) : FermionSpinConvention :=
  transportedBarSigma (coordinateFrameMatrix B).transpose

def fermionFrameClock (B : CoordinatePoint ≃L[ℝ] CoordinatePoint) (mu : Fin 4) : ℝ :=
  coordinateFrameMatrix B.symm 0 mu

theorem fermion_frame_spin_hermitian (B : CoordinatePoint ≃L[ℝ] CoordinatePoint) (mu : Fin 4) :
    (fermionFrameSpin B mu).IsHermitian := by
  simpa only [fermionFrameSpin,Matrix.star_eq_conjTranspose] using
    transported_bar_sigma_hermitian (coordinateFrameMatrix B).transpose mu

theorem fermion_frame_clock_spin (B : CoordinatePoint ≃L[ℝ] CoordinatePoint) :
    (∑ mu : Fin 4,(fermionFrameClock B mu : ℂ) • fermionFrameSpin B mu)=
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have row (a : Fin 4) :
      (∑ mu : Fin 4,(fermionFrameClock B mu : ℂ)*(coordinateFrameMatrix B mu a : ℂ))=
        if (0 : Fin 4)=a then 1 else 0 := by
    have h := congrArg (fun M : Tensor2 => M 0 a) (coordinateFrameMatrix_left_inverse B)
    change (∑ mu : Fin 4,coordinateFrameMatrix B.symm 0 mu*coordinateFrameMatrix B mu a)=
      if (0 : Fin 4)=a then 1 else 0 at h
    have hc := congrArg (fun r : ℝ => (r : ℂ)) h
    push_cast at hc
    simpa only [fermionFrameClock,apply_ite,Complex.ofReal_one,Complex.ofReal_zero] using hc
  simp only [fermionFrameSpin,transportedBarSigma,Matrix.transpose_apply,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,row]
  simp [barSigma]

variable (I : Type u) [Fintype I]

def fermionFramePotential (B : CoordinatePoint ≃L[ℝ] CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) : FermionConnectionOperand I :=
  fun mu => (fermionFrameClock B mu : ℂ) • T

omit [Fintype I] in
theorem fermion_frame_potential_hermitian (B : CoordinatePoint ≃L[ℝ] CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ)
    (hT : T.IsHermitian) (mu : Fin 4) : (fermionFramePotential I B T mu).IsHermitian := by
  ext a b
  have ht : star (T b a)=T a b := congrArg (fun M => M a b) hT
  change star ((fermionFrameClock B mu : ℂ)*T b a)=(fermionFrameClock B mu : ℂ)*T a b
  rw [star_mul,ht]
  simp [mul_comm]

omit [Fintype I] in
theorem fermion_frame_current_matrix (B : CoordinatePoint ≃L[ℝ] CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ)
    (a b : FermionSpinIndex I) :
    fermionCurrentMatrix I (fermionFrameSpin B) (fermionFramePotential I B T) a b=
      (if a.2=b.2 then 1 else 0)*T a.1 b.1 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a.2 b.2) (fermion_frame_clock_spin B)
  change (∑ mu : Fin 4,(fermionFrameClock B mu : ℂ)*fermionFrameSpin B mu a.2 b.2)=
    if a.2=b.2 then 1 else 0 at h
  change (∑ mu : Fin 4,fermionFrameSpin B mu a.2 b.2*
    ((fermionFrameClock B mu : ℂ)*T a.1 b.1))=_
  calc
    _=(∑ mu : Fin 4,(fermionFrameClock B mu : ℂ)*fermionFrameSpin B mu a.2 b.2)*T a.1 b.1 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro mu _
      ring
    _=_ := by rw [h]

end AASCKleinGordon.StructuralSM.GradedGauge
