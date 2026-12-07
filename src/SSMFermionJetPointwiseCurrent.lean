import SSMFermionJetFrameSpin
import SSMFermionJetVariationalReader

/-! Computed finite current at EACH actual admitted EH operand. The frame
and the direction of the potential variation are constructed together.
This is a pointwise first-jet statement, not a global spin-frame or PDE
existence theorem and not an original source-admission certificate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open AASCSemanticExhaustion AASCMetricConstruction RetainedSource.FlatWeyl
universe u
variable (I : Type u) [Fintype I]

def fermionFrameRealCurrent (B : CoordinatePoint ≃L[ℝ] CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) : FermionJetLaw I :=
  fermionRealCurrent I (fermionFrameSpin B) (fermionFramePotential I B T)

theorem fermion_frame_real_current_coefficient (B : CoordinatePoint ≃L[ℝ] CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ)
    (hT : T.IsHermitian) (a b : FermionInternalIndex I) :
    fermionCurrentCoefficient I (a,0) (b,0) (fermionFrameRealCurrent I B T)=T a b := by
  rw [fermionFrameRealCurrent,fermion_real_current_actual_coefficient I _ _
    (fermion_frame_spin_hermitian B) (fermion_frame_potential_hermitian I B T hT)]
  change fermionCurrentMatrix I (fermionFrameSpin B) (fermionFramePotential I B T) (a,0) (b,0)=_
  simpa only [ite_true,one_mul] using fermion_frame_current_matrix I B T (a,0) (b,0)

theorem fermion_frame_real_current_nonzero (B : CoordinatePoint ≃L[ℝ] CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ)
    (hT : T.IsHermitian) (a b : FermionInternalIndex I) (h : T a b≠0) :
    fermionFrameRealCurrent I B T≠0 := by
  intro hz
  have e := fermion_frame_real_current_coefficient I B T hT a b
  rw [hz] at e
  exact h (by simpa [fermionCurrentCoefficient,ChargedPolynomial.readOddPair] using e.symm)

theorem fermion_frame_current_is_actual_variation (B : CoordinatePoint ≃L[ℝ] CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) (hT : T.IsHermitian)
    (A : FermionConnectionOperand I) (a b : FermionInternalIndex I) (t : ℝ) :
    HasDerivAt (fun r : ℝ => fermionCurrentCoefficient I (a,0) (b,0)
      (fermionRealKinetic I (fermionFrameSpin B) (A+(r:ℂ) • fermionFramePotential I B T))) (T a b) t := by
  have h := fermion_real_kinetic_reader_hasDerivAt I (fermionFrameSpin B) A
    (fermionFramePotential I B T) (fermion_frame_spin_hermitian B)
    (fermion_frame_potential_hermitian I B T hT) (a,0) (b,0) t
  have hc := fermion_frame_current_matrix I B T (a,0) (b,0)
  change (∑ mu,fermionFrameSpin B mu 0 0*fermionFramePotential I B T mu a b)=_ at hc
  simpa only [ite_true,one_mul,hc] using h

variable {Ω : TopologicalSpace.Opens CoordinatePoint}

def fermionEHCurrent (H : MetricSourceProbe Ω) (inside : H∈wickOriginalMetricNeighborhood Ω)
    (p : CoordinatePoint) (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) :
    FermionJetLaw I := fermionFrameRealCurrent I (admittedEHPointFrame H inside p) T

theorem fermion_eh_current_coefficient (H : MetricSourceProbe Ω)
    (inside : H∈wickOriginalMetricNeighborhood Ω) (p : CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ)
    (hT : T.IsHermitian) (a b : FermionInternalIndex I) :
    fermionCurrentCoefficient I (a,0) (b,0) (fermionEHCurrent I H inside p T)=T a b :=
  fermion_frame_real_current_coefficient I _ T hT a b

theorem fermion_eh_current_nonzero (H : MetricSourceProbe Ω)
    (inside : H∈wickOriginalMetricNeighborhood Ω) (p : CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ)
    (hT : T.IsHermitian) (a b : FermionInternalIndex I) (h : T a b≠0) :
    fermionEHCurrent I H inside p T≠0 := fermion_frame_real_current_nonzero I _ T hT a b h

omit [Fintype I] in
theorem fermion_eh_current_spin_is_same_inverse_metric (H : MetricSourceProbe Ω)
    (inside : H∈wickOriginalMetricNeighborhood Ω) (p : CoordinatePoint) (mu nu : Fin 4) :
    fermionFrameSpin (admittedEHPointFrame H inside p) mu*admittedEHCompanionSigma H inside p nu+
      fermionFrameSpin (admittedEHPointFrame H inside p) nu*admittedEHCompanionSigma H inside p mu=
      ((2*(originalEHActMetric H p)⁻¹ mu nu : ℝ):ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  actual_admitted_eh_clifford H inside p mu nu

end AASCKleinGordon.StructuralSM.GradedGauge
