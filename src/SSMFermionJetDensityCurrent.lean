import SSMFermionJetPointwiseCurrent
import NativeClockHilbertSourceComponents

/-! Finite fermion kinetic DENSITY at the same admitted EH operand.
The actual positive Lorentz-volume factor is retained in the potential
variation and current, rather than replacing the density by a bare matrix.
No metric variation, integrated Ward identity or quantum current is claimed. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open AASCSemanticExhaustion AASCMetricConstruction RetainedSource.FlatWeyl
universe u
variable {Ω : TopologicalSpace.Opens CoordinatePoint}

theorem fermion_eh_volume_positive (H : MetricSourceProbe Ω)
    (inside : H∈wickOriginalMetricNeighborhood Ω) (p : CoordinatePoint) :
    0<nativeRealClockVolume (originalEHActMetric H p) := by
  apply Real.sqrt_pos.2
  exact abs_pos.mpr (ne_of_lt (native_lorentz_frame_determinant_negative (originalEHActMetric H) p
    (admittedEHPointFrame H inside p) (admitted_eh_point_frame_receipt H inside p)))

variable (I : Type u) [Fintype I]

def fermionEHKineticDensity (H : MetricSourceProbe Ω) (inside : H∈wickOriginalMetricNeighborhood Ω)
    (p : CoordinatePoint) (A : FermionConnectionOperand I) : FermionJetLaw I :=
  (nativeRealClockVolume (originalEHActMetric H p) : ℂ) •
    fermionRealKinetic I (fermionFrameSpin (admittedEHPointFrame H inside p)) A

def fermionEHCurrentDensity (H : MetricSourceProbe Ω) (inside : H∈wickOriginalMetricNeighborhood Ω)
    (p : CoordinatePoint) (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) :
    FermionJetLaw I := (nativeRealClockVolume (originalEHActMetric H p) : ℂ) •fermionEHCurrent I H inside p T

theorem fermion_eh_current_density_coefficient (H : MetricSourceProbe Ω)
    (inside : H∈wickOriginalMetricNeighborhood Ω) (p : CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) (hT : T.IsHermitian)
    (a b : FermionInternalIndex I) :
    fermionCurrentCoefficient I (a,0) (b,0) (fermionEHCurrentDensity I H inside p T)=
      (nativeRealClockVolume (originalEHActMetric H p) : ℂ)*T a b := by
  rw [fermionEHCurrentDensity,fermion_current_coefficient_smul,fermion_eh_current_coefficient I H inside p T hT]

theorem fermion_eh_current_density_nonzero (H : MetricSourceProbe Ω)
    (inside : H∈wickOriginalMetricNeighborhood Ω) (p : CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) (hT : T.IsHermitian)
    (a b : FermionInternalIndex I) (h : T a b≠0) : fermionEHCurrentDensity I H inside p T≠0 := by
  intro hz
  have e := fermion_eh_current_density_coefficient I H inside p T hT a b
  rw [hz] at e
  have nz : (nativeRealClockVolume (originalEHActMetric H p) : ℂ)*T a b≠0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (fermion_eh_volume_positive H inside p))) h
  exact nz (by simpa [fermionCurrentCoefficient,ChargedPolynomial.readOddPair] using e.symm)

theorem fermion_eh_density_actual_potential_derivative (H : MetricSourceProbe Ω)
    (inside : H∈wickOriginalMetricNeighborhood Ω) (p : CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) (hT : T.IsHermitian)
    (A : FermionConnectionOperand I) (a b : FermionInternalIndex I) (t : ℝ) :
    HasDerivAt (fun r : ℝ => fermionCurrentCoefficient I (a,0) (b,0)
      (fermionEHKineticDensity I H inside p
        (A+(r:ℂ) • fermionFramePotential I (admittedEHPointFrame H inside p) T)))
      ((nativeRealClockVolume (originalEHActMetric H p) : ℂ)*T a b) t := by
  simp only [fermionEHKineticDensity,fermion_current_coefficient_smul]
  exact (fermion_frame_current_is_actual_variation I (admittedEHPointFrame H inside p) T hT A a b t).const_mul _

end AASCKleinGordon.StructuralSM.GradedGauge
