import SSMFermionJetWeylSpin
import SSMFermionJetGaugeCharges
import SSMFermionJetComponentReception
import SSMFermionJetVariationalReader

/-! Actual hypercharge current of the five received chiral species,
uniformly in the family carrier. Its potential is the Hermitian generator
computed from the physical unitary curve. The ordinary variation, h.c.
survival and nonzero coefficient are proved, not stored as certificates.
Local spacetime gauge covariance and source admission are separate duties. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open RetainedSource RetainedSource.GaugeFactorCommutant RetainedSource.GaugeTori LocalLaw
universe u
variable (I : Type u) [Fintype I]

def fermionHyperchargeCurrent : FermionJetLaw I :=
  fermionRealCurrent I fermionWeylBarSigma
    (fermionTemporalPotential I (fermionHyperchargeGenerator I))

theorem fermion_hypercharge_current_coefficient (f : ChiralSpecies) (i : I) :
    fermionCurrentCoefficient I
      (fermionSpeciesSlot I f i (chiralGaugeAnchor f),0)
      (fermionSpeciesSlot I f i (chiralGaugeAnchor f),0)
      (fermionHyperchargeCurrent I)=(hypercharge f : ℂ) := by
  rw [fermionHyperchargeCurrent,fermion_temporal_real_current_coefficient I _
    (fermion_hypercharge_generator_hermitian I),fermion_hypercharge_generator_anchor]

theorem fermion_hypercharge_current_nonzero (f : ChiralSpecies) (i : I) :
    fermionHyperchargeCurrent I≠0 :=
  fermion_temporal_real_current_nonzero I _ (fermion_hypercharge_generator_hermitian I)
    _ _ (fermion_hypercharge_generator_anchor_nonzero I f i)

theorem fermion_hypercharge_current_is_actual_kinetic_variation
    (A : FermionConnectionOperand I) (f : ChiralSpecies) (i : I) (t : ℝ) :
    HasDerivAt (fun r : ℝ => fermionCurrentCoefficient I
      (fermionSpeciesSlot I f i (chiralGaugeAnchor f),0)
      (fermionSpeciesSlot I f i (chiralGaugeAnchor f),0)
      (fermionRealKinetic I fermionWeylBarSigma
        (A+(r:ℂ) • fermionTemporalPotential I (fermionHyperchargeGenerator I))))
      (hypercharge f : ℂ) t := by
  have h := fermion_real_kinetic_reader_hasDerivAt I fermionWeylBarSigma A
    (fermionTemporalPotential I (fermionHyperchargeGenerator I)) fermion_weyl_bar_sigma_hermitian
    (fermion_temporal_potential_hermitian I _ (fermion_hypercharge_generator_hermitian I))
    (fermionSpeciesSlot I f i (chiralGaugeAnchor f),0)
    (fermionSpeciesSlot I f i (chiralGaugeAnchor f),0) t
  simpa [fermionWeylBarSigma,RetainedSource.FlatWeyl.barSigma,fermionTemporalPotential,
    Fin.sum_univ_succ,fermion_hypercharge_generator_anchor] using h

end AASCKleinGordon.StructuralSM.GradedGauge
