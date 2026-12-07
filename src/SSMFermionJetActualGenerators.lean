import SSMFermionJetActualMatrix

/-! Literal coordinate-dual generator receiving square. The row is the
actual inverse-group representation; it is derived from arbitrary full
profiles, not postulated from matching charges or generator labels. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open ActualGauge
universe u
variable (I : Type u) [Fintype I]

theorem actual_fermion_full_conjugate_profile_square (g : SMGroup) (v : OddIndex I → ℂ)
    (a : FermionInternalIndex I) (s : Fin 2) :
    physicalOddRepresentation I g v (fermionConjugateFieldIndex I (a,s))=
      ∑ b,star (fermionActualGaugeMatrix I g a b)*v (fermionConjugateFieldIndex I (b,s)) := by
  have h := congrFun (actual_odd_conjugate_profile_commutes I g v) (fermionFieldIndex I (a,s))
  rw [actual_fermion_full_profile_square] at h
  simp only [conjugateProfile,fermion_field_conjugation] at h
  have e := congrArg star h
  simpa only [star_sum,star_mul,star_star,mul_comm] using e.symm

theorem actual_fermion_dual_field_basis (g : SMGroup)
    (a : FermionInternalIndex I) (s : Fin 2) :
    freeCoordinateDualRepresentation (OddIndex I) (physicalOddRepresentation I) g
        (Finsupp.single (fermionFieldIndex I (a,s)) 1)=
      ∑ b,fermionActualGaugeMatrix I g⁻¹ a b •
        Finsupp.single (fermionFieldIndex I (b,s)) (1:ℂ) := by
  classical
  ext k
  rw [coordinate_dual_basis,actual_fermion_full_profile_square]
  simp only [Finsupp.coe_finset_sum,Finset.sum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp [Finsupp.single_apply,Pi.single_apply,eq_comm]

theorem actual_fermion_dual_conjugate_basis (g : SMGroup)
    (a : FermionInternalIndex I) (s : Fin 2) :
    freeCoordinateDualRepresentation (OddIndex I) (physicalOddRepresentation I) g
        (Finsupp.single (fermionConjugateFieldIndex I (a,s)) 1)=
      ∑ b,star (fermionActualGaugeMatrix I g⁻¹ a b) •
        Finsupp.single (fermionConjugateFieldIndex I (b,s)) (1:ℂ) := by
  classical
  ext k
  rw [coordinate_dual_basis,actual_fermion_full_conjugate_profile_square]
  simp only [Finsupp.coe_finset_sum,Finset.sum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp [Finsupp.single_apply,Pi.single_apply,eq_comm]

end AASCKleinGordon.StructuralSM.GradedGauge
