import SSMCustodialMatterInternalAction
import SSMCustodialMatterWholeAction
import SSMFermionJetActualGenerators

/-! Coordinate-dual rows of the actual custodial field action. The inverse
parameter is derived; no transformed generator or kinetic square is assumed. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open Matrix CustodialScalar GradedGauge
universe u
variable (I : Type u) [Fintype I]

theorem actual_right_full_profile_square (R : SU2) (v : OddIndex I → ℂ)
    (a : FermionInternalIndex I) (s : Fin 2) :
    oddRightHom I R v (fermionFieldIndex I (a,s))=
      ∑ b,internalRightMatrix I R a b*v (fermionFieldIndex I (b,s)) := by
  change oddRight I R v (fermionFieldIndex I (a,s))=_
  rw [actual_internal_right_false_square,← actual_internal_matrix_action]
  rfl

theorem actual_right_full_conjugate_profile_square (R : SU2) (v : OddIndex I → ℂ)
    (a : FermionInternalIndex I) (s : Fin 2) :
    oddRightHom I R v (fermionConjugateFieldIndex I (a,s))=
      ∑ b,star (internalRightMatrix I R a b)*v (fermionConjugateFieldIndex I (b,s)) := by
  have h := congrFun (actual_odd_profile_hc_square I R v) (fermionFieldIndex I (a,s))
  change oddRightHom I R (fun k => star (v (oddConjugateIndex I k)))
      (fermionFieldIndex I (a,s))=star (oddRightHom I R v
        (oddConjugateIndex I (fermionFieldIndex I (a,s)))) at h
  rw [actual_right_full_profile_square,fermion_field_conjugation] at h
  have e := congrArg star h
  simpa only [star_sum,StarMul.star_mul,star_star,fermion_field_conjugation,mul_comm] using e.symm

theorem actual_right_dual_field_basis (R : SU2) (a : FermionInternalIndex I) (s : Fin 2) :
    oddRightFree I R (Finsupp.single (fermionFieldIndex I (a,s)) 1)=
      ∑ b,internalRightMatrix I R⁻¹ a b • Finsupp.single (fermionFieldIndex I (b,s)) (1:ℂ) := by
  classical
  unfold oddRightFree
  ext k
  rw [coordinate_dual_basis,actual_right_full_profile_square]
  simp only [Finsupp.coe_finset_sum,Finset.sum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp [Finsupp.single_apply,Pi.single_apply,eq_comm]

theorem actual_right_dual_conjugate_basis (R : SU2) (a : FermionInternalIndex I) (s : Fin 2) :
    oddRightFree I R (Finsupp.single (fermionConjugateFieldIndex I (a,s)) 1)=
      ∑ b,star (internalRightMatrix I R⁻¹ a b) •
        Finsupp.single (fermionConjugateFieldIndex I (b,s)) (1:ℂ) := by
  classical
  unfold oddRightFree
  ext k
  rw [coordinate_dual_basis,actual_right_full_conjugate_profile_square]
  simp only [Finsupp.coe_finset_sum,Finset.sum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp [Finsupp.single_apply,Pi.single_apply,eq_comm]

end AASCKleinGordon.StructuralSM.CustodialMatter
