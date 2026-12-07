import SSMCustodialMatterRightPair
import SSMCustodialMatterOddProfile
import SSMFermionJetCoordinates

/-! Computed action on the SAME finite internal fermion coordinates.
Unitary matrix membership is derived from the actual pair action; neither a
species-block classifier nor a kinetic-invariance conclusion is an input. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open Matrix CustodialScalar GradedGauge
universe u

def internalRight (I : Type u) (R : SU2)
    (x : FermionInternalIndex I → ℂ) : FermionInternalIndex I → ℂ
  | .inl q => x (.inl q)
  | .inr (.inl l) => x (.inr (.inl l))
  | .inr (.inr (.inl q)) =>
      conjugateRightMatrix R 0 0*x (.inr (.inr (.inl q)))+
      conjugateRightMatrix R 0 1*x (.inr (.inr (.inr (.inl q))))
  | .inr (.inr (.inr (.inl q))) =>
      conjugateRightMatrix R 1 0*x (.inr (.inr (.inl q)))+
      conjugateRightMatrix R 1 1*x (.inr (.inr (.inr (.inl q))))
  | .inr (.inr (.inr (.inr e))) => x (.inr (.inr (.inr (.inr e))))

def internalRightLinear (I : Type u) (R : SU2) :
    (FermionInternalIndex I → ℂ) →ₗ[ℂ] (FermionInternalIndex I → ℂ) where
  toFun := internalRight I R
  map_add' x y := by
    funext k
    rcases k with q | (l | (q | (q | e)))
    · rfl
    · rfl
    · simp only [internalRight,Pi.add_apply];ring
    · simp only [internalRight,Pi.add_apply];ring
    · rfl
  map_smul' c x := by
    funext k
    rcases k with q | (l | (q | (q | e)))
    · rfl
    · rfl
    · simp only [internalRight,Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring
    · simp only [internalRight,Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring
    · rfl

theorem actual_internal_right_false_square (I : Type u) (R : SU2)
    (x : OddIndex I → ℂ) (k : FermionInternalIndex I) (s : Fin 2) :
    oddRight I R x (fermionFieldIndex I (k,s))=
      internalRight I R (fun j => x (fermionFieldIndex I (j,s))) k := by
  rcases k with ⟨i,c,a⟩ | (⟨i,a⟩ | (⟨i,c⟩ | (⟨i,c⟩ | i))) <;> rfl

variable (I : Type u) [Fintype I]

theorem actual_internal_hermitian_pair (R : SU2)
    (x y : FermionInternalIndex I → ℂ) :
    star (internalRight I R x) ⬝ᵥ internalRight I R y=star x ⬝ᵥ y := by
  have hp (q : I × Fin 3) :
      star (internalRight I R x (.inr (.inr (.inl q))))*
          internalRight I R y (.inr (.inr (.inl q)))+
        star (internalRight I R x (.inr (.inr (.inr (.inl q)))))*
          internalRight I R y (.inr (.inr (.inr (.inl q))))=
      star (x (.inr (.inr (.inl q))))*y (.inr (.inr (.inl q)))+
        star (x (.inr (.inr (.inr (.inl q)))))*y (.inr (.inr (.inr (.inl q)))) := by
    have h := actual_right_pair_hermitian R
      ![x (.inr (.inr (.inl q))),x (.inr (.inr (.inr (.inl q))))]
      ![y (.inr (.inr (.inl q))),y (.inr (.inr (.inr (.inl q))))]
    simpa [internalRight,rightPairEquiv,rightPairLinear,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two] using h
  have hsum := congrArg (fun f : (I × Fin 3) → ℂ => ∑ q, f q) (funext hp)
  dsimp only at hsum
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
  simp only [dotProduct,Fintype.sum_sum_type,Pi.star_apply,internalRight]
  simp only [internalRight] at hsum
  linear_combination hsum

local instance : DecidableEq I := Classical.decEq _

def internalRightMatrix (R : SU2) :
    Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ := by
  classical
  exact fun i j => internalRight I R (Pi.single j 1) i

theorem actual_internal_matrix_action (R : SU2) (x : FermionInternalIndex I → ℂ) :
    (internalRightMatrix I R).mulVec x=internalRight I R x := by
  classical
  have hx : x=∑ j : FermionInternalIndex I,x j • (Pi.single j (1 : ℂ) : FermionInternalIndex I → ℂ) := by
    ext k
    simp [Pi.single_apply]
  have h := congrArg (internalRightLinear I R) hx
  simp only [map_sum,map_smul] at h
  ext k
  have hk := congrFun h k
  simpa [internalRightMatrix,Matrix.mulVec,dotProduct,Finset.sum_apply,
    smul_eq_mul,mul_comm] using hk.symm

theorem actual_internal_matrix_unitary (R : SU2) :
    internalRightMatrix I R∈Matrix.unitaryGroup (FermionInternalIndex I) ℂ := by
  classical
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  have h := actual_internal_hermitian_pair I R (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    internalRightMatrix,dotProduct,Pi.single_apply,Matrix.one_apply,eq_comm] using h

end AASCKleinGordon.StructuralSM.CustodialMatter
