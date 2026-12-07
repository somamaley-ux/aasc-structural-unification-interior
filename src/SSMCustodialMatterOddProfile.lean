import SSMCustodialMatterRightPair
import SSMSourceQualifiedPhysicalConjugateProfiles

/-! Right mixing on the ACTUAL existing up/down odd slots, retaining every
other slot. Independent conjugate copies use the conjugate matrix. No nuR
slot or extra carrier is added; the family may be empty. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open Matrix CustodialScalar GradedGauge
universe u

def oddPairMatrix (R : SU2) (b : Bool) : TwoMatrix :=
  if b then R.val else conjugateRightMatrix R

theorem oddPairMatrix_one (b : Bool) : oddPairMatrix 1 b=1 := by
  cases b <;> simp [oddPairMatrix,conjugateRightMatrix_one]

theorem oddPairMatrix_mul (R S : SU2) (b : Bool) :
    oddPairMatrix (R*S) b=oddPairMatrix R b*oddPairMatrix S b := by
  cases b <;> simp [oddPairMatrix,conjugateRightMatrix_mul]

def oddRight (I : Type u) (R : SU2) (x : OddIndex I → ℂ) : OddIndex I → ℂ
  | .inl l => x (.inl l)
  | .inr (.inl q,b) =>
      oddPairMatrix R b 0 0*x (.inr (.inl q,b))+
      oddPairMatrix R b 0 1*x (.inr (.inr (.inl q),b))
  | .inr (.inr (.inl q),b) =>
      oddPairMatrix R b 1 0*x (.inr (.inl q,b))+
      oddPairMatrix R b 1 1*x (.inr (.inr (.inl q),b))
  | .inr (.inr (.inr e),b) => x (.inr (.inr (.inr e),b))

theorem oddRight_one (I : Type u) (x : OddIndex I → ℂ) : oddRight I 1 x=x := by
  funext k
  rcases k with l | ⟨q,b⟩
  · rfl
  · rcases q with q | q
    · simp [oddRight,oddPairMatrix_one]
    · rcases q with q | e
      · simp [oddRight,oddPairMatrix_one]
      · rfl

theorem oddRight_comp (I : Type u) (R S : SU2) (x : OddIndex I → ℂ) :
    oddRight I R (oddRight I S x)=oddRight I (R*S) x := by
  funext k
  rcases k with l | ⟨q,b⟩
  · rfl
  · rcases q with q | q
    · simp only [oddRight,oddPairMatrix_mul,Matrix.mul_apply,Fin.sum_univ_two]
      ring
    · rcases q with q | e
      · simp only [oddRight,oddPairMatrix_mul,Matrix.mul_apply,Fin.sum_univ_two]
        ring
      · rfl

def oddRightLinear (I : Type u) (R : SU2) :
    (OddIndex I → ℂ) →ₗ[ℂ] (OddIndex I → ℂ) where
  toFun := oddRight I R
  map_add' x y := by
    funext k
    rcases k with l | ⟨q,b⟩
    · rfl
    · rcases q with q | q
      · simp only [oddRight,Pi.add_apply]
        ring
      · rcases q with q | e
        · simp only [oddRight,Pi.add_apply]
          ring
        · rfl
  map_smul' c x := by
    funext k
    rcases k with l | ⟨q,b⟩
    · rfl
    · rcases q with q | q
      · simp only [oddRight,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
        ring
      · rcases q with q | e
        · simp only [oddRight,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
          ring
        · rfl

def oddRightEquiv (I : Type u) (R : SU2) :
    (OddIndex I → ℂ) ≃ₗ[ℂ] (OddIndex I → ℂ) where
  toLinearMap := oddRightLinear I R
  invFun := oddRight I R⁻¹
  left_inv x := by
    change oddRight I R⁻¹ (oddRight I R x)=x
    rw [oddRight_comp]
    simpa using oddRight_one I x
  right_inv x := by
    change oddRight I R (oddRight I R⁻¹ x)=x
    rw [oddRight_comp]
    simpa using oddRight_one I x

def oddRightHom (I : Type u) :
    SU2 →* ((OddIndex I → ℂ) ≃ₗ[ℂ] (OddIndex I → ℂ)) where
  toFun := oddRightEquiv I
  map_one' := by
    apply LinearEquiv.ext
    intro x
    exact oddRight_one I x
  map_mul' R S := by
    apply LinearEquiv.ext
    intro x
    exact (oddRight_comp I R S x).symm

theorem actual_odd_profile_hc_square (I : Type u) (R : SU2) (x : OddIndex I → ℂ) :
    oddRight I R (fun k => star (x (oddConjugateIndex I k)))=
      fun k => star (oddRight I R x (oddConjugateIndex I k)) := by
  funext k
  rcases k with ⟨l,b⟩ | ⟨q,b⟩
  · rfl
  · rcases q with q | q
    · cases b <;>
        simp [oddRight,oddConjugateIndex,oddPairMatrix,conjugateRightMatrix]
    · rcases q with q | e
      · cases b <;>
          simp [oddRight,oddConjugateIndex,oddPairMatrix,conjugateRightMatrix]
      · rfl

end AASCKleinGordon.StructuralSM.CustodialMatter
