import SSMCustodialMatterAlignedScalar
import SSMCustodialReflectionAlgebra

/-! Concrete coefficient-reader obstructions on the SAME minimal fields.
The missing neutrino slot is never manufactured. This file classifies the
actual scalar trilinear reader; whole polynomial reflection is separate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open Matrix CustodialScalar GradedGauge
universe u

def swapRight : SU2 := unitBidoublet (1,0) (by simp [LocalLaw.Higgs.normSquared])

variable (I : Type u) [Fintype I]
local instance : DecidableEq I := Classical.decEq _

def upLeftTest (i : I) : OddIndex I → ℂ := Pi.single (.inl (.inl (i,0,0,0),false)) 1

def upRightTest (j : I) : OddIndex I → ℂ := Pi.single (.inr (.inl (j,0,1),false)) 1

def leptonLeftTest (i : I) : OddIndex I → ℂ := Pi.single (.inl (.inr (i,0,0),false)) 1

def leptonRightTest (j : I) : OddIndex I → ℂ := Pi.single (.inr (.inr (.inr (j,1)),false)) 1

theorem actual_up_scalar_reader (Y : ChargedSM.YukawaParameters I) (i j : I) :
    chargedComponentFormula I Y (realProfile (0,1)) (upLeftTest I i) (upRightTest I j)=Y.up i j := by
  classical
  simp [realProfile,chargedComponentFormula,upLeftTest,upRightTest,Pi.single_apply,
    ChargedSM.epsilon,Fin.sum_univ_succ]

theorem actual_swapped_up_scalar_reader (Y : ChargedSM.YukawaParameters I) (i j : I) :
    chargedComponentFormula I Y (profileRight swapRight (realProfile (0,1)))
      (oddRight I swapRight (upLeftTest I i)) (oddRight I swapRight (upRightTest I j))=Y.down i j := by
  classical
  simp [realProfile,chargedComponentFormula,upLeftTest,upRightTest,Pi.single_apply,
    profileRight,formalUnphi,formalPhi,swapRight,unitBidoublet,phi,oddRight,
    oddPairMatrix,conjugateRightMatrix,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,ChargedSM.epsilon,Fin.sum_univ_succ]

theorem actual_lepton_scalar_reader (Y : ChargedSM.YukawaParameters I) (i j : I) :
    chargedComponentFormula I Y (realProfile (1,0)) (leptonLeftTest I i) (leptonRightTest I j)=
      Y.chargedLepton i j := by
  classical
  simp [realProfile,chargedComponentFormula,leptonLeftTest,leptonRightTest,Pi.single_apply,
    ChargedSM.epsilon,Fin.sum_univ_succ]

theorem actual_swapped_lepton_scalar_reader (Y : ChargedSM.YukawaParameters I) (i j : I) :
    chargedComponentFormula I Y (profileRight swapRight (realProfile (1,0)))
      (oddRight I swapRight (leptonLeftTest I i)) (oddRight I swapRight (leptonRightTest I j))=0 := by
  classical
  simp [realProfile,chargedComponentFormula,leptonLeftTest,leptonRightTest,Pi.single_apply,
    profileRight,formalUnphi,formalPhi,swapRight,unitBidoublet,phi,oddRight,
    oddPairMatrix,conjugateRightMatrix,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,ChargedSM.epsilon,Fin.sum_univ_succ]

theorem actual_MIN_scalar_reader_invariance_iff (Y : ChargedSM.YukawaParameters I) :
    (∀ R : SU2,∀ H : HiggsProfile,∀ x y : OddIndex I → ℂ,
      chargedComponentFormula I Y (profileRight R H) (oddRight I R x) (oddRight I R y)=
        chargedComponentFormula I Y H x y) ↔ Y.up=Y.down ∧ Y.chargedLepton=0 := by
  constructor
  · intro h
    constructor
    · funext i j
      have e := h swapRight (realProfile (0,1)) (upLeftTest I i) (upRightTest I j)
      rw [actual_swapped_up_scalar_reader,actual_up_scalar_reader] at e
      exact e.symm
    · funext i j
      have e := h swapRight (realProfile (1,0)) (leptonLeftTest I i) (leptonRightTest I j)
      rw [actual_swapped_lepton_scalar_reader,actual_lepton_scalar_reader] at e
      exact e.symm
  · rintro ⟨ha,he⟩ R H x y
    have hY : Y=alignedMinimalYukawa I Y.up := by
      cases Y
      cases ha
      cases he
      rfl
    rw [hY]
    exact actual_original_aligned_scalar_invariant I _ R H x y

end AASCKleinGordon.StructuralSM.CustodialMatter
