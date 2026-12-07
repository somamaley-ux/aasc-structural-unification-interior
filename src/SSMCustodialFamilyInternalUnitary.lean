import SSMCustodialFamilyFreeCoordinates
import SSMCustodialMatterInternalAction

/-! The five actual family unitaries on the SAME finite internal coordinates.
The Hermitian form and full matrix unitarity are calculated; no kinetic-law
preservation, block classification, or source-admission certificate is input. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialFamilyReception
open GradedGauge Matrix
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

theorem actual_family_row_hermitian (U : unitary (Matrix I I ℂ)) (x y : I → ℂ) :
    star ((U : Matrix I I ℂ).mulVec x) ⬝ᵥ (U : Matrix I I ℂ).mulVec y=star x ⬝ᵥ y := by
  have hs : star ((U : Matrix I I ℂ).mulVec x)=
      Matrix.vecMul (star x) (U : Matrix I I ℂ).conjTranspose := by
    funext i
    simp [Matrix.mulVec,Matrix.vecMul,dotProduct,star_sum,StarMul.star_mul,mul_comm]
  rw [hs,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]
  have hu := Unitary.coe_star_mul_self U
  rw [Matrix.star_eq_conjTranspose] at hu
  rw [hu,Matrix.vecMul_one]

theorem actual_family_fiber_hermitian {K : Type*} [Fintype K]
    (U : unitary (Matrix I I ℂ)) (x y : I → K → ℂ) :
    (∑ i : I,∑ k : K,star (∑ j : I,(U : Matrix I I ℂ) i j*x j k)*
      (∑ j : I,(U : Matrix I I ℂ) i j*y j k))=
      ∑ i : I,∑ k : K,star (x i k)*y i k := by
  rw [Finset.sum_comm]
  calc
    _=∑ k : K,∑ i : I,star (x i k)*y i k := by
      apply Finset.sum_congr rfl
      intro k _
      exact actual_family_row_hermitian I U (fun i => x i k) (fun i => y i k)
    _=_ := Finset.sum_comm

def internalFamily (F : GenerationPacket.OriginalFamilyBasis I)
    (x : FermionInternalIndex I → ℂ) : FermionInternalIndex I → ℂ
  | .inl (i,c,a) => ∑ j : I,(F.quarkLeft : Matrix I I ℂ) i j*x (.inl (j,c,a))
  | .inr (.inl (i,a)) => ∑ j : I,(F.leptonLeft : Matrix I I ℂ) i j*x (.inr (.inl (j,a)))
  | .inr (.inr (.inl (i,c))) =>
      ∑ j : I,(GenerationPacket.dualBasisUnitary F.upRight : Matrix I I ℂ) i j*
        x (.inr (.inr (.inl (j,c))))
  | .inr (.inr (.inr (.inl (i,c)))) =>
      ∑ j : I,(GenerationPacket.dualBasisUnitary F.downRight : Matrix I I ℂ) i j*
        x (.inr (.inr (.inr (.inl (j,c)))))
  | .inr (.inr (.inr (.inr i))) =>
      ∑ j : I,(GenerationPacket.dualBasisUnitary F.chargedRight : Matrix I I ℂ) i j*
        x (.inr (.inr (.inr (.inr j))))

def internalFamilyLinear (F : GenerationPacket.OriginalFamilyBasis I) :
    (FermionInternalIndex I → ℂ) →ₗ[ℂ] (FermionInternalIndex I → ℂ) where
  toFun := internalFamily I F
  map_add' x y := by
    funext k
    rcases k with ⟨i,c,a⟩ | (⟨i,a⟩ | (⟨i,c⟩ | (⟨i,c⟩ | i))) <;>
      simp [internalFamily,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext k
    rcases k with ⟨i,c,a⟩ | (⟨i,a⟩ | (⟨i,c⟩ | (⟨i,c⟩ | i))) <;>
      simp [internalFamily,Finset.mul_sum,mul_left_comm]

theorem actual_internal_family_hermitian (F : GenerationPacket.OriginalFamilyBasis I)
    (x y : FermionInternalIndex I → ℂ) :
    star (internalFamily I F x) ⬝ᵥ internalFamily I F y=star x ⬝ᵥ y := by
  have hq := actual_family_fiber_hermitian I F.quarkLeft
    (fun i (k : Fin 3 × Fin 2) => x (.inl (i,k.1,k.2)))
    (fun i (k : Fin 3 × Fin 2) => y (.inl (i,k.1,k.2)))
  have hl := actual_family_fiber_hermitian I F.leptonLeft
    (fun i (k : Fin 2) => x (.inr (.inl (i,k))))
    (fun i (k : Fin 2) => y (.inr (.inl (i,k))))
  have hu := actual_family_fiber_hermitian I (GenerationPacket.dualBasisUnitary F.upRight)
    (fun i (k : Fin 3) => x (.inr (.inr (.inl (i,k)))))
    (fun i (k : Fin 3) => y (.inr (.inr (.inl (i,k)))))
  have hd := actual_family_fiber_hermitian I (GenerationPacket.dualBasisUnitary F.downRight)
    (fun i (k : Fin 3) => x (.inr (.inr (.inr (.inl (i,k))))))
    (fun i (k : Fin 3) => y (.inr (.inr (.inr (.inl (i,k))))))
  have he := actual_family_row_hermitian I (GenerationPacket.dualBasisUnitary F.chargedRight)
    (fun i => x (.inr (.inr (.inr (.inr i)))))
    (fun i => y (.inr (.inr (.inr (.inr i)))))
  simp only [Fintype.sum_prod_type] at hq
  simp only [dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,Pi.star_apply,internalFamily]
  exact congrArg₂ (fun a b => a+b) hq
    (congrArg₂ (fun a b => a+b) hl (congrArg₂ (fun a b => a+b) hu
      (congrArg₂ (fun a b => a+b) hd he)))

def internalFamilyMatrix (F : GenerationPacket.OriginalFamilyBasis I) :
    Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ :=
  fun i j => internalFamily I F (Pi.single j 1) i

theorem actual_internal_family_matrix_action (F : GenerationPacket.OriginalFamilyBasis I)
    (x : FermionInternalIndex I → ℂ) :
    (internalFamilyMatrix I F).mulVec x=internalFamily I F x := by
  have hx : x=∑ j : FermionInternalIndex I,x j • (Pi.single j (1 : ℂ) : FermionInternalIndex I → ℂ) := by
    ext k
    simp [Pi.single_apply]
  have h := congrArg (internalFamilyLinear I F) hx
  simp only [map_sum,map_smul] at h
  ext k
  simpa [internalFamilyMatrix,Matrix.mulVec,dotProduct,Finset.sum_apply,
    smul_eq_mul,mul_comm] using (congrFun h k).symm

theorem actual_internal_family_matrix_unitary (F : GenerationPacket.OriginalFamilyBasis I) :
    internalFamilyMatrix I F∈Matrix.unitaryGroup (FermionInternalIndex I) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  have h := actual_internal_family_hermitian I F (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    internalFamilyMatrix,dotProduct,Pi.single_apply,Matrix.one_apply,eq_comm] using h

end AASCKleinGordon.StructuralSM.CustodialFamilyReception
