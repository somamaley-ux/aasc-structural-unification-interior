import SSMCustodialMatterWholeAction
import SSMChargedYukawaPolynomial

/-! An actual nilpotent matrix detector for arbitrary pairs of original odd
profiles. Its covariance will reflect polynomial equality into concrete
coefficient tests; no exterior basis or detector certificate is received. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open GradedGauge ChargedPolynomial
universe u
variable {K : Type u}

def weightedProfile (x : K → ℂ) : (K →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ x

def weightedCreation (x y : K → ℂ) : (K →₀ ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun a := creation ℂ (weightedProfile x a) (weightedProfile y a)
  map_add' a b := by
    ext i j
    simp [creation,map_add,add_smul]
    ring
  map_smul' c a := by
    ext i j
    simp [creation,map_smul]
    ring

def weightedDetector (x y : K → ℂ) :
    ExteriorAlgebra ℂ (K →₀ ℂ) →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  ExteriorAlgebra.lift ℂ ⟨weightedCreation x y,
    fun a => creation_square_zero ℂ (weightedProfile x a) (weightedProfile y a)⟩

theorem actual_weighted_generator (x y : K → ℂ) (k : K) :
    weightedDetector x y (odd ℂ k)=creation ℂ (x k) (y k) := by
  simp [weightedDetector,odd,weightedCreation,weightedProfile]

theorem actual_creation_pair_read (a b c d : ℂ) :
    (creation ℂ a b * creation ℂ c d) 3 0=a*d-b*c := by
  simp [creation,firstCreator,secondCreator,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

variable [Fintype K]

theorem actual_weighted_dual_pairing {G : Type*} [Group G]
    (rho : G →* ((K → ℂ) ≃ₗ[ℂ] (K → ℂ))) (g : G) (x : K → ℂ) (a : K →₀ ℂ) :
    weightedProfile x (freeCoordinateDualRepresentation K rho g a)=
      weightedProfile (rho g⁻¹ x) a := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single k r =>
    have hr : Finsupp.single k r=r • Finsupp.single k (1:ℂ) := by simp
    rw [hr,map_smul,map_smul,map_smul]
    apply congrArg (fun z : ℂ => r • z)
    have hx : x=∑ j : K,x j • (Pi.single j (1:ℂ) : K → ℂ) := by
      ext j
      simp [Pi.single_apply]
    have hp := congrFun (congrArg (rho g⁻¹) hx) k
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hp
    rw [linear_free_expansion (weightedProfile x)]
    simp only [coordinate_dual_basis,weightedProfile,Finsupp.linearCombination_single,
      smul_eq_mul]
    simpa only [mul_comm,mul_one,one_mul] using hp.symm

theorem actual_weighted_exterior_covariance {G : Type*} [Group G]
    (rho : G →* ((K → ℂ) ≃ₗ[ℂ] (K → ℂ))) (g : G) (x y : K → ℂ)
    (z : ExteriorAlgebra ℂ (K →₀ ℂ)) :
    weightedDetector x y (exteriorAut (freeCoordinateDualRepresentation K rho g) z)=
      weightedDetector (rho g⁻¹ x) (rho g⁻¹ y) z := by
  induction z using ExteriorAlgebra.induction with
  | algebraMap c => simp only [AlgEquiv.commutes,AlgHom.commutes]
  | ι a =>
    simp only [exterior_aut_generator,weightedDetector,ExteriorAlgebra.lift_ι_apply]
    change creation ℂ (weightedProfile x (freeCoordinateDualRepresentation K rho g a))
      (weightedProfile y (freeCoordinateDualRepresentation K rho g a)) =
        creation ℂ (weightedProfile (rho g⁻¹ x) a) (weightedProfile (rho g⁻¹ y) a)
    rw [actual_weighted_dual_pairing,actual_weighted_dual_pairing]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul a b ha hb => simp only [map_mul,ha,hb]

end AASCKleinGordon.StructuralSM.CustodialMatter
