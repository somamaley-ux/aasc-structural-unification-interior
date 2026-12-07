import SSMCustodialScalarInvariants

/-! Constructive reflection algebra, preparatory to the SO(4) image proof.
The unit-sphere matrix is derived from the actual old scalar norm. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialScalar
open Matrix

def unitBidoublet (H : Higgs) (hH : LocalLaw.Higgs.normSquared H=1) : SU2 := by
  refine ⟨phi H, ?_, ?_⟩
  · exact Matrix.mem_unitaryGroup_iff'.mpr (by rw [phi_gram,hH]; simp)
  · change (phi H).det=1
    rw [phi_det,hH]
    rfl

theorem phi_polarization (H K : Higgs) :
    phi H*star (phi K)+phi K*star (phi H) =
      ((2*scalarPair H K : ℝ) : ℂ) • (1 : TwoMatrix) := by
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [phi,scalarPair,smul_eq_mul]
  all_goals apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

def unitReflection (V H : Higgs) : Higgs := H-(2*scalarPair V H) • V

theorem phi_unitReflection (V H : Higgs) (hV : LocalLaw.Higgs.normSquared V=1) :
    phi (unitReflection V H) = -(phi V*star (phi H)*phi V) := by
  have hu : star (phi V)*phi V=1 := by rw [phi_gram,hV]; simp
  have hp := congrArg (fun M : TwoMatrix => M*phi V) (phi_polarization V H)
  simp only [Matrix.add_mul,Matrix.mul_assoc,hu,Matrix.mul_one,
    Matrix.smul_mul,Matrix.one_mul] at hp
  have hsub : phi (unitReflection V H) = phi H-(2*scalarPair V H) • phi V :=
    (phiRealLinear.map_sub H ((2*scalarPair V H) • V)).trans
      (congrArg (fun M : TwoMatrix => phi H-M) (phi_real_smul _ V))
  rw [hsub]
  have hp' : phi V*star (phi H)*phi V+phi H=(2*scalarPair V H) • phi V := by
    simpa only [Matrix.mul_assoc, Complex.real_smul] using hp
  rw [← hp']
  abel

theorem two_unit_reflections_are_actual_action (V W H : Higgs)
    (hV : LocalLaw.Higgs.normSquared V=1) (hW : LocalLaw.Higgs.normSquared W=1) :
    unitReflection V (unitReflection W H) =
      action (unitBidoublet V hV*(unitBidoublet W hW)⁻¹)
        ((unitBidoublet V hV)⁻¹*unitBidoublet W hW) H := by
  apply phi_injective
  rw [phi_unitReflection V _ hV,phi_unitReflection W H hW,action_matrix]
  change -(phi V*star (-(phi W*star (phi H)*phi W))*phi V) =
    (phi V*star (phi W))*phi H*star (star (phi V)*phi W)
  simp only [star_neg,Matrix.star_mul,star_star,Matrix.neg_mul,Matrix.mul_neg,neg_neg,
    Matrix.mul_assoc]

end AASCKleinGordon.StructuralSM.CustodialScalar
