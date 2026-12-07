import SSMGradedGaugeFamilyBilinear
import SSMGradedGaugeProgramLaw

/-! Finite family bilinear programs in the actual exterior algebra. Internal
gauge and spin coordinates are retained as finite spectator indices. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u v
variable (I : Type u) [Fintype I]

def familyBilinearProgram {K A : Type*} [Fintype K] [Ring A] [Algebra ℂ A]
    (Y : Matrix I I ℂ) (c : K → A) (x y : I → K → A) : A :=
  ∑ i : I,∑ j : I,Y i j • ∑ k : K,c k*x i k*y j k

theorem family_program_reorder {K A : Type*} [Fintype K] [Ring A] [Algebra ℂ A]
    (Y : Matrix I I ℂ) (c : K → A) (x y : I → K → A) :
    familyBilinearProgram I Y c x y=
      ∑ k : K,c k*(∑ i : I,∑ j : I,Y i j • (x i k*y j k)) := by
  unfold familyBilinearProgram
  simp only [Finset.smul_sum]
  calc
    _=∑ i : I,∑ k : K,∑ j : I,Y i j • (c k*x i k*y j k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _=∑ k : K,∑ i : I,∑ j : I,Y i j • (c k*x i k*y j k) := Finset.sum_comm
    _=_ := by simp only [Finset.mul_sum,mul_smul_comm,mul_assoc]

theorem family_program_row_substitution {K A : Type*} [Fintype K] [Ring A] [Algebra ℂ A]
    (U Y V : Matrix I I ℂ) (c : K → A) (x y : I → K → A) :
    familyBilinearProgram I Y c
      (fun i k => ∑ p : I,U i p • x p k)
      (fun j k => ∑ q : I,V j q • y q k)=
      familyBilinearProgram I (U.transpose*Y*V) c x y := by
  rw [family_program_reorder,family_program_reorder]
  apply Finset.sum_congr rfl
  intro k _
  rw [family_bilinear_row_substitution]

theorem family_program_map {K A : Type*} [Fintype K] [CommRing A]
    [Algebra ℂ A] {B : Type*} [Ring B] [Algebra A B]
    [Algebra ℂ B] [IsScalarTower ℂ A B]
    (f : B →ₐ[A] B) (U Y V : Matrix I I ℂ) (c : K → B) (x y : I → K → B)
    (hc : ∀ k,f (c k)=c k)
    (hx : ∀ i k,f (x i k)=∑ p : I,U i p • x p k)
    (hy : ∀ j k,f (y j k)=∑ q : I,V j q • y q k) :
    f (familyBilinearProgram I Y c x y)=
      familyBilinearProgram I (U.transpose*Y*V) c x y := by
  have hs (a : ℂ) (b : B) : f (a • b)=a • f b :=
    map_smul (f.restrictScalars ℂ) a b
  simp only [familyBilinearProgram,map_sum,hs,map_mul,hc,hx,hy]
  exact family_program_row_substitution I U Y V c x y

abbrev UpProgramIndex := Fin 2 × Fin 2 × Fin 3 × Fin 2 × Fin 2
abbrev DownProgramIndex := Fin 2 × Fin 2 × Fin 3 × Fin 2
abbrev LeptonProgramIndex := Fin 2 × Fin 2 × Fin 2

def upProgramCoefficient (k : UpProgramIndex) : ChargedSM.LawAlgebra I :=
  (ChargedSM.epsilon k.1 k.2.1*ChargedSM.epsilon k.2.2.2.1 k.2.2.2.2) •
    algebraMap ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra I) (ChargedSM.higgs k.2.2.2.2)
def upProgramLeft (i : I) (k : UpProgramIndex) : ChargedSM.LawAlgebra I :=
  ChargedPolynomial.odd ChargedSM.EvenPolynomial (.inl (.inl (i,k.2.2.1,k.2.2.2.1,k.1),false))
def upProgramRight (j : I) (k : UpProgramIndex) : ChargedSM.LawAlgebra I :=
  ChargedPolynomial.odd ChargedSM.EvenPolynomial (.inr (.inl (j,k.2.2.1,k.2.1),false))
def downProgramCoefficient (k : DownProgramIndex) : ChargedSM.LawAlgebra I :=
  ChargedSM.epsilon k.1 k.2.1 •
    algebraMap ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra I) (ChargedSM.conjugateHiggs k.2.2.2)
def downProgramLeft (i : I) (k : DownProgramIndex) : ChargedSM.LawAlgebra I :=
  ChargedPolynomial.odd ChargedSM.EvenPolynomial (.inl (.inl (i,k.2.2.1,k.2.2.2,k.1),false))
def downProgramRight (j : I) (k : DownProgramIndex) : ChargedSM.LawAlgebra I :=
  ChargedPolynomial.odd ChargedSM.EvenPolynomial (.inr (.inr (.inl (j,k.2.2.1,k.2.1)),false))
def leptonProgramCoefficient (k : LeptonProgramIndex) : ChargedSM.LawAlgebra I :=
  ChargedSM.epsilon k.1 k.2.1 •
    algebraMap ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra I) (ChargedSM.conjugateHiggs k.2.2)
def leptonProgramLeft (i : I) (k : LeptonProgramIndex) : ChargedSM.LawAlgebra I :=
  ChargedPolynomial.odd ChargedSM.EvenPolynomial (.inl (.inr (i,k.2.2,k.1),false))
def leptonProgramRight (j : I) (k : LeptonProgramIndex) : ChargedSM.LawAlgebra I :=
  ChargedPolynomial.odd ChargedSM.EvenPolynomial (.inr (.inr (.inr (j,k.2.1)),false))

def chargedFamilyProgram (Y : ChargedSM.YukawaParameters I) : ChargedSM.LawAlgebra I :=
  familyBilinearProgram I Y.up (upProgramCoefficient I) (upProgramLeft I) (upProgramRight I)+
  familyBilinearProgram I Y.down (downProgramCoefficient I) (downProgramLeft I) (downProgramRight I)+
  familyBilinearProgram I Y.chargedLepton (leptonProgramCoefficient I) (leptonProgramLeft I)
    (leptonProgramRight I)

set_option maxHeartbeats 800000 in
theorem charged_family_program_square (Y : ChargedSM.YukawaParameters I) :
    chargedFamilyProgram I Y=ChargedSM.chargedOperation I Y := by
  rw [← charged_component_program_square]
  simp only [chargedFamilyProgram,familyBilinearProgram,chargedComponentProgram,
    Fintype.sum_prod_type,retained_monomial_basis,upProgramCoefficient,upProgramLeft,
    upProgramRight,downProgramCoefficient,downProgramLeft,downProgramRight,
    leptonProgramCoefficient,leptonProgramLeft,leptonProgramRight,
    smul_add,Finset.sum_add_distrib,Finset.smul_sum,smul_smul,smul_mul_assoc]
  refine congrArg₂ (fun x y : ChargedSM.LawAlgebra I => x+y)
    (congrArg₂ (fun x y : ChargedSM.LawAlgebra I => x+y) ?_ ?_) ?_
  all_goals apply Finset.sum_congr rfl;intro i _
  all_goals apply Finset.sum_congr rfl;intro j _
  all_goals apply Finset.sum_congr rfl;intro s _
  all_goals apply Finset.sum_congr rfl;intro t _
  all_goals repeat' first
    | (apply Finset.sum_congr rfl;intro k _)
    | (congr 1;ring)

end AASCKleinGordon.StructuralSM.GradedGauge
