import SSMGradedGaugeFamilyWholeLaw
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Conservative first-jet extension of the SAME received graded law.
The value and four derivative slots are independent free odd generators.
The old law embeds by the value slot and retracts by killing all derivatives.
No spacetime realization or source admission is asserted. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u v

abbrev FermionJetSlot := Option (Fin 4)
abbrev FermionJetIndex (K : Type u) := K × FermionJetSlot

variable (R : Type v) [CommRing R] (K : Type u)

def fermionJetInsert (j : FermionJetSlot) :
    (K →₀ R) →ₗ[R] (FermionJetIndex K →₀ R) :=
  Finsupp.lmapDomain R R (fun k => (k,j))

def fermionJetProject (j : FermionJetSlot) :
    (FermionJetIndex K →₀ R) →ₗ[R] (K →₀ R) := by
  classical
  exact Finsupp.lsum R (fun k => if k.2=j then Finsupp.lsingle k.1 else 0)

@[simp] theorem fermion_jet_insert_single (j : FermionJetSlot) (k : K) (r : R) :
    fermionJetInsert R K j (Finsupp.single k r)=Finsupp.single (k,j) r := by
  simp [fermionJetInsert]

@[simp] theorem fermion_jet_project_single (j l : FermionJetSlot) (k : K) (r : R) :
    fermionJetProject R K j (Finsupp.single (k,l) r)=
      if l=j then Finsupp.single k r else 0 := by
  classical
  by_cases h : l=j <;> simp [fermionJetProject,h]

theorem fermion_jet_project_insert (j : FermionJetSlot) (x : K →₀ R) :
    fermionJetProject R K j (fermionJetInsert R K j x)=x := by
  have h : (fermionJetProject R K j).comp (fermionJetInsert R K j)=LinearMap.id := by
    apply Finsupp.lhom_ext
    intro k r
    simp
  exact DFunLike.congr_fun h x

abbrev FermionJetExterior := ExteriorAlgebra R (FermionJetIndex K →₀ R)

def fermionJetExteriorInclude :
    ExteriorAlgebra R (K →₀ R) →ₐ[R] FermionJetExterior R K :=
  ExteriorAlgebra.map (fermionJetInsert R K none)

def fermionJetExteriorRetract :
    FermionJetExterior R K →ₐ[R] ExteriorAlgebra R (K →₀ R) :=
  ExteriorAlgebra.map (fermionJetProject R K none)

@[simp] theorem fermion_jet_include_generator (k : K) :
    fermionJetExteriorInclude R K (ChargedPolynomial.odd R k)=
      ChargedPolynomial.odd R (k,none) := by
  simp [fermionJetExteriorInclude,ChargedPolynomial.odd]

@[simp] theorem fermion_jet_retract_value (k : K) :
    fermionJetExteriorRetract R K (ChargedPolynomial.odd R (k,none))=
      ChargedPolynomial.odd R k := by
  simp [fermionJetExteriorRetract,ChargedPolynomial.odd]

@[simp] theorem fermion_jet_retract_derivative (k : K) (mu : Fin 4) :
    fermionJetExteriorRetract R K (ChargedPolynomial.odd R (k,some mu))=0 := by
  simp [fermionJetExteriorRetract,ChargedPolynomial.odd]

theorem fermion_jet_exterior_retraction (x : ExteriorAlgebra R (K →₀ R)) :
    fermionJetExteriorRetract R K (fermionJetExteriorInclude R K x)=x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp only [AlgHom.commutes]
  | ι x =>
    simp only [fermionJetExteriorInclude,fermionJetExteriorRetract,ExteriorAlgebra.map_apply_ι]
    rw [fermion_jet_project_insert]
  | mul x y hx hy => simp only [map_mul,hx,hy]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem fermion_jet_exterior_injective : Function.Injective (fermionJetExteriorInclude R K) :=
  Function.LeftInverse.injective (fermion_jet_exterior_retraction R K)

variable (I : Type u)

abbrev FermionJetLaw := FermionJetExterior ChargedSM.EvenPolynomial (OddIndex I)

def fermionJetLawInclude : ChargedSM.LawAlgebra I →ₐ[ChargedSM.EvenPolynomial] FermionJetLaw I :=
  fermionJetExteriorInclude ChargedSM.EvenPolynomial (OddIndex I)

def fermionJetLawRetract : FermionJetLaw I →ₐ[ChargedSM.EvenPolynomial] ChargedSM.LawAlgebra I :=
  fermionJetExteriorRetract ChargedSM.EvenPolynomial (OddIndex I)

theorem fermion_jet_law_retraction (x : ChargedSM.LawAlgebra I) :
    fermionJetLawRetract I (fermionJetLawInclude I x)=x :=
  fermion_jet_exterior_retraction _ _ x

theorem fermion_jet_law_injective : Function.Injective (fermionJetLawInclude I) :=
  Function.LeftInverse.injective (fermion_jet_law_retraction I)

theorem fermion_jet_same_even_coefficient (p : ChargedSM.EvenPolynomial) :
    fermionJetLawInclude I (algebraMap ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra I) p)=
      algebraMap ChargedSM.EvenPolynomial (FermionJetLaw I) p :=
  (fermionJetLawInclude I).commutes p

end AASCKleinGordon.StructuralSM.GradedGauge
