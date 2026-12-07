import SSMChargedSMOperations

/-! Derivative coordinates over the SAME old even coefficient algebra.
The old Higgs and its independent conjugate are coefficients, not a second
copy. Evaluation below is only of this bosonic ring, never of odd fields. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.BosonicJet
open ChargedSM

abbrev HiggsDerivativeIndex := Fin 4 × EvenIndex
abbrev HiggsJetPolynomial := MvPolynomial HiggsDerivativeIndex EvenPolynomial

def oldEvenInclude : EvenPolynomial →+* HiggsJetPolynomial := MvPolynomial.C

def oldEvenRetract : HiggsJetPolynomial →+* EvenPolynomial :=
  MvPolynomial.eval₂Hom (RingHom.id _) (fun _ => 0)

@[simp] theorem old_even_retraction (p : EvenPolynomial) :
    oldEvenRetract (oldEvenInclude p) = p := by
  simp [oldEvenRetract, oldEvenInclude]

theorem old_even_inclusion_injective : Function.Injective oldEvenInclude :=
  Function.LeftInverse.injective old_even_retraction

def valueHiggs (i : Fin 2) : HiggsJetPolynomial := oldEvenInclude (higgs i)
def valueConjugateHiggs (i : Fin 2) : HiggsJetPolynomial := oldEvenInclude (conjugateHiggs i)
def derivativeHiggs (mu : Fin 4) (i : Fin 2) : HiggsJetPolynomial :=
  MvPolynomial.X (mu, .inl i)
def derivativeConjugateHiggs (mu : Fin 4) (i : Fin 2) : HiggsJetPolynomial :=
  MvPolynomial.X (mu, .inr i)

@[simp] theorem retract_same_higgs (i : Fin 2) : oldEvenRetract (valueHiggs i) = higgs i := by
  simp [valueHiggs]
@[simp] theorem retract_same_conjugate_higgs (i : Fin 2) :
    oldEvenRetract (valueConjugateHiggs i) = conjugateHiggs i := by
  simp [valueConjugateHiggs]
@[simp] theorem retract_higgs_derivative (mu : Fin 4) (i : Fin 2) :
    oldEvenRetract (derivativeHiggs mu i) = 0 := by
  simp [oldEvenRetract, derivativeHiggs]
@[simp] theorem retract_conjugate_higgs_derivative (mu : Fin 4) (i : Fin 2) :
    oldEvenRetract (derivativeConjugateHiggs mu i) = 0 := by
  simp [oldEvenRetract, derivativeConjugateHiggs]

def bosonicJetEvaluation (H Hbar : Fin 2 → ℂ)
    (dH dHbar : Fin 4 → Fin 2 → ℂ) : HiggsJetPolynomial →+* ℂ :=
  MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom (RingHom.id _) (Sum.elim H Hbar))
    (fun j => Sum.elim (dH j.1) (dHbar j.1) j.2)

@[simp] theorem bosonic_evaluation_same_higgs (H Hbar : Fin 2 → ℂ)
    (dH dHbar : Fin 4 → Fin 2 → ℂ) (i : Fin 2) :
    bosonicJetEvaluation H Hbar dH dHbar (valueHiggs i) = H i := by
  simp [bosonicJetEvaluation, valueHiggs, oldEvenInclude, higgs]

@[simp] theorem bosonic_evaluation_same_conjugate (H Hbar : Fin 2 → ℂ)
    (dH dHbar : Fin 4 → Fin 2 → ℂ) (i : Fin 2) :
    bosonicJetEvaluation H Hbar dH dHbar (valueConjugateHiggs i) = Hbar i := by
  simp [bosonicJetEvaluation, valueConjugateHiggs, oldEvenInclude, conjugateHiggs]

@[simp] theorem bosonic_evaluation_higgs_derivative (H Hbar : Fin 2 → ℂ)
    (dH dHbar : Fin 4 → Fin 2 → ℂ) (mu : Fin 4) (i : Fin 2) :
    bosonicJetEvaluation H Hbar dH dHbar (derivativeHiggs mu i) = dH mu i := by
  simp [bosonicJetEvaluation, derivativeHiggs]

@[simp] theorem bosonic_evaluation_conjugate_derivative (H Hbar : Fin 2 → ℂ)
    (dH dHbar : Fin 4 → Fin 2 → ℂ) (mu : Fin 4) (i : Fin 2) :
    bosonicJetEvaluation H Hbar dH dHbar (derivativeConjugateHiggs mu i) = dHbar mu i := by
  simp [bosonicJetEvaluation, derivativeConjugateHiggs]

end AASCKleinGordon.StructuralSM.BosonicJet
