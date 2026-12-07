import SSMOperatorChargeRaw

/-! Conservative maps from the actual accepted SAME-H common first-jet
algebra into all ordered derivatives. Retractions recover ALL old elements,
not only a chosen kinetic/Yukawa term. Higher derivatives/curvatures are
killed by the retraction, not identified with old fields or evaluated as scalars. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorCharge
open GradedGauge CommonBosonicJet
open scoped TensorProduct
universe u

def slotWord : FermionJetSlot → DerivativeWord
  | none => []
  | some mu => [mu]

def firstEvenIndex (k : FermionJetIndex ChargedSM.EvenIndex) : EvenJet :=
  (.inl k.1, slotWord k.2)

def firstEvenIncludeFlat : FlatHiggsJetPolynomial →ₐ[ℂ] EvenJetPolynomial :=
  MvPolynomial.rename firstEvenIndex

def firstEvenRetractFlat : EvenJetPolynomial →ₐ[ℂ] FlatHiggsJetPolynomial :=
  MvPolynomial.aeval fun k => match k with
    | (.inl h, []) => MvPolynomial.X (h, none)
    | (.inl h, [mu]) => MvPolynomial.X (h, some mu)
    | _ => 0

theorem first_even_retraction_flat (p : FlatHiggsJetPolynomial) :
    firstEvenRetractFlat (firstEvenIncludeFlat p) = p := by
  have h : firstEvenRetractFlat.comp firstEvenIncludeFlat = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨k, _ | mu⟩ <;>
      simp [firstEvenRetractFlat, firstEvenIncludeFlat, firstEvenIndex, slotWord]
  exact AlgHom.congr_fun h p

def commonEvenInclude : BosonicJet.HiggsJetPolynomial →ₐ[ℂ] EvenJetPolynomial :=
  firstEvenIncludeFlat.comp flatToSameHiggsJet.symm.toAlgHom

def commonEvenRetract : EvenJetPolynomial →ₐ[ℂ] BosonicJet.HiggsJetPolynomial :=
  flatToSameHiggsJet.toAlgHom.comp firstEvenRetractFlat

theorem common_even_retraction (p : BosonicJet.HiggsJetPolynomial) :
    commonEvenRetract (commonEvenInclude p) = p := by
  simp only [commonEvenRetract, commonEvenInclude, AlgHom.comp_apply,
    first_even_retraction_flat]
  exact flatToSameHiggsJet.apply_symm_apply p

theorem common_even_value_generator (k : ChargedSM.EvenIndex) :
    commonEvenInclude (BosonicJet.oldEvenInclude (MvPolynomial.X k)) =
      MvPolynomial.X (.inl k, []) := by
  rw [← actual_same_value_generator]
  simp [commonEvenInclude, firstEvenIncludeFlat, firstEvenIndex, slotWord]

theorem common_even_derivative_generator (k : ChargedSM.EvenIndex) (mu : Fin 4) :
    commonEvenInclude (MvPolynomial.X (mu, k)) = MvPolynomial.X (.inl k, [mu]) := by
  rw [← actual_same_derivative_generator]
  simp [commonEvenInclude, firstEvenIncludeFlat, firstEvenIndex, slotWord]

def firstOddInsert (I : Type u) :
    (FermionJetIndex (OddIndex I) →₀ ℂ) →ₗ[ℂ] (OddJet I →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (fun k => (k.1, slotWord k.2))

def firstOddRetract (I : Type u) :
    (OddJet I →₀ ℂ) →ₗ[ℂ] (FermionJetIndex (OddIndex I) →₀ ℂ) :=
  Finsupp.lsum ℂ (fun k => match k.2 with
    | [] => Finsupp.lsingle (k.1, none)
    | [mu] => Finsupp.lsingle (k.1, some mu)
    | _ => 0)

theorem first_odd_insert_single (I : Type u)
    (k : FermionJetIndex (OddIndex I)) (c : ℂ) :
    firstOddInsert I (Finsupp.single k c) = Finsupp.single (k.1, slotWord k.2) c := by
  simp [firstOddInsert]

theorem first_odd_retraction (I : Type u)
    (x : FermionJetIndex (OddIndex I) →₀ ℂ) :
    firstOddRetract I (firstOddInsert I x) = x := by
  have h : (firstOddRetract I).comp (firstOddInsert I) = LinearMap.id := by
    apply Finsupp.lhom_ext
    rintro ⟨k, _ | mu⟩ c <;>
      simp [first_odd_insert_single, firstOddRetract, slotWord]
  exact LinearMap.congr_fun h x

def firstOddExteriorInclude (I : Type u) := ExteriorAlgebra.map (firstOddInsert I)
def firstOddExteriorRetract (I : Type u) := ExteriorAlgebra.map (firstOddRetract I)

theorem first_odd_exterior_retraction (I : Type u)
    (x : ExteriorAlgebra ℂ (FermionJetIndex (OddIndex I) →₀ ℂ)) :
    firstOddExteriorRetract I (firstOddExteriorInclude I x) = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap c => simp [firstOddExteriorInclude, firstOddExteriorRetract]
  | ι x =>
    simp only [firstOddExteriorInclude, firstOddExteriorRetract,
      ExteriorAlgebra.map_apply_ι, first_odd_retraction]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

def commonInclude (I : Type u) : CommonJetLaw I →ₐ[ℂ] LocalJetAlgebra I :=
  Algebra.TensorProduct.map commonEvenInclude (firstOddExteriorInclude I)

def commonRetract (I : Type u) : LocalJetAlgebra I →ₐ[ℂ] CommonJetLaw I :=
  Algebra.TensorProduct.map commonEvenRetract (firstOddExteriorRetract I)

theorem common_retraction (I : Type u) (x : CommonJetLaw I) :
    commonRetract I (commonInclude I x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p y =>
    simp [commonInclude, commonRetract, common_even_retraction,
      first_odd_exterior_retraction]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem common_include_injective (I : Type u) : Function.Injective (commonInclude I) :=
  Function.LeftInverse.injective (common_retraction I)

theorem common_same_even_and_odd_jet (I : Type u) (p : BosonicJet.HiggsJetPolynomial)
    (k : OddIndex I) (j : FermionJetSlot) :
    commonInclude I (p ⊗ₜ[ℂ] ExteriorAlgebra.ι ℂ (Finsupp.single (k,j) 1)) =
      commonEvenInclude p ⊗ₜ[ℂ]
        ExteriorAlgebra.ι ℂ (Finsupp.single (k, slotWord j) 1) := by
  simp [commonInclude, firstOddExteriorInclude, first_odd_insert_single]

end AASCKleinGordon.StructuralSM.OperatorCharge
