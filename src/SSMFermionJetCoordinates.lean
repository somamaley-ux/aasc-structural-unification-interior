import SSMFermionJetConservative

/-! Exact internal/spin/conjugate coordinates of the SAME five received
fermion species. Independent original and conjugate slots are retained.
The current coefficient detector is an actual nilpotent matrix map. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u)

abbrev FermionInternalIndex := Sum (I × Fin 3 × Fin 2)
  (Sum (I × Fin 2) (Sum (I × Fin 3) (Sum (I × Fin 3) I)))
abbrev FermionSpinIndex := FermionInternalIndex I × Fin 2

def fermionCoordinateEquiv :
    (FermionInternalIndex I × Fin 2 × Bool) ≃ OddIndex I where
  toFun
    | (.inl (i,c,a),s,b) => .inl (.inl (i,c,a,s),b)
    | (.inr (.inl (i,a)),s,b) => .inl (.inr (i,a,s),b)
    | (.inr (.inr (.inl (i,c))),s,b) => .inr (.inl (i,c,s),b)
    | (.inr (.inr (.inr (.inl (i,c)))),s,b) => .inr (.inr (.inl (i,c,s)),b)
    | (.inr (.inr (.inr (.inr i))),s,b) => .inr (.inr (.inr (i,s)),b)
  invFun
    | .inl (.inl (i,c,a,s),b) => (.inl (i,c,a),s,b)
    | .inl (.inr (i,a,s),b) => (.inr (.inl (i,a)),s,b)
    | .inr (.inl (i,c,s),b) => (.inr (.inr (.inl (i,c))),s,b)
    | .inr (.inr (.inl (i,c,s)),b) => (.inr (.inr (.inr (.inl (i,c)))),s,b)
    | .inr (.inr (.inr (i,s)),b) => (.inr (.inr (.inr (.inr i))),s,b)
  left_inv := by
    rintro ⟨k,s,b⟩
    rcases k with (k|k)
    · rcases k with ⟨i,c,a⟩;rfl
    · rcases k with (k|k)
      · rcases k with ⟨i,a⟩;rfl
      · rcases k with (k|k)
        · rcases k with ⟨i,c⟩;rfl
        · rcases k with (k|i)
          · rcases k with ⟨i,c⟩;rfl
          · rfl
  right_inv := by
    rintro (⟨k,b⟩|⟨k,b⟩)
    · rcases k with (⟨i,c,a,s⟩|⟨i,a,s⟩) <;> rfl
    · rcases k with (⟨i,c,s⟩|k)
      · rfl
      · rcases k with (⟨i,c,s⟩|⟨i,s⟩) <;> rfl

def fermionFieldIndex (a : FermionSpinIndex I) : OddIndex I :=
  fermionCoordinateEquiv I (a.1,a.2,false)

def fermionConjugateFieldIndex (a : FermionSpinIndex I) : OddIndex I :=
  fermionCoordinateEquiv I (a.1,a.2,true)

theorem fermion_field_index_injective : Function.Injective (fermionFieldIndex I) := by
  intro a b h
  have e := (fermionCoordinateEquiv I).injective h
  have h1 : a.1=b.1 := congrArg (fun x : FermionInternalIndex I × Fin 2 × Bool => x.1) e
  have h2 : a.2=b.2 := congrArg (fun x : FermionInternalIndex I × Fin 2 × Bool => x.2.1) e
  exact Prod.ext h1 h2

theorem fermion_conjugate_field_index_injective :
    Function.Injective (fermionConjugateFieldIndex I) := by
  intro a b h
  have e := (fermionCoordinateEquiv I).injective h
  have h1 : a.1=b.1 := congrArg (fun x : FermionInternalIndex I × Fin 2 × Bool => x.1) e
  have h2 : a.2=b.2 := congrArg (fun x : FermionInternalIndex I × Fin 2 × Bool => x.2.1) e
  exact Prod.ext h1 h2

theorem fermion_field_conjugate_disjoint (a b : FermionSpinIndex I) :
    fermionFieldIndex I a≠fermionConjugateFieldIndex I b := by
  intro h
  have e := congrArg (fun x => x.2.2) ((fermionCoordinateEquiv I).injective h)
  exact Bool.false_ne_true e

theorem fermion_field_conjugation (a : FermionSpinIndex I) :
    oddConjugateIndex I (fermionFieldIndex I a)=fermionConjugateFieldIndex I a := by
  rcases a with ⟨k,s⟩
  rcases k with (k|k)
  · rcases k with ⟨i,c,a⟩;rfl
  · rcases k with (k|k)
    · rcases k with ⟨i,a⟩;rfl
    · rcases k with (k|k)
      · rcases k with ⟨i,c⟩;rfl
      · rcases k with (k|i)
        · rcases k with ⟨i,c⟩;rfl
        · rfl

def fermionFieldGenerator (a : FermionSpinIndex I) (j : FermionJetSlot) : FermionJetLaw I :=
  ChargedPolynomial.odd ChargedSM.EvenPolynomial (fermionFieldIndex I a,j)

def fermionConjugateGenerator (a : FermionSpinIndex I) (j : FermionJetSlot) : FermionJetLaw I :=
  ChargedPolynomial.odd ChargedSM.EvenPolynomial (fermionConjugateFieldIndex I a,j)

variable [Fintype I]

def fermionCurrentBilinear (M : Matrix (FermionSpinIndex I) (FermionSpinIndex I) ℂ) :
    FermionJetLaw I :=
  ∑ a,∑ b,M a b • (fermionConjugateGenerator I a none*fermionFieldGenerator I b none)

def fermionCurrentCoefficient (a b : FermionSpinIndex I) (x : FermionJetLaw I) : ℂ :=
  MvPolynomial.coeff 0 (ChargedPolynomial.readOddPair ChargedSM.EvenPolynomial
    (fermionConjugateFieldIndex I a,none) (fermionFieldIndex I b,none) x)

theorem fermion_current_bilinear_coefficient
    (M : Matrix (FermionSpinIndex I) (FermionSpinIndex I) ℂ) (a b : FermionSpinIndex I) :
    fermionCurrentCoefficient I a b (fermionCurrentBilinear I M)=M a b := by
  classical
  have hbb : ∀ c : FermionSpinIndex I,
      ((fermionConjugateFieldIndex I c,none) : FermionJetIndex (OddIndex I))=
        (fermionConjugateFieldIndex I a,none) ↔ c=a := by
    intro c
    constructor
    · intro h;exact fermion_conjugate_field_index_injective I (congrArg Prod.fst h)
    · rintro rfl;rfl
  have hff : ∀ c : FermionSpinIndex I,
      ((fermionFieldIndex I c,none) : FermionJetIndex (OddIndex I))=
        (fermionFieldIndex I b,none) ↔ c=b := by
    intro c
    constructor
    · intro h;exact fermion_field_index_injective I (congrArg Prod.fst h)
    · rintro rfl;rfl
  have hcross : ∀ c d : FermionSpinIndex I,
      ((fermionFieldIndex I c,none) : FermionJetIndex (OddIndex I))≠
        (fermionConjugateFieldIndex I d,none) := by
    intro c d h
    exact fermion_field_conjugate_disjoint I c d (congrArg Prod.fst h)
  have hcross' : ∀ c d : FermionSpinIndex I,
      ((fermionConjugateFieldIndex I c,none) : FermionJetIndex (OddIndex I))≠
        (fermionFieldIndex I d,none) := fun c d => Ne.symm (hcross d c)
  have hs : ∀ c : ℂ,∀ x : FermionJetLaw I,
      c • x=(algebraMap ℂ ChargedSM.EvenPolynomial c) • x :=
    fun c x => (IsScalarTower.algebraMap_smul ChargedSM.EvenPolynomial c x).symm
  simp [fermionCurrentCoefficient,fermionCurrentBilinear,fermionConjugateGenerator,
    fermionFieldGenerator,ChargedPolynomial.readOddPair,hs,map_sum,map_smul,map_mul,
    ChargedPolynomial.detector_odd,hcross' a b,hbb,hff,hcross,hcross',
    Matrix.sum_apply,Matrix.ite_apply,ChargedPolynomial.firstCreator,
    ChargedPolynomial.secondCreator]
  have inner (x : FermionSpinIndex I) :
      (∑ y : FermionSpinIndex I,if y=b then if x=a then
        (MvPolynomial.C (M x y) : ChargedSM.EvenPolynomial) else 0 else 0)=
        if x=a then (MvPolynomial.C (M x b) : ChargedSM.EvenPolynomial) else 0 := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro y _ h
      simp [h]
    · intro h
      exact False.elim (h (Finset.mem_univ b))
  simp_rw [inner]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ h
    simp [h]
  · intro h
    exact False.elim (h (Finset.mem_univ a))

theorem fermion_current_bilinear_injective : Function.Injective (fermionCurrentBilinear I) := by
  intro M N h
  ext a b
  have e := congrArg (fermionCurrentCoefficient I a b) h
  simpa only [fermion_current_bilinear_coefficient] using e

theorem fermion_current_bilinear_nonzero
    (M : Matrix (FermionSpinIndex I) (FermionSpinIndex I) ℂ)
    (a b : FermionSpinIndex I) (h : M a b≠0) : fermionCurrentBilinear I M≠0 := by
  intro hz
  have e := fermion_current_bilinear_coefficient I M a b
  rw [hz] at e
  exact h (by simpa [fermionCurrentCoefficient,ChargedPolynomial.readOddPair] using e.symm)

end AASCKleinGordon.StructuralSM.GradedGauge
