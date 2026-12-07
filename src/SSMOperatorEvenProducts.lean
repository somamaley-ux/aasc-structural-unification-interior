import SSMOperatorChargeConservative

/-! Proved weighted-span operations for the actual even polynomial factor.
All ordered derivatives and raw curvature coordinates remain available.
This algebraic filtration is not a physical operator-quotient classifier. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorEven
open OperatorCharge
open scoped TensorProduct
universe u

def evenMonomial (ks : List EvenJet) : EvenJetPolynomial :=
  (ks.map MvPolynomial.X).prod

def evenSpan (n : ℕ) : Submodule ℂ EvenJetPolynomial :=
  Submodule.span ℂ {p | ∃ ks : List EvenJet,
    (ks.map evenTwiceWeight).sum ≤ n ∧ evenMonomial ks = p}

theorem even_span_mono {n m : ℕ} (hnm : n ≤ m) {p : EvenJetPolynomial}
    (hp : p ∈ evenSpan n) : p ∈ evenSpan m := by
  have le : evenSpan n ≤ evenSpan m := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases hx with ⟨ks,hks,rfl⟩
    exact Submodule.subset_span ⟨ks, hks.trans hnm, rfl⟩
  exact le hp

theorem even_span_X (k : EvenJet) (n : ℕ) (h : evenTwiceWeight k ≤ n) :
    MvPolynomial.X k ∈ evenSpan n := by
  apply Submodule.subset_span
  exact ⟨[k], by simpa using h, by simp [evenMonomial]⟩

theorem even_span_C (n : ℕ) (c : ℂ) : MvPolynomial.C c ∈ evenSpan n := by
  have h1 : (1 : EvenJetPolynomial) ∈ evenSpan n :=
    Submodule.subset_span ⟨[], by simp, by simp [evenMonomial]⟩
  simpa only [MvPolynomial.smul_eq_C_mul,mul_one] using (evenSpan n).smul_mem c h1

theorem even_span_C_mul {n : ℕ} (c : ℂ) {p : EvenJetPolynomial}
    (hp : p ∈ evenSpan n) : MvPolynomial.C c * p ∈ evenSpan n := by
  simpa only [MvPolynomial.smul_eq_C_mul] using (evenSpan n).smul_mem c hp

theorem even_span_mul {n m : ℕ} {p q : EvenJetPolynomial}
    (hp : p ∈ evenSpan n) (hq : q ∈ evenSpan m) : p*q ∈ evenSpan (n+m) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨ps,hps,rfl⟩
    induction hq using Submodule.span_induction with
    | mem q hq =>
      rcases hq with ⟨qs,hqs,rfl⟩
      apply Submodule.subset_span
      refine ⟨ps++qs, ?_, ?_⟩
      · simpa only [List.map_append,List.sum_append] using Nat.add_le_add hps hqs
      · simp [evenMonomial]
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [mul_add] using (evenSpan (n+m)).add_mem hx hy
    | smul c x _ hx =>
      simpa only [mul_smul_comm] using (evenSpan (n+m)).smul_mem c hx
  | zero => simp
  | add x y _ _ hx hy =>
    simpa only [add_mul] using (evenSpan (n+m)).add_mem hx hy
  | smul c x _ hx =>
    simpa only [smul_mul_assoc] using (evenSpan (n+m)).smul_mem c hx

def evenToRaw (I : Type u) : EvenJetPolynomial →ₐ[ℂ] LocalJetAlgebra I :=
  Algebra.TensorProduct.includeLeft

theorem even_to_raw_product (I : Type u) (ks : List EvenJet) :
    evenToRaw I (evenMonomial ks) = (ks.map (evenGenerator I)).prod := by
  induction ks with
  | nil => simp [evenMonomial]
  | cons k ks ih =>
    change evenToRaw I (MvPolynomial.X k * evenMonomial ks) =
      evenGenerator I k * (ks.map (evenGenerator I)).prod
    rw [map_mul,ih]
    rfl

theorem even_span_raw_mem (I : Type u) {n : ℕ} {p : EvenJetPolynomial}
    (hp : p ∈ evenSpan n) : evenToRaw I p ∈ twiceCanonicalSpan I n := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨ks,hks,rfl⟩
    apply Submodule.subset_span
    refine ⟨⟨ks,[]⟩, ?_, ?_⟩
    · simpa [twiceDimension] using hks
    · simpa [monomialValue] using (even_to_raw_product I ks).symm
  | zero => simp
  | add x y _ _ hx hy =>
    simpa only [map_add] using (twiceCanonicalSpan I n).add_mem hx hy
  | smul c x _ hx =>
    simpa only [map_smul] using (twiceCanonicalSpan I n).smul_mem c hx

end AASCKleinGordon.StructuralSM.OperatorEven
