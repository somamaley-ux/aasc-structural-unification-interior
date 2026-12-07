import SSMOriginalRadialBoundary202
import SSMOperatorEvenCommonLaw

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace AASC.SMOriginalResponseSpan203

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.OperatorCharge
open AASCKleinGordon.StructuralSM.OperatorEven
open AASCKleinGordon.StructuralSM.CommonBosonicJet
open AASCKleinGordon.StructuralSM.CommonBosonicDensity
open AASCKleinGordon.StructuralSM.RetainedSource

private abbrev WordCode (α : Type) (n : ℕ) := Σ k : Fin (n+1), Fin k.val → α

private def wordCode {α : Type} {n : ℕ} (xs : List α) (bound : xs.length ≤ n) : WordCode α n :=
  ⟨⟨xs.length, Nat.lt_succ_of_le bound⟩, xs.get⟩

private def decode {α : Type} {n : ℕ} (c : WordCode α n) : List α := List.ofFn c.2

private theorem decode_wordCode {α : Type} {n : ℕ} (xs : List α) (bound : xs.length ≤ n) :
    decode (wordCode xs bound) = xs := List.ofFn_get xs

private def decodeStrength :
    (Fin 3 × Fin 3 × Fin 4 × Fin 4) ⊕ ((Fin 2 × Fin 2 × Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4)) →
      StrengthComponent
  | .inl (a,b,i,j) => .color a b i j
  | .inr (.inl (a,b,i,j)) => .weak a b i j
  | .inr (.inr (i,j)) => .abelian i j

private theorem finiteStrength : Finite StrengthComponent := by
  apply Finite.of_surjective decodeStrength
  intro x
  cases x with
  | color a b i j => exact ⟨.inl (a,b,i,j), rfl⟩
  | weak a b i j => exact ⟨.inr (.inl (a,b,i,j)), rfl⟩
  | abelian i j => exact ⟨.inr (.inr (i,j)), rfl⟩

private theorem weight_bounds {α : Type} (w d : α → ℕ)
    (positive : ∀ k, 1 ≤ w k) (derivatives : ∀ k, d k ≤ w k) (xs : List α) :
    xs.length ≤ (xs.map w).sum ∧ ∀ k ∈ xs, d k ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    refine ⟨by have := positive x; omega, ?_⟩
    intro k h
    rcases List.mem_cons.mp h with same | tail
    · subst k
      have := derivatives x
      omega
    · have := ih.2 k tail
      omega

private abbrev MonomialCode (I : Type) (n : ℕ) :=
  WordCode (EvenBase × WordCode (Fin 4) n) n ×
    WordCode (GradedGauge.OddIndex I × WordCode (Fin 4) n) n

private def decodeMonomial {I : Type} {n : ℕ} (m : MonomialCode I n) : Monomial I :=
  ⟨(decode m.1).map (fun k => (k.1, decode k.2)),
    (decode m.2).map (fun k => (k.1, decode k.2))⟩

private theorem code_monomial {I : Type} {n : ℕ} (m : Monomial I) (bounded : twiceDimension m ≤ n) :
    ∃ c : MonomialCode I n, decodeMonomial c = m := by
  have eb := weight_bounds evenTwiceWeight (fun k => k.2.length)
    (fun k => by rcases k with ⟨k,t⟩; cases k <;> simp only [evenTwiceWeight] <;> omega)
    (fun k => by rcases k with ⟨k,t⟩; cases k <;> simp only [evenTwiceWeight] <;> omega) m.even
  have ob := weight_bounds oddTwiceWeight (fun k : OddJet I => k.2.length)
    (fun k => by simp only [oddTwiceWeight]; omega)
    (fun k => by simp only [oddTwiceWeight]; omega) m.odd
  unfold twiceDimension at bounded
  have en : m.even.length ≤ n := by omega
  have on : m.odd.length ≤ n := by omega
  let e : WordCode (EvenBase × WordCode (Fin 4) n) n :=
    ⟨⟨m.even.length, Nat.lt_succ_of_le en⟩, fun i =>
      let k := m.even.get i
      (k.1, wordCode k.2 (by have := eb.2 k (List.get_mem m.even i); omega))⟩
  let o : WordCode (GradedGauge.OddIndex I × WordCode (Fin 4) n) n :=
    ⟨⟨m.odd.length, Nat.lt_succ_of_le on⟩, fun i =>
      let k := m.odd.get i
      (k.1, wordCode k.2 (by have := ob.2 k (List.get_mem m.odd i); omega))⟩
  refine ⟨⟨e,o⟩, ?_⟩
  have he : (decode e).map (fun k => (k.1, decode k.2)) = m.even := by
    rw [show decode e = List.ofFn e.2 from rfl, List.map_ofFn]
    calc
      _ = List.ofFn m.even.get := by
        apply congrArg (fun f : Fin m.even.length → EvenJet => List.ofFn f)
        funext i
        simp only [e, Function.comp_apply, decode_wordCode, Prod.eta]
      _ = _ := List.ofFn_get m.even
  have ho : (decode o).map (fun k => (k.1, decode k.2)) = m.odd := by
    rw [show decode o = List.ofFn o.2 from rfl, List.map_ofFn]
    calc
      _ = List.ofFn m.odd.get := by
        apply congrArg (fun f : Fin m.odd.length → OddJet I => List.ofFn f)
        funext i
        simp only [o, Function.comp_apply, decode_wordCode, Prod.eta]
      _ = _ := List.ofFn_get m.odd
  unfold decodeMonomial
  rw [he,ho]

theorem original_canonical_weight_span_finite (I : Type) [Fintype I] (n : ℕ) :
    FiniteDimensional ℂ (twiceCanonicalSpan I n) := by
  classical
  letI : Finite StrengthComponent := finiteStrength
  letI : Fintype StrengthComponent := Fintype.ofFinite StrengthComponent
  unfold twiceCanonicalSpan
  apply Module.Finite.span_of_finite ℂ
  apply (Set.finite_range (fun c : MonomialCode I n => monomialValue (decodeMonomial c))).subset
  rintro p ⟨m, weight, rfl⟩
  obtain ⟨c, rfl⟩ := code_monomial m weight
  exact ⟨c, rfl⟩

variable (a : Parameters) (s : ℝ) (U : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

/-- Whole polynomial answers actually returned on admitted continuations of one source. -/
def registeredResponses (law : LocalLaw.LocalLawParameters)
    (start : SSMOriginalCurrentLawSource.History a s U n I) : Set (CommonJetLaw I) :=
  {p | ∃ w : List (SourceOperation U n),
    let h := SSMOriginalCurrentLawSource.append a s U n I start w
    SSMOriginalCurrentLawSource.historyGate a s U n I h ∧
      SSMOriginalCurrentLawCanonical.actualAnswers a s U n I law h
        (.original .commonPolynomial) = some p}

theorem actual_registered_common_response_span_finite
    (law : LocalLaw.LocalLawParameters) (start : SSMOriginalCurrentLawSource.History a s U n I) :
    FiniteDimensional ℂ (Submodule.span ℂ (registeredResponses a s U n I law start)) := by
  let S := Submodule.span ℂ (registeredResponses a s U n I law start)
  let T := twiceCanonicalSpan I 8
  let includeLaw := (commonInclude I).toLinearMap
  have bounded : S ≤ T.comap includeLaw := by
    apply Submodule.span_le.mpr
    rintro p ⟨w, _, answer⟩
    let h := SSMOriginalCurrentLawSource.append a s U n I start w
    change (SSMOriginalCurrentLawSource.run a s U n I h.program h.original).map
      (commonSameEHLocalLaw a s U n I law) = some p at answer
    cases run : SSMOriginalCurrentLawSource.run a s U n I h.program h.original with
    | none => simp [run] at answer
    | some x =>
      have attached : commonSameEHLocalLaw a s U n I law x = p := by
        simpa only [run, Option.map_some, Option.some.injEq] using answer
      change commonInclude I p ∈ T
      rw [← attached]
      exact actual_same_eh_common_local_law_mem a s U n I law x
  letI : FiniteDimensional ℂ T := original_canonical_weight_span_finite I 8
  let f : S →ₗ[ℂ] T := (includeLaw.comp S.subtype).codRestrict T (fun x => bounded x.property)
  have hf : Function.Injective f := by
    intro x y h
    have hraw : commonInclude I x.val = commonInclude I y.val := congrArg (fun z : T => z.val) h
    exact Subtype.ext (common_include_injective I hraw)
  exact FiniteDimensional.of_injective (V₂ := ↥T) f hf

end AASC.SMOriginalResponseSpan203

#check AASC.SMOriginalResponseSpan203.original_canonical_weight_span_finite
#print axioms AASC.SMOriginalResponseSpan203.original_canonical_weight_span_finite
#check AASC.SMOriginalResponseSpan203.registeredResponses
#print axioms AASC.SMOriginalResponseSpan203.registeredResponses
#check AASC.SMOriginalResponseSpan203.actual_registered_common_response_span_finite
#print axioms AASC.SMOriginalResponseSpan203.actual_registered_common_response_span_finite
