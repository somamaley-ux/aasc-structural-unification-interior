import SSMOperatorLawInclusion
import SSMFermionJetRealKinetic

/-! Fixed-source first-jet receiving: the entire actual fermion kinetic
polynomial has canonical weight at most four in the retained field variables.
The source connection/spin coefficients remain explicit operands. This is
not engineering-dimension classification of arbitrary background fields. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.OperatorLaw
open GradedGauge CommonBosonicJet OperatorCharge
open scoped TensorProduct
universe u

def fermionLawToRaw (I : Type u) : FermionJetLaw I →ₐ[ℂ] LocalJetAlgebra I :=
  (commonInclude I).comp (commonFermionLawInclude I)

theorem first_odd_to_raw (I : Type u) (k : FermionJetIndex (OddIndex I)) :
    fermionLawToRaw I (ChargedPolynomial.odd ChargedSM.EvenPolynomial k) =
      oddGenerator I (k.1,slotWord k.2) := by
  change commonInclude I (commonTensorInclude I
    (exteriorTensorEquiv ChargedSM.EvenPolynomial (FermionJetIndex (OddIndex I))
      (ChargedPolynomial.odd ChargedSM.EvenPolynomial k))) = _
  rw [exterior_tensor_odd,actual_same_coefficient_and_all_odd_jets]
  simp [commonInclude,firstOddExteriorInclude,ChargedPolynomial.odd,
    first_odd_insert_single,oddGenerator]

def firstPairSpan (I : Type u) : Submodule ℂ (FermionJetLaw I) :=
  Submodule.span ℂ {x | ∃ k l : FermionJetIndex (OddIndex I),
    (slotWord k.2).length + (slotWord l.2).length ≤ 1 ∧
    ChargedPolynomial.odd ChargedSM.EvenPolynomial k *
      ChargedPolynomial.odd ChargedSM.EvenPolynomial l = x}

theorem first_pair_mem (I : Type u) (k l : FermionJetIndex (OddIndex I))
    (h : (slotWord k.2).length + (slotWord l.2).length ≤ 1) :
    ChargedPolynomial.odd ChargedSM.EvenPolynomial k *
      ChargedPolynomial.odd ChargedSM.EvenPolynomial l ∈ firstPairSpan I :=
  Submodule.subset_span ⟨k,l,h,rfl⟩

theorem first_pair_raw_mem (I : Type u) (k l : FermionJetIndex (OddIndex I))
    (h : (slotWord k.2).length + (slotWord l.2).length ≤ 1) :
    fermionLawToRaw I (ChargedPolynomial.odd ChargedSM.EvenPolynomial k *
      ChargedPolynomial.odd ChargedSM.EvenPolynomial l) ∈ twiceCanonicalSpan I 8 := by
  rw [map_mul,first_odd_to_raw,first_odd_to_raw]
  apply Submodule.subset_span
  refine ⟨⟨[],[(k.1,slotWord k.2),(l.1,slotWord l.2)]⟩, ?_, ?_⟩
  · simp only [twiceDimension,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,
      oddTwiceWeight,add_zero,zero_add]
    omega
  · simp [monomialValue]

theorem first_pair_span_raw_mem (I : Type u) (x : FermionJetLaw I)
    (hx : x ∈ firstPairSpan I) : fermionLawToRaw I x ∈ twiceCanonicalSpan I 8 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k,l,h,rfl⟩
    exact first_pair_raw_mem I k l h
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using (twiceCanonicalSpan I 8).add_mem hx hy
  | smul c x _ hx => simpa only [map_smul] using (twiceCanonicalSpan I 8).smul_mem c hx

theorem first_pair_span_hc (I : Type u) (x : FermionJetLaw I)
    (hx : x ∈ firstPairSpan I) : actualFermionJetHc I x ∈ firstPairSpan I := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k,l,h,rfl⟩
    rw [actual_fermion_jet_hc_mul,actual_fermion_jet_hc_odd,actual_fermion_jet_hc_odd]
    apply first_pair_mem
    simpa only [add_comm] using h
  | zero => simpa only [actual_fermion_jet_hc_zero] using (firstPairSpan I).zero_mem
  | add x y _ _ hx hy =>
    simpa only [actual_fermion_jet_hc_add] using (firstPairSpan I).add_mem hx hy
  | smul c x _ hx =>
    rw [actual_fermion_jet_hc_smul]
    exact (firstPairSpan I).smul_mem _ hx

theorem actual_kinetic_half_pair_span (I : Type u) [Fintype I]
    (sigma : FermionSpinConvention) (A : FermionConnectionOperand I) :
    fermionKineticHalf I sigma A ∈ firstPairSpan I := by
  unfold fermionKineticHalf fermionKineticOfDerivative
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro mu _
  apply Submodule.sum_mem
  intro k _
  apply Submodule.sum_mem
  intro s _
  apply Submodule.sum_mem
  intro t _
  apply Submodule.smul_mem
  change fermionConjugateGenerator I (k,s) none *
    (fermionFieldGenerator I (k,t) (some mu) +
      ∑ l,(-Complex.I * A mu k l) • fermionFieldGenerator I (l,t) none) ∈ _
  rw [mul_add]
  apply Submodule.add_mem
  · exact first_pair_mem I _ _ (by simp [slotWord])
  · rw [Finset.mul_sum]
    apply Submodule.sum_mem
    intro l _
    rw [mul_smul_comm]
    exact (firstPairSpan I).smul_mem _ (first_pair_mem I _ _ (by simp [slotWord]))

theorem actual_fermion_kinetic_mem (I : Type u) [Fintype I]
    (sigma : FermionSpinConvention) (A : FermionConnectionOperand I) :
    fermionLawToRaw I (fermionRealKinetic I sigma A) ∈ twiceCanonicalSpan I 8 := by
  apply first_pair_span_raw_mem
  change (1/2 : ℂ) • (_ + _) ∈ _
  apply Submodule.smul_mem
  exact (firstPairSpan I).add_mem (actual_kinetic_half_pair_span I sigma A)
    (first_pair_span_hc I _ (actual_kinetic_half_pair_span I sigma A))

end AASCKleinGordon.StructuralSM.OperatorLaw
