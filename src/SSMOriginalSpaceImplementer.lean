import SSMLinkedBlockIntertwining

/-! CSP-S Lemma 7.5 in the original representation: construct the unitary
implementer of a trace-preserving star-algebra equivalence. All projection
families, corner links, multiplicity maps, and unitary pieces are derived. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

theorem trace_preserving_star_equiv_original_unitary
    (A B : StarSubalgebra ℂ (Mat n)) (E : A ≃⋆ₐ[ℂ] B)
    (ht : ∀ x : A, Matrix.trace (E x).val=Matrix.trace x.val) :
    ∃ U : unitary (Mat n), ∀ x : A, (E x).val=U.val*x.val*star U.val := by
  classical
  let T : A →⋆ₐ[ℂ] Mat n := B.subtype.comp (E : A →⋆ₐ[ℂ] B)
  obtain ⟨k, P, hsum, hP, horth⟩ := exists_full_indexed_minimal_family A
  obtain ⟨V, hV⟩ := exists_representative_links A P hP
  let b := cornerRepresentative A P hP
  have hTproj : ∀ i, IsProjection (T (P i)) := by
    intro i
    exact star_equiv_maps_projection A B E (P i) (hP i).2.1
  have hWexists : ∀ i, ∃ w : Mat n,
      star w*w=(P i).val ∧ w*star w=T (P i) ∧
      w*(P i).val=w ∧ T (P i)*w=w := by
    intro i
    have hid : P i*P i=P i := Subtype.ext (hP i).2.1.2
    have hrank := trace_preserving_equiv_preserves_projection_rank A B E ht (P i) hid
    exact equal_rank_matrix_projections_partial_isometry (P i).val (T (P i))
      (hP i).2.1 (hTproj i) hrank.symm
  let W : Fin k → Mat n := fun i => Classical.choose (hWexists i)
  have hW : ∀ i, star (W i)*W i=(P i).val ∧ W i*star (W i)=T (P i) ∧
      W i*(P i).val=W i ∧ T (P i)*W i=W i :=
    fun i => Classical.choose_spec (hWexists i)
  let L := implementerPiece A T V b W
  have hpieces := implementerPiece_receipts A T P V b W
    (fun i => (hP i).2.1) hV hW
  have hPsum : (∑ i, (P i).val)=1 := by
    simpa only [map_sum, map_one] using congrArg A.subtype hsum
  have hQsum : (∑ i, T (P i))=1 := by
    simpa only [map_sum, map_one] using congrArg T hsum
  have hQorth : ∀ i j, i ≠ j → T (P i)*T (P j)=0 := by
    intro i j hij
    rw [← map_mul]
    have hz : P i*P j=0 := Subtype.ext (horth i j hij)
    rw [hz, map_zero]
  have hunitary : (∑ i, L i) ∈ unitary (Mat n) :=
    finite_partial_pieces_unitary (fun i => (P i).val) (fun i => T (P i)) L
      (fun i => (hP i).2.1) hTproj horth hQorth
      (fun i => (hpieces i).2.2.1) (fun i => (hpieces i).2.2.2)
      (fun i => (hpieces i).1) (fun i => (hpieces i).2.1) hPsum hQsum
  let U : unitary (Mat n) := ⟨∑ i, L i, hunitary⟩
  refine ⟨U, ?_⟩
  intro x
  have hintertwine : U.val*x.val=T x*U.val :=
    finite_block_intertwining (fun i => (P i).val) (fun i => T (P i)) L hPsum hQsum
      x.val (T x) (implementerPiece_block_intertwines A T P V hP W hV hW x)
  change T x=U.val*x.val*star U.val
  have huu : U.val*star U.val=1 := U.property.2
  rw [hintertwine, mul_assoc, huu, mul_one]

end AASCKleinGordon.StructuralSM.UnitaryImplementation
