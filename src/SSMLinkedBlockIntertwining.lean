import SSMLinkedUnitaryPieces

/-! Block intertwining is derived from scalar minimal corners and the same
representative-range map in each class. It is not an assumed intertwiner. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
universe u v
variable {n : Type u} [Fintype n] [DecidableEq n]
variable {ι : Type v}

theorem implementerPiece_block_intertwines
    (A : StarSubalgebra ℂ (Mat n)) (T : A →⋆ₐ[ℂ] Mat n)
    (P V : ι → A) (hP : ∀ i, MinimalProjectionRank A (P i))
    (W : ι → Mat n)
    (hV : ∀ i,
      star (V i).val*(V i).val=(P (cornerRepresentative A P hP i)).val ∧
      (V i).val*star (V i).val=(P i).val ∧
      (P i).val*(V i).val=(V i).val ∧
      (V i).val*(P (cornerRepresentative A P hP i)).val=(V i).val)
    (hW : ∀ i, star (W i)*W i=(P i).val ∧
      W i*star (W i)=T (P i) ∧ W i*(P i).val=W i ∧ T (P i)*W i=W i)
    (x : A) (i j : ι) :
    implementerPiece A T V (cornerRepresentative A P hP) W i*x.val*(P j).val =
      T (P i)*T x*implementerPiece A T V (cornerRepresentative A P hP) W j := by
  classical
  let b := cornerRepresentative A P hP
  let L := implementerPiece A T V b W
  let y : A := P i*x*P j
  have hLi := implementerPiece_receipts A T P V b W (fun k => (hP k).2.1) hV hW i
  have hLj := implementerPiece_receipts A T P V b W (fun k => (hP k).2.1) hV hW j
  have hleft : L i*x.val*(P j).val=L i*y.val := by
    change L i*x.val*(P j).val=L i*((P i).val*x.val*(P j).val)
    rw [← mul_assoc, ← mul_assoc, hLi.2.2.1]
  have hright : T (P i)*T x*L j=T y*L j := by
    change T (P i)*T x*L j=T (P i*x*P j)*L j
    symm
    calc
      T (P i*x*P j)*L j = (T (P i)*T x)*(T (P j)*L j) := by
        rw [map_mul, map_mul, mul_assoc]
      _ = T (P i)*T x*L j := by rw [hLj.2.2.2]
  change L i*x.val*(P j).val=T (P i)*T x*L j
  rw [hleft, hright]
  by_cases hrep : b i=b j
  · obtain ⟨c, hc⟩ := compressed_entry_scalar_link_block A P V hP hV x i j hrep
    have hcy : y.val=c • ((V i).val*star (V j).val) := hc
    have hcyA : y=c • (V i*star (V j)) := Subtype.ext hcy
    have hTsource : star (T (V j))*T (V j)=T (P (b j)) := by
      rw [← map_star, ← map_mul]
      exact congrArg T (Subtype.ext (hV j).1)
    calc
      L i*y.val = c • (T (V i)*(W (b i)*(star (V i).val*(V i).val))*star (V j).val) := by
        rw [hcy, mul_smul_comm]
        congr 1
        dsimp only [L, implementerPiece]
        noncomm_ring
      _ = c • (T (V i)*W (b i)*star (V j).val) := by
        rw [(hV i).1, (hW (b i)).2.2.1]
      _ = c • (T (V i)*W (b j)*star (V j).val) := by rw [hrep]
      _ = c • (T (V i)*(T (P (b j))*W (b j))*star (V j).val) := by
        rw [(hW (b j)).2.2.2]
      _ = c • ((T (V i)*star (T (V j)))*(T (V j)*W (b j)*star (V j).val)) := by
        rw [← hTsource]
        congr 1
        noncomm_ring
      _ = T y*L j := by
        rw [hcyA, map_smul, map_mul, map_star, smul_mul_assoc]
        rfl
  · have hy : y=0 := Subtype.ext
      (compressed_entry_zero_of_distinct_classes A P hP x i j hrep)
    rw [hy, map_zero]
    simp

end AASCKleinGordon.StructuralSM.UnitaryImplementation
