import SSMCornerBlockExpansion
import SSMFinitePartialUnitaryAssembly
import SSMProjectionMultiplicityIntertwiner

/-! Construct the local pieces of the original-representation implementer
from the derived minimal links and equal-rank range partial isometries. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
universe u v
variable {n : Type u} [Fintype n] [DecidableEq n]
variable {ι : Type v}

def implementerPiece (A : StarSubalgebra ℂ (Mat n))
    (T : A →⋆ₐ[ℂ] Mat n) (V : ι → A) (b : ι → ι) (W : ι → Mat n) (i : ι) : Mat n :=
  T (V i)*W (b i)*star (V i).val

theorem implementerPiece_receipts
    (A : StarSubalgebra ℂ (Mat n)) (T : A →⋆ₐ[ℂ] Mat n)
    (P V : ι → A) (b : ι → ι) (W : ι → Mat n)
    (hP : ∀ i, IsProjection (P i).val)
    (hV : ∀ i, star (V i).val*(V i).val=(P (b i)).val ∧
      (V i).val*star (V i).val=(P i).val ∧
      (P i).val*(V i).val=(V i).val ∧
      (V i).val*(P (b i)).val=(V i).val)
    (hW : ∀ i, star (W i)*W i=(P i).val ∧
      W i*star (W i)=T (P i) ∧ W i*(P i).val=W i ∧ T (P i)*W i=W i)
    (i : ι) :
    let L := implementerPiece A T V b W i
    star L*L=(P i).val ∧ L*star L=T (P i) ∧
      L*(P i).val=L ∧ T (P i)*L=L := by
  dsimp only
  have hstar : star (V i).val*(P i).val=star (V i).val := by
    simpa only [star_mul, (hP i).1] using congrArg star (hV i).2.2.1
  have hTsource : star (T (V i))*T (V i)=T (P (b i)) := by
    rw [← map_star, ← map_mul]
    exact congrArg T (Subtype.ext (hV i).1)
  have hTtarget : T (V i)*star (T (V i))=T (P i) := by
    rw [← map_star, ← map_mul]
    exact congrArg T (Subtype.ext (hV i).2.1)
  have hTleft : T (P i)*T (V i)=T (V i) := by
    rw [← map_mul]
    exact congrArg T (Subtype.ext (hV i).2.2.1)
  have hTright : T (V i)*T (P (b i))=T (V i) := by
    rw [← map_mul]
    exact congrArg T (Subtype.ext (hV i).2.2.2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      star (implementerPiece A T V b W i)*implementerPiece A T V b W i =
          (V i).val*star (W (b i))*(star (T (V i))*T (V i))*W (b i)*star (V i).val := by
            simp only [implementerPiece, star_mul, star_star]
            noncomm_ring
      _ = (V i).val*(star (W (b i))*(T (P (b i))*W (b i)))*star (V i).val := by
        rw [hTsource]; noncomm_ring
      _ = (V i).val*(P (b i)).val*star (V i).val := by
        rw [(hW (b i)).2.2.2, (hW (b i)).1]
      _ = (P i).val := by rw [(hV i).2.2.2, (hV i).2.1]
  · calc
      implementerPiece A T V b W i*star (implementerPiece A T V b W i) =
          T (V i)*(W (b i)*(star (V i).val*(V i).val))*star (W (b i))*star (T (V i)) := by
            simp only [implementerPiece, star_mul, star_star]
            noncomm_ring
      _ = T (V i)*(W (b i)*star (W (b i)))*star (T (V i)) := by
        rw [(hV i).1, (hW (b i)).2.2.1]
        noncomm_ring
      _ = T (P i) := by rw [(hW (b i)).2.1, hTright, hTtarget]
  · dsimp only [implementerPiece]
    rw [mul_assoc, hstar]
  · dsimp only [implementerPiece]
    rw [← mul_assoc, ← mul_assoc, hTleft]

end AASCKleinGordon.StructuralSM.UnitaryImplementation
