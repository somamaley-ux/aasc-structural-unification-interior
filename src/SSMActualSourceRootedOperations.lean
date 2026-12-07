import SSMActualSourceNativeInterfaces
import SSMActualPreformedLawDemand

/-! Current rooted operation incidences read from ONE source.  These are
typed, actually evaluated matrix operations with nonzero outputs, not a
certificate for the original FCF/RSM restriction, status or bridge grade.
The four demand kinds are received only at this declared operation reduct. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualLawReception
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open GenerationPacket AnonymousNeutral RetainedSource RawComparisonReception Matrix
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable {I : Type} [Fintype I] [DecidableEq I]

def rootedOperation (kind : MatterKind) (i : I) : OriginalFamilyUse I :=
  match kind with
  | .neutralWeak => .compose (.generator .weinberg)
      (.generator (.leptonProjection (leptonEndpointEquiv i)))
  | .colorlessCharged => .compose (.generator (.leptonProjection (leptonEndpointEquiv i)))
      (.generator .chargedLepton)
  | .coloredUp => .compose (.generator (.quarkProjection (quarkRootEquiv i))) (.generator .up)
  | .coloredDown => .compose (.generator (.quarkProjection (quarkRootEquiv i))) (.generator .down)

def rootedOperationSource : MatterKind → FamilySpace
  | .neutralWeak => .leptonLeft
  | .colorlessCharged => .chargedRight
  | .coloredUp => .upRight
  | .coloredDown => .downRight

def rootedOperationTarget : MatterKind → FamilySpace
  | .neutralWeak => .leptonDual
  | .colorlessCharged => .leptonLeft
  | .coloredUp | .coloredDown => .quarkLeft

def nativeRootedMatrix (z : EdgePhases I) (p : OriginalFamilyParameters)
    (kind : MatterKind) (i : I) : Matrix I I ℂ :=
  match kind with
  | .neutralWeak => neutralWeinbergTensor p.massScale p.vacuum * lineProjector i
  | .colorlessCharged => lineProjector i * leptonYukawa
  | .coloredUp => lineProjector i * upYukawa
  | .coloredDown => lineProjector i * uniformChargedFactor z

theorem actual_native_rooted_operation (z : EdgePhases I) (p : OriginalFamilyParameters)
    (kind : MatterKind) (i : I) :
    evalOriginalFamilyUse z p (rootedOperation kind i) =
      .ok (.arrow (rootedOperationSource kind) (rootedOperationTarget kind)
        (nativeRootedMatrix z p kind i)) := by
  cases kind <;>
    simp [rootedOperation, rootedOperationSource, rootedOperationTarget, nativeRootedMatrix,
      evalOriginalFamilyUse, originalUseFamily, originalGeneratorFamily, evalFamilyUse,
      evalFamilyGenerator, composeFamilyValues, p.massScale_pos, p.vacuum_pos]

omit [Fintype I] in
theorem actual_native_rooted_operation_nonzero_projector (i : I) :
    lineProjector i ≠ 0 := by
  intro h
  have entry := congrArg (fun M : Matrix I I ℂ => M i i) h
  simp [lineProjector, Matrix.single] at entry

theorem matrix_mul_unit_nonzero (P M : Matrix I I ℂ) (hp : P ≠ 0) (hm : IsUnit M) :
    P * M ≠ 0 := by
  intro h
  have undo := congrArg (fun N => N * Ring.inverse M) h
  dsimp only at undo
  rw [mul_assoc, Ring.mul_inverse_cancel M hm, mul_one, zero_mul] at undo
  exact hp undo

theorem unit_mul_matrix_nonzero (M P : Matrix I I ℂ) (hm : IsUnit M) (hp : P ≠ 0) :
    M * P ≠ 0 := by
  intro h
  have undo := congrArg (fun N => Ring.inverse M * N) h
  dsimp only at undo
  rw [← mul_assoc, Ring.inverse_mul_cancel M hm, one_mul, mul_zero] at undo
  exact hp undo

theorem actual_positive_weinberg_isUnit (p : OriginalFamilyParameters) :
    IsUnit (neutralWeinbergTensor (I := I) p.massScale p.vacuum) := by
  have hμ : (p.massScale : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt p.massScale_pos
  have hv : (p.vacuum : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt p.vacuum_pos
  have hc : ((2 : ℂ) / (p.vacuum : ℂ)^2) * (p.massScale : ℂ) ≠ 0 :=
    mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero _ hv)) hμ
  have hs : IsUnit (algebraMap ℂ (Matrix I I ℂ)
      (((2 : ℂ) / (p.vacuum : ℂ)^2) * (p.massScale : ℂ))) :=
    (isUnit_iff_ne_zero.mpr hc).map (algebraMap ℂ (Matrix I I ℂ))
  unfold neutralWeinbergTensor neutralMajoranaMass
  rw [smul_smul,Algebra.smul_def]
  exact hs.mul (neutralMajoranaFactor_isUnit (I := I))

theorem every_native_rooted_matrix_nonzero (z : EdgePhases I) (p : OriginalFamilyParameters)
    (kind : MatterKind) (i : I) : nativeRootedMatrix z p kind i ≠ 0 := by
  have hp := actual_native_rooted_operation_nonzero_projector i
  cases kind with
  | neutralWeak => exact unit_mul_matrix_nonzero _ _ (actual_positive_weinberg_isUnit p) hp
  | colorlessCharged => exact matrix_mul_unit_nonzero _ _ hp leptonYukawa_isUnit
  | coloredUp => exact matrix_mul_unit_nonzero _ _ hp upYukawa_isUnit
  | coloredDown => exact matrix_mul_unit_nonzero _ _ hp (uniformChargedFactor_isUnit z)

theorem reexpress_actual_arrow_nonzero (F : FamilyBasis I) (s t : FamilySpace)
    (M : Matrix I I ℂ) (nonzero : M ≠ 0) : reexpressFamilyArrow F s t M ≠ 0 := by
  apply matrix_mul_unit_nonzero _ _ ?_ (Unitary.isUnit_coe (U := star (F s)))
  exact unit_mul_matrix_nonzero _ _ (Unitary.isUnit_coe (U := F t)) nonzero

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def sourceRootedMatrix (law : LocalLaw.LocalLawParameters) (x : NeutralSource a s Ω n I)
    (kind : MatterKind) (i : I) : Matrix I I ℂ :=
  reexpressFamilyArrow x.basis.familyBasis (rootedOperationSource kind) (rootedOperationTarget kind)
    (nativeRootedMatrix x.phases (fixedFamilyParameters a s Ω n I law x) kind i)

theorem actual_same_source_rooted_operation (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (kind : MatterKind) (i : I) :
    sourceFamilyUse a s Ω n I law x (rootedOperation kind i) =
      .ok (.arrow (rootedOperationSource kind) (rootedOperationTarget kind)
        (sourceRootedMatrix a s Ω n I law x kind i)) := by
  unfold sourceFamilyUse
  rw [original_family_coordinate_covariance, actual_native_rooted_operation]
  rfl

theorem actual_same_source_rooted_operation_nonzero (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (kind : MatterKind) (i : I) :
    sourceRootedMatrix a s Ω n I law x kind i ≠ 0 :=
  reexpress_actual_arrow_nonzero _ _ _ _ (every_native_rooted_matrix_nonzero _ _ kind i)

theorem actual_same_source_rooted_operations_retained_by_continuation
    (law : LocalLaw.LocalLawParameters) (x y : NeutralSource a s Ω n I)
    (continuation : NativeSourceContinuation a s Ω n I x y) (kind : MatterKind) (i : I) :
    sourceFamilyUse a s Ω n I law x (rootedOperation kind i) =
      sourceFamilyUse a s Ω n I law y (rootedOperation kind i) := by
  obtain ⟨word, successful⟩ := continuation
  exact (actual_neutral_word_retains_same_family_use a s Ω n I law word x y successful _).symm

end AASCKleinGordon.StructuralSM.ActualLawReception
